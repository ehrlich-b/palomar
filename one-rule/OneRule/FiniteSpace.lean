/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under the Apache License, Version 2.0, as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import OneRule.FiniteMatrix

/-!
# From matrices to operators on a finite-dimensional Hilbert space

An orthonormal basis turns bounded operators on `H` into matrices. This carries the result of
`FiniteMatrix.lean` to every finite-dimensional `H` (`Dimension.finite_witness`).
-/

@[expose] public section

universe u v w

noncomputable section
namespace Dimension
open Twist
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder
set_option maxHeartbeats 800000

section
variable {A : Type u} {B : Type v} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (e : A ≃⋆ₐ[ℂ] B)

lemma pos {x : A} (h : 0 ≤ x) : 0 ≤ e x := by
  have eq : star (CFC.sqrt x) * CFC.sqrt x = x := by
    rw [(CFC.sqrt_nonneg _).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self _ h]
  rw [← eq, map_mul, map_star]
  exact star_mul_self_nonneg _

def liftE : Eff A ≃ Eff B where
  toFun a := ⟨e a.val, pos e a.property.1, by
    have h := pos e (sub_nonneg.mpr a.property.2)
    rwa [map_sub, map_one, sub_nonneg] at h⟩
  invFun b := ⟨e.symm b.val, pos e.symm b.property.1, by
    have h := pos e.symm (sub_nonneg.mpr b.property.2)
    rwa [map_sub, map_one, sub_nonneg] at h⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.val)
  right_inv b := Subtype.ext (e.apply_symm_apply b.val)

lemma lift_twist (t : ℝ) (a b : Eff A) :
    liftE e (twist t a b) = twist t (liftE e a) (liftE e b) := by
  have hp : e (power t a.val) = power t (e a.val) :=
    StarAlgHomClass.map_cfc (S := ℂ) e _ _ (cp_cont t a.property.1)
      (StarAlgEquiv.isometry e).continuous a.property.1.isSelfAdjoint.isStarNormal
      (pos e a.property.1).isSelfAdjoint.isStarNormal
  apply Subtype.ext
  change e (power t a.val * b.val * star (power t a.val)) =
    power t (e a.val) * e b.val * star (power t (e a.val))
  rw [map_mul, map_mul, map_star, hp]

lemma lift_sum (a b c : Eff A) :
    sum (liftE e a) (liftE e b) = some (liftE e c) ↔ sum a b = some c := by
  rw [sum_eq, sum_eq]
  change e a.val + e b.val = e c.val ↔ _
  rw [← map_add]
  exact e.injective.eq_iff

include e
lemma reflect_laws (t : ℝ) (l : Laws (A := B) (twist t)) :
    Laws (A := A) (twist t) := by
  have cmp (a b : Eff A) :
      Compatible (twist t) a b ↔ Compatible (twist t) (liftE e a) (liftE e b) := by
    rw [Compatible, Compatible, ← (liftE e).injective.eq_iff, lift_twist, lift_twist]
  have unit : liftE e one = one := Subtype.ext (map_one e)
  have null : liftE e zero = zero := Subtype.ext (map_zero e)
  have cp (b : Eff A) : liftE e (compl b) = compl (liftE e b) :=
    Subtype.ext (show e (1 - b.val) = 1 - e b.val by rw [map_sub,map_one])
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro a b c d h
    rw [← lift_sum e, lift_twist, lift_twist, lift_twist]
    exact l.S1 _ _ _ _ ((lift_sum e _ _ _).mpr h)
  · intro a
    apply (liftE e).injective
    rw [lift_twist, unit, l.S2]
  · intro a b h
    have k := congrArg (liftE e) h
    rw [lift_twist, null] at k
    apply (liftE e).injective
    rw [lift_twist, null, l.S3 _ _ k]
  · intro a b h
    obtain ⟨k,j⟩ := l.S4 _ _ ((cmp a b).mp h)
    constructor
    · rw [cmp, cp]
      exact k
    · intro c
      apply (liftE e).injective
      simp only [lift_twist, j]
  · intro z a b h g
    obtain ⟨k,j⟩ := l.S5 _ _ _ ((cmp z a).mp h) ((cmp z b).mp g)
    constructor
    · rw [cmp, lift_twist]
      exact k
    · exact fun w hw => (cmp z w).mpr (j _ ((lift_sum e _ _ _).mpr hw))

lemma reflect_difference (t : ℝ) {a b : Eff B} (h : twist t a b ≠ textbook a b) :
    twist (A := A) t ≠ textbook := by
  intro eq
  obtain ⟨x,rfl⟩ := (liftE e).surjective a
  obtain ⟨y,rfl⟩ := (liftE e).surjective b
  apply h
  rw [← twist_zero] at eq ⊢
  rw [← lift_twist, ← lift_twist, eq]
end

variable (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]

/-- On every Hilbert space of finite dimension at least 2 the twisted rule with `t ≠ 0` obeys the
five laws and differs from the textbook rule. -/
theorem finite_witness (hn : 2 ≤ Module.finrank ℂ H) (t : ℝ) (ht : t ≠ 0) :
    Laws (A := Op H) (twist t) ∧ twist (A := Op H) t ≠ textbook := by
  let n := Module.finrank ℂ H
  let e : Op H ≃⋆ₐ[ℂ] Mat n :=
    (stdOrthonormalBasis ℂ H).repr.conjStarAlgEquiv.trans Matrix.toEuclideanCLM.symm
  obtain ⟨a,b,_,_,ne⟩ := distinct n hn t ht
  exact ⟨reflect_laws e t (finite_laws n t),
    reflect_difference e t ne⟩

end Dimension
