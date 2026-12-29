/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under the Apache License, Version 2.0, as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import OneRule.Phase

/-!
# The separable case

The twisted rule must have `t = 0` by `NoTwist.lean`. So on a separable infinite-dimensional space
only the textbook rule obeys the laws (`Twist.BH.unique`).
-/

@[expose] public section

universe u v w
noncomputable section
namespace Twist.BH
open NormedSpace ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {s : Eff (Op H) → Eff (Op H) → Eff (Op H)}
variable {x y u v p q : Op H}
set_option maxHeartbeats 800000
open TopologicalSpace

lemma two_sep : SeparableSpace Two := by
  have : SeparableSpace Half := seq_sep ℕ ℂ
  infer_instance

lemma two_inf : ¬ FiniteDimensional ℂ Two := by
  intro f
  let e := (WithLp.linearEquiv 2 ℂ (Half × Half)).symm
  have : FiniteDimensional ℂ Half := FiniteDimensional.of_injective
    (e.toLinearMap.comp (LinearMap.inl ℂ Half Half)) (e.injective.comp LinearMap.inl_injective)
  let b : HilbertBasis ℕ ℂ Half := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
  exact Infinite.not_finite b.orthonormal.linearIndependent.finite

/-- On `ℓ² ⊕ ℓ²` only the textbook rule obeys the five laws. -/
theorem unique_two {s : Eff (Op Two) → Eff (Op Two) → Eff (Op Two)} :
    Laws s → Shape s → s = textbook := by
  intro l k
  have := two_sep
  have : Fact (¬ FiniteDimensional ℂ Two) := ⟨two_inf⟩
  obtain ⟨t,rfl⟩ := phase l k
  have d : t = 0 := by_contra fun n => infinite t n l
  rw [d,twist_zero]

variable {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

lemma positive_image (e : Op K ≃⋆ₐ[ℂ] Op H) {a : Op K} (ha : 0 ≤ a) : 0 ≤ e a := by
  have w : star (CFC.sqrt a)*CFC.sqrt a = a := by
    rw [(CFC.sqrt_nonneg _).isSelfAdjoint.star_eq,CFC.sqrt_mul_sqrt_self _ ha]
  rw [← w,map_mul,map_star]
  exact star_mul_self_nonneg _

def sendEff (e : Op K ≃⋆ₐ[ℂ] Op H) (a : Eff (Op K)) : Eff (Op H) :=
  ⟨e a.val,positive_image e a.property.1,by
    have w := positive_image e (sub_nonneg.mpr a.property.2)
    rwa [map_sub,map_one,sub_nonneg] at w⟩

def effEquiv (e : Op K ≃⋆ₐ[ℂ] Op H) : Eff (Op K) ≃ Eff (Op H) where
  toFun := sendEff e
  invFun := sendEff e.symm
  left_inv _ := Subtype.ext (e.symm_apply_apply _)
  right_inv _ := Subtype.ext (e.apply_symm_apply _)

variable (e : Op K ≃⋆ₐ[ℂ] Op H)

lemma send_sum {a b c : Eff (Op K)} :
    sum (effEquiv e a) (effEquiv e b) = some (effEquiv e c) ↔ sum a b = some c := by
  rw [sum_eq,sum_eq]
  change e a.val + e b.val = e c.val ↔ _
  rw [← map_add]; exact e.injective.eq_iff

lemma send_compl (a : Eff (Op K)) : effEquiv e (compl a) = compl (effEquiv e a) :=
  Subtype.ext (show e (1-a.val) = 1-e a.val by rw [map_sub,map_one])

lemma send_textbook (a b : Eff (Op K)) :
    effEquiv e (textbook a b) = textbook (effEquiv e a) (effEquiv e b) := by
  have eq : CFC.sqrt (e a.val) = e (CFC.sqrt a.val) := CFC.sqrt_unique
    (by rw [← map_mul,CFC.sqrt_mul_sqrt_self _ a.property.1])
    (positive_image e (CFC.sqrt_nonneg _))
  apply Subtype.ext
  change e (CFC.sqrt a.val*b.val*CFC.sqrt a.val) =
    CFC.sqrt (e a.val)*e b.val*CFC.sqrt (e a.val)
  rw [eq,map_mul,map_mul]

def pull (e : Op K ≃⋆ₐ[ℂ] Op H) (s : Eff (Op H) → Eff (Op H) → Eff (Op H))
    (a b : Eff (Op K)) : Eff (Op K) := (effEquiv e).symm (s (effEquiv e a) (effEquiv e b))

lemma pull_laws (l : Laws s) : Laws (pull e s) := by
  have z : effEquiv e zero = zero := Subtype.ext (map_zero e)
  have o : effEquiv e one = one := Subtype.ext (map_one e)
  have w (a b) : effEquiv e (pull e s a b) = s (effEquiv e a) (effEquiv e b) :=
    (effEquiv e).apply_symm_apply _
  have m (a b) : Compatible (pull e s) a b ↔ Compatible s (effEquiv e a) (effEquiv e b) := by
    rw [Compatible,Compatible,← (effEquiv e).injective.eq_iff,w,w]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro a b c d k
    rw [← send_sum e,w,w,w]
    exact l.S1 _ _ _ _ ((send_sum e).mpr k)
  · intro a
    apply (effEquiv e).injective
    rw [w,o,l.S2]
  · intro a b k
    have d := congrArg (effEquiv e) k
    rw [w,z] at d
    apply (effEquiv e).injective
    rw [w,z,l.S3 _ _ d]
  · intro a b k
    obtain ⟨c,d⟩ := l.S4 _ _ ((m a b).mp k)
    constructor
    · rw [m,send_compl]; exact c
    · intro f
      apply (effEquiv e).injective
      rw [w,w,w,w,d]
  · intro a b c f g
    obtain ⟨k,d⟩ := l.S5 _ _ _ ((m a b).mp f) ((m a c).mp g)
    constructor
    · rw [m,w]; exact k
    · intro i j
      exact (m a i).mpr (d _ ((send_sum e).mpr j))

/-- On every separable infinite-dimensional space only the textbook rule obeys the five laws. -/
theorem unique [Fact (¬ FiniteDimensional ℂ H)] [SeparableSpace H] :
    Laws s → s = textbook := by
  intro l
  have := two_sep
  obtain ⟨u⟩ := hilbertEquiv (H := Two) (K := H) two_inf Fact.out
  let e := u.conjStarAlgEquiv
  have lp := pull_laws e l
  have w := unique_two lp (shape lp)
  funext a b
  obtain ⟨x,rfl⟩ := (effEquiv e).surjective a
  obtain ⟨y,rfl⟩ := (effEquiv e).surjective b
  have k := congrArg (effEquiv e) (congrFun (congrFun w x) y)
  rwa [pull,Equiv.apply_symm_apply,send_textbook] at k

end Twist.BH

namespace Twist.BH
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [Fact (¬ FiniteDimensional ℂ H)] [TopologicalSpace.SeparableSpace H]
variable {s : Eff (Op H) → Eff (Op H) → Eff (Op H)}

/-- The same from S1, S2 and S4 alone. -/
theorem unique_three (h : Three s) : s = textbook := unique (laws_three h)

end Twist.BH
