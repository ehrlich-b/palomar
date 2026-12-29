/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under the Apache License, Version 2.0, as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import OneRule.OrderUnitSpace

/-!
# The sandwich `√a · b · √a`

In a C⋆-algebra, `√a · b · √a = √b · a · √b` if and only if `a b = b a` (`CStarConverse.criterion`).
The proof uses the Fuglede–Putnam theorem. The file also makes the self-adjoint elements an order
unit space.
-/

@[expose] public section

universe u v w

noncomputable section
open OrderEffects Filter Topology
namespace CStarConverse

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
open CFC

/-- `√a · b · √a`. -/
def sandwich (a b : A) : A := sqrt a * b * sqrt a

lemma sqrtComm {a b : A} (h : Commute a b) : Commute (sqrt a) b := by
  rw [sqrt_eq_cfc]
  exact h.cfc_nnreal _

lemma pair {a b : A} (hb : 0 ≤ b) :
    sqrt a * sqrt b * (sqrt b * sqrt a) = sandwich a b := by
  rw [← mul_assoc, mul_assoc (sqrt a), sqrt_mul_sqrt_self _ hb]
  rfl

lemma adjPair (a b : A) : star (sqrt a * sqrt b) = sqrt b * sqrt a := by
  rw [star_mul, (IsSelfAdjoint.of_nonneg (sqrt_nonneg b)).star_eq,
    (IsSelfAdjoint.of_nonneg (sqrt_nonneg a)).star_eq]

lemma sandwich_eq_mul {a b : A} (ha : 0 ≤ a) (h : Commute a b) :
    sandwich a b = a * b := by
  rw [sandwich, mul_assoc, ← (sqrtComm h).eq, ← mul_assoc, sqrt_mul_sqrt_self _ ha]

/-- `√a · b · √a = √b · a · √b` if and only if `a` and `b` commute. -/
theorem criterion {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    sandwich a b = sandwich b a ↔ Commute a b := by
  constructor
  · intro h
    have n1 : IsStarNormal (sqrt b * sqrt a) := by
      constructor
      rw [adjPair]
      exact (pair hb).trans (h.trans (pair ha).symm)
    have n2 : IsStarNormal (sqrt a * sqrt b) := by
      constructor
      rw [adjPair]
      exact (pair ha).trans (h.symm.trans (pair hb).symm)
    have k : SemiconjBy (sqrt a) (sqrt b * sqrt a) (sqrt a * sqrt b) :=
      (mul_assoc _ _ _).symm
    have t := (k.star_right n1 n2).eq
    rw [adjPair, adjPair, ← mul_assoc, mul_assoc (sqrt b), sqrt_mul_sqrt_self _ ha] at t
    have u : Commute a (sqrt b) := t
    simpa only [sqrt_mul_sqrt_self _ hb] using u.mul_right u
  · intro h
    rw [sandwich_eq_mul ha h, sandwich_eq_mul hb h.symm, h.eq]

/-- If `√a · b · √a = 0`, then `√b · a · √b = 0`. -/
theorem reverseZero {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : sandwich a b = 0) : sandwich b a = 0 := by
  have h0 : sqrt a * sqrt b = 0 := by
    apply mul_star_self_eq_zero.mp
    rw [adjPair, pair hb, h]
  rw [← pair ha, h0, mul_zero]

/-- If `√a · b · √a = √b · a · √b`, then the sandwiches compose: `a ∘ (b ∘ c) = (a ∘ b) ∘ c`. -/
theorem assoc {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : sandwich a b = sandwich b a) (c : A) :
    sandwich a (sandwich b c) = sandwich (sandwich a b) c := by
  have k := (sqrtComm (sqrtComm ((criterion ha hb).mp h)).symm).symm
  have s : sqrt (sandwich a b) = sqrt a * sqrt b := by
    apply sqrt_unique _ (k.mul_nonneg (sqrt_nonneg a) (sqrt_nonneg b))
    exact (congrArg (fun z => sqrt a * sqrt b * z) k.eq).trans (pair hb)
  change _ = sqrt (sandwich a b) * c * sqrt (sandwich a b)
  rw [s]
  conv_rhs => rhs; rw [k.eq]
  simp only [sandwich, mul_assoc]

/-- For a self-adjoint element the norm is the least `r` with `-r ≤ x ≤ r`. -/
lemma normBounds {x : A} (hx : IsSelfAdjoint x) {r : ℝ} (hr : 0 ≤ r) :
    ‖x‖ ≤ r ↔ -(r • (1 : A)) ≤ x ∧ x ≤ r • (1 : A) := by
  obtain _ | _ := subsingleton_or_nontrivial A
  · simp only [Subsingleton.elim x 0, norm_zero, hr, true_iff]
    exact ⟨le_of_eq (Subsingleton.elim _ _), le_of_eq (Subsingleton.elim _ _)⟩
  rw [← Algebra.algebraMap_eq_smul_one, ← map_neg,
    algebraMap_le_iff_le_spectrum hx, le_algebraMap_iff_spectrum_le hx]
  constructor
  · intro h
    have k (t : ℝ) (ht : t ∈ spectrum ℝ x) : |t| ≤ r :=
      (Real.norm_eq_abs t).symm.trans_le ((spectrum.norm_le_norm_of_mem ht).trans h)
    exact ⟨fun t ht => (abs_le.mp (k t ht)).1, fun t ht => (abs_le.mp (k t ht)).2⟩
  · rintro ⟨lo, hi⟩
    rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum _ hx with h | h
    · exact hi _ h
    · exact neg_le_neg_iff.mp (lo _ h)

/-- The self-adjoint elements with their order, their norm and the unit `1`. -/
scoped instance saOrder : OrderUnitSpace (selfAdjoint A) where
  toNormedAddCommGroup := inferInstance
  toNormedSpace := inferInstance
  toPartialOrder := inferInstance
  add_le_add_left a b h c := add_le_add_right (show (a : A) ≤ b from h) (c : A)
  ousUnit := 1
  smul_nonneg_mono r hr a b h := show r • (a : A) ≤ r • (b : A) from
    smul_le_smul_of_nonneg_left h hr
  ousUnit_nonneg := (zero_le_one : (0 : A) ≤ 1)
  archimedean x := ⟨‖(x : A)‖, norm_nonneg _,
    ((normBounds (A := A) x.property (norm_nonneg _)).mp le_rfl).2⟩

lemma saNorm : OrderNorm (selfAdjoint A) :=
  fun x _ hr => normBounds (A := A) x.property hr

end CStarConverse
end
