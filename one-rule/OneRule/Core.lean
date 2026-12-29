/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under the Apache License, Version 2.0, as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Mathlib.Analysis.CStarAlgebra.Fuglede
public import OneRule.Basic

/-!
# When two operators sandwich alike

If `L c L⋆ = R c R⋆` for every `c`, then `L` is a multiple of `R`. With the Fuglede–Putnam theorem
this gives `Twist.core`: if two sandwiches built from `a` and `b` agree in both orders, then `a b =
b a`.
-/

@[expose] public section

universe u v w

noncomputable section
namespace Twist
open scoped InnerProductSpace
open ContinuousLinearMap InnerProductSpace

variable (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Two operators that sandwich every `c` alike differ by a factor. -/
lemma scalar_ratio {L R : Op H} (hl : L ≠ 0)
    (h : ∀ c, L * c * star L = R * c * star R) : ∃ w : ℂ, L = w • R := by
  obtain ⟨y,hy⟩ : ∃ y, L y ≠ 0 := by
    by_contra! he
    exact hl (ContinuousLinearMap.ext he)
  have e : ⟪L y, L y⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hy
  refine ⟨(⟪L y, L y⟫_ℂ)⁻¹ * ⟪R y, L y⟫_ℂ, ContinuousLinearMap.ext fun x => ?_⟩
  have k := congrArg (fun F : Op H => F (L y)) (h (rankOne ℂ x y))
  simp only [mul_apply_eq_comp, rankOne_apply, star_eq_adjoint, adjoint_inner_right, map_smul] at k
  rw [smul_apply, mul_smul, ← k, inv_smul_smul₀ e]

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

lemma power_unit (t : ℝ) {a : A} (ha : IsStrictlyPositive a) : IsUnit (power t a) :=
  ((power_normal t a).star_comm_self.isUnit_mul_iff.mp
    (by rw [abs_power t ha.nonneg]; exact ha.isUnit)).2

omit [PartialOrder A] [StarOrderedRing A] in
lemma phase_comm {N M : A} (hn : IsStarNormal N) (hm : IsStarNormal M)
    {w : ℂ} (hw : w * star w = 1) (e : N*M = w • (M*N)) :
    Commute (N * star N) (M * star M) := by
  have s : SemiconjBy N M (w • M) := by rw [SemiconjBy, smul_mul_assoc, e]
  have k := (s.star_right hm (IsStarNormal.smul _ _)).eq
  rw [star_smul, smul_mul_assoc] at k
  have c : Commute N (M * star M) := by
    rw [Commute, SemiconjBy, ← mul_assoc, e, smul_mul_assoc, mul_assoc, k,
      mul_smul_comm, smul_smul, hw, one_smul, mul_assoc]
  have d : Commute (M * star M) (star N) := SemiconjBy.star_right hn hn c.symm
  exact (c.symm.mul_right d).symm

/-- If the two orders of `a^(1/2 + i t)` and `b^(1/2 + i t)` act alike on every `c`, then `a` and
`b` commute. -/
theorem core (t : ℝ) {a b : Op H} (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b)
    (h : ∀ c : Op H, let N := power t a; let M := power t b
                      N * M * c * star (N * M) = M * N * c * star (M * N)) :
    Commute a b := by
  cases subsingleton_or_nontrivial (Op H) with
  | inl => exact Subsingleton.elim (a*b) (b*a)
  | inr =>
    let N := power t a
    let M := power t b
    have hn := power_unit t ha
    have hm := power_unit t hb
    obtain ⟨w,he⟩ := scalar_ratio H (hn.mul hm).ne_zero h
    have hh : (N*M) * 1 * star (N*M) = (M*N) * 1 * star (M*N) := h 1
    change N*M = w • (M*N) at he
    rw [mul_one, mul_one, he, star_smul, smul_mul_assoc, mul_smul_comm, smul_smul] at hh
    have hr : M*N * star (M*N) ≠ 0 := mul_star_self_eq_zero.not.mpr
      (hm.mul hn).ne_zero
    have hw : w * star w = 1 := smul_left_injective ℂ hr (hh.trans (one_smul ℂ _).symm)
    simpa only [power_abs t ha.nonneg, power_abs t hb.nonneg] using
      phase_comm (power_normal t a) (power_normal t b) hw he
end Twist
end
