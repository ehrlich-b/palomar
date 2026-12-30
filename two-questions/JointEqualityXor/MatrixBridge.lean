module

/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache License, Version 2.0, as described in the file LICENSE.
Authors: Bryan Ehrlich
-/

public import Solution
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Exact 2x2 real rebit and 2x2 complex qubit matrix bridges

Connects the Euclidean Bloch-ball model of `JointEqualityXor` (`d = 2` disk and `d = 3` ball)
directly to standard quantum-mechanical `2 x 2` density matrices and POVM effects:
1. Real rebit (`d = 2`): `2 x 2` real symmetric matrices `ρ = (I + x σ_x + z σ_z) / 2` are
   positive semidefinite iff `x^2 + z^2 ≤ 1`, and `2 x 2` real symmetric effects
   `E = a I + v_x σ_x + v_z σ_z` satisfy `0 ⪯ E ⪯ I` iff `IsEffect ⟨a, ![v_x, v_z]⟩`,
   with Born rule `tr(E ρ) = E.eval r`.
2. Complex qubit (`d = 3`): `2 x 2` complex Hermitian matrices
   `ρ = (I + x σ_x + y σ_y + z σ_z) / 2` are positive semidefinite iff `x^2 + y^2 + z^2 ≤ 1`,
   and `2 x 2` complex Hermitian effects `E = a I + v_x σ_x + v_y σ_y + v_z σ_z` satisfy
   `0 ⪯ E ⪯ I` iff `IsEffect ⟨a, ![v_x, v_y, v_z]⟩`, with Born rule `(tr(E ρ)).re = E.eval r`.
-/

@[expose] public section

namespace JointEqualityXor.MatrixBridge

open scoped BigOperators

noncomputable section

/-! ## 1. Real 2x2 symmetric matrices (rebit, `d = 2`) -/

/-- Real `2 x 2` symmetric matrix `c I + u σ_x + w σ_z`. -/
def realSymMat (c u w : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![c + w, u], ![u, c - w]]

/-- Positive semidefiniteness of a real `2 x 2` matrix via quadratic forms. -/
def RealPSD (M : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ v : Fin 2 → ℝ, 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, v i * M i j * v j

lemma realSymMat_quad (c u w : ℝ) (v : Fin 2 → ℝ) :
    ∑ i : Fin 2, ∑ j : Fin 2, v i * realSymMat c u w i j * v j =
      (c + w) * v 0 ^ 2 + (c - w) * v 1 ^ 2 + 2 * u * (v 0 * v 1) := by
  simp [Fin.sum_univ_two, realSymMat]
  ring

lemma realSymMat_psd_iff (c u w : ℝ) :
    RealPSD (realSymMat c u w) ↔ 0 ≤ c ∧ u ^ 2 + w ^ 2 ≤ c ^ 2 := by
  constructor
  · intro hpsd
    have h0 : 0 ≤ c + w := by
      have h := hpsd ![1, 0]
      rw [realSymMat_quad] at h
      simpa using h
    have h1 : 0 ≤ c - w := by
      have h := hpsd ![0, 1]
      rw [realSymMat_quad] at h
      simpa using h
    refine ⟨by linarith, ?_⟩
    rcases eq_or_lt_of_le h0 with hcw0 | hcw_pos
    · have h := hpsd ![c + 1, -u]
      rw [realSymMat_quad] at h
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
      have hu2 : u ^ 2 = 0 := by nlinarith
      nlinarith
    · have h := hpsd ![u, -(c + w)]
      rw [realSymMat_quad] at h
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
      have hfac : (c + w) * (c ^ 2 - u ^ 2 - w ^ 2) =
          (c + w) * u ^ 2 + (c - w) * (-(c + w)) ^ 2 + 2 * u * (u * -(c + w)) := by ring
      nlinarith
  · rintro ⟨hc, hle⟩ v
    rw [realSymMat_quad]
    have hcw : 0 ≤ c + w := by nlinarith
    rcases eq_or_lt_of_le hcw with hcw0 | hcw_pos
    · have hu0 : u = 0 := by nlinarith
      have hw_eq : w = -c := by linarith
      rw [hw_eq, hu0]
      nlinarith [sq_nonneg (v 1)]
    · have hid : (c + w) * ((c + w) * v 0 ^ 2 + (c - w) * v 1 ^ 2 + 2 * u * (v 0 * v 1)) =
          ((c + w) * v 0 + u * v 1) ^ 2 + (c ^ 2 - u ^ 2 - w ^ 2) * v 1 ^ 2 := by ring
      have hrhs : 0 ≤ ((c + w) * v 0 + u * v 1) ^ 2 + (c ^ 2 - u ^ 2 - w ^ 2) * v 1 ^ 2 := by
        nlinarith [sq_nonneg ((c + w) * v 0 + u * v 1), sq_nonneg (v 1)]
      nlinarith

/-- Rebit density matrix `ρ(r) = (I + r_0 σ_x + r_1 σ_z) / 2` for `r : Space 2`. -/
def rebitState (r : Space 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  realSymMat (1 / 2) (r 0 / 2) (r 1 / 2)

/-- Rebit effect matrix `E = a I + v_0 σ_x + v_1 σ_z` for `E : Effect 2`. -/
def rebitEffect (E : Effect 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  realSymMat E.bias (E.vec 0) (E.vec 1)

theorem rebitState_psd_iff (r : Space 2) :
    RealPSD (rebitState r) ↔ ∑ t : Fin 2, r t ^ 2 ≤ 1 := by
  unfold rebitState
  rw [realSymMat_psd_iff, Fin.sum_univ_two]
  constructor
  · rintro ⟨_, h⟩; linarith
  · intro h; exact ⟨by norm_num, by linarith⟩

theorem rebitEffect_born (E : Effect 2) (r : Space 2) :
    Matrix.trace (rebitEffect E * rebitState r) = E.eval r := by
  rw [Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
  simp [rebitEffect, rebitState, realSymMat, Effect.eval]
  ring

theorem rebitEffect_valid_iff (E : Effect 2) :
    (RealPSD (rebitEffect E) ∧ RealPSD (1 - rebitEffect E)) ↔ IsEffect E := by
  have hsub : (1 : Matrix (Fin 2) (Fin 2) ℝ) - rebitEffect E =
      realSymMat (1 - E.bias) (-E.vec 0) (-E.vec 1) := by
    ext i j
    rw [Matrix.sub_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp [rebitEffect, realSymMat] <;> ring
  rw [hsub, rebitEffect, realSymMat_psd_iff, realSymMat_psd_iff]
  have hsq : (-E.vec 0) ^ 2 + (-E.vec 1) ^ 2 = E.vec 0 ^ 2 + E.vec 1 ^ 2 := by ring
  rw [hsq]
  constructor
  · rintro ⟨⟨ha0, hle0⟩, ⟨ha1, hle1⟩⟩ x hx
    rw [Fin.sum_univ_two] at hx
    have hcs : (E.vec 0 * x 0 + E.vec 1 * x 1) ^ 2 ≤
        (E.vec 0 ^ 2 + E.vec 1 ^ 2) * (x 0 ^ 2 + x 1 ^ 2) := by
      nlinarith [sq_nonneg (E.vec 0 * x 1 - E.vec 1 * x 0)]
    have hprod0 : (E.vec 0 * x 0 + E.vec 1 * x 1) ^ 2 ≤ E.bias ^ 2 := by
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hprod1 : (E.vec 0 * x 0 + E.vec 1 * x 1) ^ 2 ≤ (1 - E.bias) ^ 2 := by
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    unfold Effect.eval
    rw [Fin.sum_univ_two]
    exact ⟨by nlinarith, by nlinarith⟩
  · intro hE
    have h0 := hE (fun _ => 0) (by simp)
    unfold Effect.eval at h0
    simp only [mul_zero, Finset.sum_const_zero, add_zero] at h0
    by_cases hv : E.vec 0 ^ 2 + E.vec 1 ^ 2 = 0
    · refine ⟨⟨h0.1, by nlinarith⟩, ⟨by linarith, by nlinarith⟩⟩
    · have hv_pos : 0 < E.vec 0 ^ 2 + E.vec 1 ^ 2 :=
        lt_of_le_of_ne (by positivity) (Ne.symm hv)
      let nr := Real.sqrt (E.vec 0 ^ 2 + E.vec 1 ^ 2)
      have hnr_pos : 0 < nr := Real.sqrt_pos.mpr hv_pos
      have hnr_sq : nr ^ 2 = E.vec 0 ^ 2 + E.vec 1 ^ 2 := Real.sq_sqrt hv_pos.le
      have hunit_pos : ∑ t : Fin 2, (E.vec t / nr) ^ 2 ≤ 1 := by
        rw [Fin.sum_univ_two, div_pow, div_pow, ← add_div, hnr_sq, div_self hv_pos.ne']
      have hunit_neg : ∑ t : Fin 2, (-E.vec t / nr) ^ 2 ≤ 1 := by
        rw [Fin.sum_univ_two, div_pow, div_pow, neg_sq, neg_sq, ← add_div, hnr_sq, div_self hv_pos.ne']
      have hhi := (hE (fun t => E.vec t / nr) hunit_pos).2
      have hlo := (hE (fun t => -E.vec t / nr) hunit_neg).1
      unfold Effect.eval at hhi hlo
      rw [Fin.sum_univ_two] at hhi hlo
      have hsum_pos : E.vec 0 * (E.vec 0 / nr) + E.vec 1 * (E.vec 1 / nr) = nr := by
        have h1 : E.vec 0 * (E.vec 0 / nr) + E.vec 1 * (E.vec 1 / nr) =
            (E.vec 0 ^ 2 + E.vec 1 ^ 2) / nr := by ring
        rw [h1, ← hnr_sq, sq, mul_div_cancel_right₀ nr hnr_pos.ne']
      have hsum_neg : E.vec 0 * (-E.vec 0 / nr) + E.vec 1 * (-E.vec 1 / nr) = -nr := by
        have h1 : E.vec 0 * (-E.vec 0 / nr) + E.vec 1 * (-E.vec 1 / nr) =
            -(E.vec 0 ^ 2 + E.vec 1 ^ 2) / nr := by ring
        rw [h1, ← hnr_sq, neg_div, sq, mul_div_cancel_right₀ nr hnr_pos.ne']
      rw [hsum_pos] at hhi
      rw [hsum_neg] at hlo
      refine ⟨⟨h0.1, by nlinarith⟩, ⟨by linarith, by nlinarith⟩⟩

/-! ## 2. Complex 2x2 Hermitian matrices (qubit, `d = 3`) -/

/-- Complex `2 x 2` Hermitian matrix `c I + u σ_x + t σ_y + w σ_z`. -/
def hermMat (c u t w : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![((c + w : ℝ) : ℂ), (u : ℂ) - (t : ℂ) * Complex.I],
    ![(u : ℂ) + (t : ℂ) * Complex.I, ((c - w : ℝ) : ℂ)]]

/-- Positive semidefiniteness of a complex `2 x 2` Hermitian matrix via quadratic forms. -/
def ComplexPSD (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ v : Fin 2 → ℂ, 0 ≤ (∑ i : Fin 2, ∑ j : Fin 2, star (v i) * M i j * v j).re

lemma hermMat_quad_re (c u t w : ℝ) (v : Fin 2 → ℂ) :
    (∑ i : Fin 2, ∑ j : Fin 2, star (v i) * hermMat c u t w i j * v j).re =
      (c + w) * ((v 0).re ^ 2 + (v 0).im ^ 2) +
      (c - w) * ((v 1).re ^ 2 + (v 1).im ^ 2) +
      2 * u * ((v 0).re * (v 1).re + (v 0).im * (v 1).im) +
      2 * t * ((v 0).re * (v 1).im - (v 0).im * (v 1).re) := by
  simp [Fin.sum_univ_two, hermMat, Complex.add_re, Complex.sub_re, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

lemma hermMat_psd_iff (c u t w : ℝ) :
    ComplexPSD (hermMat c u t w) ↔ 0 ≤ c ∧ u ^ 2 + t ^ 2 + w ^ 2 ≤ c ^ 2 := by
  constructor
  · intro hpsd
    have h0 : 0 ≤ c + w := by
      have h := hpsd ![1, 0]
      rw [hermMat_quad_re] at h
      simpa using h
    have h1 : 0 ≤ c - w := by
      have h := hpsd ![0, 1]
      rw [hermMat_quad_re] at h
      simpa using h
    refine ⟨by linarith, ?_⟩
    rcases eq_or_lt_of_le h0 with hcw0 | hcw_pos
    · have h := hpsd ![((c + 1 : ℝ) : ℂ), -((u : ℂ) + (t : ℂ) * Complex.I)]
      rw [hermMat_quad_re] at h
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_add, add_zero] at h
      have hut : u ^ 2 + t ^ 2 = 0 := by nlinarith
      nlinarith
    · have h := hpsd ![(u : ℂ) - (t : ℂ) * Complex.I, -((c + w : ℝ) : ℂ)]
      rw [hermMat_quad_re] at h
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
        Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
        zero_sub] at h
      have hfac2 : (c + w) * (c ^ 2 - u ^ 2 - t ^ 2 - w ^ 2) =
          (c + w) * (u ^ 2 + (-t) ^ 2) + (c - w) * ((-(c + w)) ^ 2 + 0 ^ 2) +
          2 * u * (u * -(c + w) + -t * 0) + 2 * t * (u * 0 - -t * -(c + w)) := by ring
      nlinarith
  · rintro ⟨hc, hle⟩ v
    rw [hermMat_quad_re]
    have hcw : 0 ≤ c + w := by nlinarith
    rcases eq_or_lt_of_le hcw with hcw0 | hcw_pos
    · have hu0 : u = 0 := by nlinarith
      have ht0 : t = 0 := by nlinarith
      have hw_eq : w = -c := by linarith
      rw [hw_eq, hu0, ht0]
      nlinarith [sq_nonneg (v 1).re, sq_nonneg (v 1).im]
    · set a0 := (v 0).re
      set b0 := (v 0).im
      set a1 := (v 1).re
      set b1 := (v 1).im
      have hid : (c + w) *
            ((c + w) * (a0 ^ 2 + b0 ^ 2) + (c - w) * (a1 ^ 2 + b1 ^ 2) +
              2 * u * (a0 * a1 + b0 * b1) + 2 * t * (a0 * b1 - b0 * a1)) =
          ((c + w) * a0 + u * a1 + t * b1) ^ 2 +
          ((c + w) * b0 + u * b1 - t * a1) ^ 2 +
          (c ^ 2 - u ^ 2 - t ^ 2 - w ^ 2) * (a1 ^ 2 + b1 ^ 2) := by ring
      have hrhs : 0 ≤ ((c + w) * a0 + u * a1 + t * b1) ^ 2 +
          ((c + w) * b0 + u * b1 - t * a1) ^ 2 +
          (c ^ 2 - u ^ 2 - t ^ 2 - w ^ 2) * (a1 ^ 2 + b1 ^ 2) := by
        nlinarith [sq_nonneg ((c + w) * a0 + u * a1 + t * b1),
          sq_nonneg ((c + w) * b0 + u * b1 - t * a1),
          sq_nonneg a1, sq_nonneg b1]
      nlinarith

/-- Qubit density matrix `ρ(r) = (I + r_0 σ_x + r_1 σ_y + r_2 σ_z) / 2` for `r : Space 3`. -/
def qubitState (r : Space 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  hermMat (1 / 2) (r 0 / 2) (r 1 / 2) (r 2 / 2)

/-- Qubit effect matrix `E = a I + v_0 σ_x + v_1 σ_y + v_2 σ_z` for `E : Effect 3`. -/
def qubitEffect (E : Effect 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  hermMat E.bias (E.vec 0) (E.vec 1) (E.vec 2)

theorem qubitState_psd_iff (r : Space 3) :
    ComplexPSD (qubitState r) ↔ ∑ t : Fin 3, r t ^ 2 ≤ 1 := by
  unfold qubitState
  rw [hermMat_psd_iff, Fin.sum_univ_three]
  constructor
  · rintro ⟨_, h⟩; linarith
  · intro h; exact ⟨by norm_num, by linarith⟩

theorem qubitEffect_born (E : Effect 3) (r : Space 3) :
    (Matrix.trace (qubitEffect E * qubitState r)).re = E.eval r := by
  rw [Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
  simp [qubitEffect, qubitState, hermMat, Effect.eval, Fin.sum_univ_three,
    Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im]
  ring

theorem qubitEffect_valid_iff (E : Effect 3) :
    (ComplexPSD (qubitEffect E) ∧ ComplexPSD (1 - qubitEffect E)) ↔ IsEffect E := by
  have hsub : (1 : Matrix (Fin 2) (Fin 2) ℂ) - qubitEffect E =
      hermMat (1 - E.bias) (-E.vec 0) (-E.vec 1) (-E.vec 2) := by
    ext i j
    rw [Matrix.sub_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp [qubitEffect, hermMat] <;> ring
  rw [hsub, qubitEffect, hermMat_psd_iff, hermMat_psd_iff]
  have hsq : (-E.vec 0) ^ 2 + (-E.vec 1) ^ 2 + (-E.vec 2) ^ 2 =
      E.vec 0 ^ 2 + E.vec 1 ^ 2 + E.vec 2 ^ 2 := by ring
  rw [hsq]
  constructor
  · rintro ⟨⟨ha0, hle0⟩, ⟨ha1, hle1⟩⟩ x hx
    rw [Fin.sum_univ_three] at hx
    have hcs : (E.vec 0 * x 0 + E.vec 1 * x 1 + E.vec 2 * x 2) ^ 2 ≤
        (E.vec 0 ^ 2 + E.vec 1 ^ 2 + E.vec 2 ^ 2) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
      nlinarith [sq_nonneg (E.vec 0 * x 1 - E.vec 1 * x 0),
        sq_nonneg (E.vec 0 * x 2 - E.vec 2 * x 0),
        sq_nonneg (E.vec 1 * x 2 - E.vec 2 * x 1)]
    have hprod0 : (E.vec 0 * x 0 + E.vec 1 * x 1 + E.vec 2 * x 2) ^ 2 ≤ E.bias ^ 2 := by
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    have hprod1 : (E.vec 0 * x 0 + E.vec 1 * x 1 + E.vec 2 * x 2) ^ 2 ≤ (1 - E.bias) ^ 2 := by
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    unfold Effect.eval
    rw [Fin.sum_univ_three]
    exact ⟨by nlinarith, by nlinarith⟩
  · intro hE
    have h0 := hE (fun _ => 0) (by simp)
    unfold Effect.eval at h0
    simp only [mul_zero, Finset.sum_const_zero, add_zero] at h0
    by_cases hv : E.vec 0 ^ 2 + E.vec 1 ^ 2 + E.vec 2 ^ 2 = 0
    · refine ⟨⟨h0.1, by nlinarith⟩, ⟨by linarith, by nlinarith⟩⟩
    · have hv_pos : 0 < E.vec 0 ^ 2 + E.vec 1 ^ 2 + E.vec 2 ^ 2 :=
        lt_of_le_of_ne (by positivity) (Ne.symm hv)
      let nr := Real.sqrt (E.vec 0 ^ 2 + E.vec 1 ^ 2 + E.vec 2 ^ 2)
      have hnr_pos : 0 < nr := Real.sqrt_pos.mpr hv_pos
      have hnr_sq : nr ^ 2 = E.vec 0 ^ 2 + E.vec 1 ^ 2 + E.vec 2 ^ 2 := Real.sq_sqrt hv_pos.le
      have hunit_pos : ∑ t : Fin 3, (E.vec t / nr) ^ 2 ≤ 1 := by
        rw [Fin.sum_univ_three, div_pow, div_pow, div_pow, ← add_div, ← add_div, hnr_sq,
          div_self hv_pos.ne']
      have hunit_neg : ∑ t : Fin 3, (-E.vec t / nr) ^ 2 ≤ 1 := by
        rw [Fin.sum_univ_three, div_pow, div_pow, div_pow, neg_sq, neg_sq, neg_sq,
          ← add_div, ← add_div, hnr_sq, div_self hv_pos.ne']
      have hhi := (hE (fun t => E.vec t / nr) hunit_pos).2
      have hlo := (hE (fun t => -E.vec t / nr) hunit_neg).1
      unfold Effect.eval at hhi hlo
      rw [Fin.sum_univ_three] at hhi hlo
      have hsum_pos : E.vec 0 * (E.vec 0 / nr) + E.vec 1 * (E.vec 1 / nr) +
          E.vec 2 * (E.vec 2 / nr) = nr := by
        have h1 : E.vec 0 * (E.vec 0 / nr) + E.vec 1 * (E.vec 1 / nr) +
            E.vec 2 * (E.vec 2 / nr) = (E.vec 0 ^ 2 + E.vec 1 ^ 2 + E.vec 2 ^ 2) / nr := by ring
        rw [h1, ← hnr_sq, sq, mul_div_cancel_right₀ nr hnr_pos.ne']
      have hsum_neg : E.vec 0 * (-E.vec 0 / nr) + E.vec 1 * (-E.vec 1 / nr) +
          E.vec 2 * (-E.vec 2 / nr) = -nr := by
        have h1 : E.vec 0 * (-E.vec 0 / nr) + E.vec 1 * (-E.vec 1 / nr) +
            E.vec 2 * (-E.vec 2 / nr) = -(E.vec 0 ^ 2 + E.vec 1 ^ 2 + E.vec 2 ^ 2) / nr := by ring
        rw [h1, ← hnr_sq, neg_div, sq, mul_div_cancel_right₀ nr hnr_pos.ne']
      rw [hsum_pos] at hhi
      rw [hsum_neg] at hlo
      refine ⟨⟨h0.1, by nlinarith⟩, ⟨by linarith, by nlinarith⟩⟩

end
end JointEqualityXor.MatrixBridge
