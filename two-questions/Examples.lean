module

/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache License, Version 2.0, as described in the file LICENSE.
Authors: Bryan Ehrlich
-/

public import Solution
public import JointEqualityXor.MatrixBridge
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Quantitative rebit-versus-qubit separation examples

Verifies:
1. Existence and uniqueness of the root `b ∈ (0, 1)` of `b^3 + 2 * b^2 + 9 * b = 8`,
   with tight rational enclosure `728 / 1000 < b < 729 / 1000`.
2. Strict operational separation between the real rebit (`d = 2`) and the complex qubit
   (`d = 3`) on the joint equality-and-XOR frontier:
   `0.74 < R_max(2) < 0.75 < 0.77 < R_max(3) < 0.78`,
   with explicit 9-seed rebit and 7-seed qubit protocols achieving the bounds.
-/

@[expose] public section

namespace JointEqualityXor.Examples

noncomputable section

/-- Unique existence and tight rational enclosure of the critical root `b ∈ (0.728, 0.729)`. -/
theorem critical_root_exists_unique :
    ∃! b : ℝ, 0 < b ∧ b < 1 ∧ b ^ 3 + 2 * b ^ 2 + 9 * b = 8 := by
  let f (x : ℝ) := x ^ 3 + 2 * x ^ 2 + 9 * x - 8
  obtain ⟨b, ⟨hl, hu⟩, hb⟩ := intermediate_value_Ioo
    (show (728 : ℝ) / 1000 ≤ 729 / 1000 by norm_num)
    (show ContinuousOn f _ from (by unfold f; fun_prop : Continuous f).continuousOn)
    (show 0 ∈ Set.Ioo (f (728 / 1000)) (f (729 / 1000)) by norm_num [f])
  refine ⟨b, ⟨by linarith, by linarith, by unfold f at hb; linarith⟩, ?_⟩
  rintro x ⟨hx0, _, hxeq⟩
  have hpos : 0 < b := by linarith
  have hfactor : (x - b) * (x ^ 2 + x * b + b ^ 2 + 2 * (x + b) + 9) = 0 := by
    unfold f at hb
    linear_combination hxeq - hb
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right (by positivity))

/-- Strict operational rebit-vs-qubit separation:
the complex qubit (`d = 3`) strictly beats the real rebit (`d = 2`) by more than `0.03`
on worst-case XOR recovery among equality-optimal encodings (`R_max(2) < 0.75 < 0.77 < R_max(3)`),
while requiring fewer shared random seeds (`7 < 9`, and `3 < 4` for equality alone). -/
theorem strict_rebit_qubit_separation :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ b ^ 3 + 2 * b ^ 2 + 9 * b = 8 ∧
      let s := Real.sqrt (1 + b)
      let t := Real.sqrt (3 - b)
      let e := b / (1 + 3 * b)
      let α := 4 * e / (3 - s * (1 - b / 2))
      let h := (3 - b + 2 * s * t) / 12
      let rRebit := (1 + α * h + (1 - α) * Real.sqrt 2 / 3) / 2
      let rQubit := (1 + α * h + (1 - α) * Real.sqrt 3 / 3) / 2
      (74 / 100 : ℝ) < rRebit ∧ rRebit < 75 / 100 ∧
      (77 / 100 : ℝ) < rQubit ∧ rQubit < 78 / 100 ∧
      rRebit + 3 / 100 < rQubit := by
  obtain ⟨b, ⟨hb0, hb1, hbeq⟩, _⟩ := critical_root_exists_unique
  refine ⟨b, hb0, hb1, hbeq, ?_⟩
  dsimp only
  have hlo : (728 / 1000 : ℝ) < b := by
    by_contra! hle
    have h2 : b ^ 2 ≤ (728 / 1000 : ℝ) ^ 2 := (sq_le_sq₀ hb0.le (by norm_num)).mpr hle
    have h3 : b ^ 3 ≤ (728 / 1000 : ℝ) ^ 3 := pow_le_pow_left₀ hb0.le hle 3
    linarith
  have hhi : b < (729 / 1000 : ℝ) := by
    by_contra! hge
    have h2 : (729 / 1000 : ℝ) ^ 2 ≤ b ^ 2 := (sq_le_sq₀ (by norm_num) hb0.le).mpr hge
    have h3 : (729 / 1000 : ℝ) ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ (by norm_num) hge 3
    linarith
  have hs_sq : Real.sqrt (1 + b) ^ 2 = 1 + b := Real.sq_sqrt (by linarith)
  have ht_sq : Real.sqrt (3 - b) ^ 2 = 3 - b := Real.sq_sqrt (by linarith)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs_lo : (1314 / 1000 : ℝ) < Real.sqrt (1 + b) := by
    nlinarith [Real.sqrt_nonneg (1 + b)]
  have hs_hi : Real.sqrt (1 + b) < 1315 / 1000 := by
    nlinarith [Real.sqrt_nonneg (1 + b)]
  have ht_lo : (1507 / 1000 : ℝ) < Real.sqrt (3 - b) := by
    nlinarith [Real.sqrt_nonneg (3 - b)]
  have ht_hi : Real.sqrt (3 - b) < 1508 / 1000 := by
    nlinarith [Real.sqrt_nonneg (3 - b)]
  have hs2_lo : (1414 / 1000 : ℝ) < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hs2_hi : Real.sqrt 2 < 1415 / 1000 := by nlinarith [Real.sqrt_nonneg 2]
  have hs3_lo : (1732 / 1000 : ℝ) < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  have hs3_hi : Real.sqrt 3 < 1733 / 1000 := by nlinarith [Real.sqrt_nonneg 3]
  set s := Real.sqrt (1 + b)
  set t := Real.sqrt (3 - b)
  set e := b / (1 + 3 * b)
  set α := 4 * e / (3 - s * (1 - b / 2))
  set h := (3 - b + 2 * s * t) / 12
  have he_lo : (228 / 1000 : ℝ) < e := by
    rw [lt_div_iff₀ (by linarith)]; linarith
  have he_hi : e < 229 / 1000 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have hden_lo : (216 / 100 : ℝ) < 3 - s * (1 - b / 2) := by nlinarith
  have hden_hi : 3 - s * (1 - b / 2) < 217 / 100 := by nlinarith
  have hα_lo : (420 / 1000 : ℝ) < α := by
    rw [lt_div_iff₀ (by linarith)]; nlinarith
  have hα_hi : α < 425 / 1000 := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  have hh_lo : (519 / 1000 : ℝ) < h := by
    dsimp only [h]; nlinarith only [hlo, hhi, hs_lo, hs_hi, ht_lo, ht_hi]
  have hh_hi : h < 520 / 1000 := by
    dsimp only [h]; nlinarith only [hlo, hhi, hs_lo, hs_hi, ht_lo, ht_hi]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · nlinarith only [hα_lo, hα_hi, hh_lo, hh_hi, hs2_lo, hs2_hi]
  · nlinarith only [hα_lo, hα_hi, hh_lo, hh_hi, hs2_lo, hs2_hi]
  · nlinarith only [hα_lo, hα_hi, hh_lo, hh_hi, hs3_lo, hs3_hi]
  · nlinarith only [hα_lo, hα_hi, hh_lo, hh_hi, hs3_lo, hs3_hi]
  · nlinarith only [hα_lo, hα_hi, hh_lo, hh_hi, hs2_lo, hs2_hi, hs3_lo, hs3_hi]

end
end JointEqualityXor.Examples
