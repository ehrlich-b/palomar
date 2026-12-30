module

/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache License, Version 2.0, as described in the file LICENSE.
Authors: Bryan Ehrlich
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.LinearCombination

/-!
# Core supporting inequality and exact extremizer classification

Proves the supporting inequality `T - b * F ≤ 4 * (1 - b)` for single-seed prepare-and-measure
protocols on the closed unit ball of `ℝ^d` (`d ≥ 2`), and classifies every saturating seed into
two disjoint normal forms:
- **Type A (`IsTypeA`):** four active columns, centered unit vectors `‖r i‖ = 1`, `∑ i, r i = 0`,
  and projective effects `a j = 1/2`, `v j = (1/2) • r j` (so `T = 4`).
- **Type B (`IsTypeB`):** two active columns `J = {a₀, a₁}` with an orthonormal plane `(e₀, e₁)`,
  active preparations `((1 - b)/2) • e₀ ± (s * t / 2) • e₁`, inactive preparations `-e₀`,
  active effects `⟨1/2, (s/4) • e₀ ± (t/4) • e₁⟩`, and zero inactive effects.
-/

@[expose] public section

namespace JointEqualityXor.Internal

open Finset
open scoped BigOperators RealInnerProductSpace

noncomputable section

/-- Four labels represented as pairs of bits. -/
abbrev Label := Bool × Bool

/-- `d`-dimensional Euclidean space. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

lemma card_label : Fintype.card Label = 4 := by decide

/-! ## 1. Critical root identities -/

/-- Exact arithmetic properties of the unique root `b ∈ (0, 1)` of `b^3 + 2 b^2 + 9 b = 8`. -/
structure RootSpec (b : ℝ) : Prop where
  pos : 0 < b
  lt_one : b < 1
  poly : b ^ 3 + 2 * b ^ 2 + 9 * b = 8

lemma RootSpec.gt_72 {b : ℝ} (hb : RootSpec b) : (72 / 100 : ℝ) < b := by
  by_contra! hle
  have hsq : b ^ 2 ≤ (72 / 100 : ℝ) ^ 2 := (sq_le_sq₀ hb.pos.le (by norm_num)).mpr hle
  have hcb : b ^ 3 ≤ (72 / 100 : ℝ) ^ 3 := pow_le_pow_left₀ hb.pos.le hle 3
  linarith [hb.poly]

lemma RootSpec.lt_73 {b : ℝ} (hb : RootSpec b) : b < (73 / 100 : ℝ) := by
  by_contra! hge
  have hsq : (73 / 100 : ℝ) ^ 2 ≤ b ^ 2 := (sq_le_sq₀ (by norm_num) hb.pos.le).mpr hge
  have hcb : (73 / 100 : ℝ) ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ (by norm_num) hge 3
  linarith [hb.poly]

lemma RootSpec.s_sq {b : ℝ} (hb : RootSpec b) : Real.sqrt (1 + b) ^ 2 = 1 + b :=
  Real.sq_sqrt (by linarith [hb.pos])

lemma RootSpec.t_sq {b : ℝ} (hb : RootSpec b) : Real.sqrt (3 - b) ^ 2 = 3 - b :=
  Real.sq_sqrt (by linarith [hb.lt_one])

lemma RootSpec.s_pos {b : ℝ} (hb : RootSpec b) : 0 < Real.sqrt (1 + b) :=
  Real.sqrt_pos.mpr (by linarith [hb.pos])

lemma RootSpec.t_pos {b : ℝ} (hb : RootSpec b) : 0 < Real.sqrt (3 - b) :=
  Real.sqrt_pos.mpr (by linarith [hb.lt_one])

lemma RootSpec.s_mul_one_add {b : ℝ} (hb : RootSpec b) :
    Real.sqrt (1 + b) * (1 + b) = 3 - b := by
  have hs := hb.s_sq
  have hpos := hb.s_pos
  have hsq : (Real.sqrt (1 + b) * (1 + b)) ^ 2 = (3 - b) ^ 2 := by
    rw [mul_pow, hs]
    linear_combination hb.poly
  exact (sq_eq_sq₀ (mul_nonneg hpos.le (by linarith [hb.pos]))
    (by linarith [hb.lt_one])).mp hsq

lemma RootSpec.s_bounds {b : ℝ} (hb : RootSpec b) :
    1 < Real.sqrt (1 + b) ∧ Real.sqrt (1 + b) < 2 := by
  have hs := hb.s_sq
  have hpos := hb.s_pos
  exact ⟨by nlinarith [hb.pos], by nlinarith [hb.lt_one]⟩

/-- Denominator `4 - T_B = 3 - s * (1 - b/2)` is strictly positive (`> 2`). -/
lemma RootSpec.four_sub_TB_pos {b : ℝ} (hb : RootSpec b) :
    0 < 3 - Real.sqrt (1 + b) * (1 - b / 2) := by
  have ⟨hs1, hs2⟩ := hb.s_bounds
  have h72 := hb.gt_72
  have h73 := hb.lt_73
  nlinarith

/-- `0 < α < 1` where `α = 4 * e / (3 - s * (1 - b / 2))`. -/
lemma RootSpec.alpha_bounds {b : ℝ} (hb : RootSpec b) :
    let s := Real.sqrt (1 + b)
    let e := b / (1 + 3 * b)
    let α := 4 * e / (3 - s * (1 - b / 2))
    0 < α ∧ α < 1 := by
  intro s e α
  have hden1 : 0 < 1 + 3 * b := by linarith [hb.pos]
  have hden2 : 0 < 3 - s * (1 - b / 2) := hb.four_sub_TB_pos
  have he : 0 < e := div_pos hb.pos hden1
  refine ⟨div_pos (by linarith) hden2, ?_⟩
  rw [div_lt_one hden2]
  have h72 := hb.gt_72
  have h73 := hb.lt_73
  have hs2 : s < 14 / 10 := by
    have hsq : s ^ 2 = 1 + b := hb.s_sq
    nlinarith [hb.s_pos]
  have he_lt : e < 1 / 4 := by
    rw [div_lt_div_iff₀ hden1 (by norm_num)]
    linarith
  nlinarith

/-- The distinguished Type B Walsh length `(3 - b)/4` strictly exceeds the other two `s * t / 4`. -/
lemma RootSpec.walshB_strict {b : ℝ} (hb : RootSpec b) :
    Real.sqrt (1 + b) * Real.sqrt (3 - b) / 4 < (3 - b) / 4 := by
  have hs := hb.s_sq
  have ht := hb.t_sq
  have hpos := mul_nonneg hb.s_pos.le hb.t_pos.le
  have h3b : 0 ≤ 3 - b := by linarith [hb.lt_one]
  have hlt : (Real.sqrt (1 + b) * Real.sqrt (3 - b)) ^ 2 < (3 - b) ^ 2 := by
    rw [mul_pow, hs, ht]
    nlinarith [hb.lt_one]
  have hlt' : Real.sqrt (1 + b) * Real.sqrt (3 - b) < 3 - b := by
    nlinarith
  linarith

/-! ## 2. Effect characterization and Cauchy-Schwarz equality helpers -/

/-- Exact characterization of bounded affine effects on the closed unit ball. -/
lemma isEffect_iff_norm_le {d : ℕ} (a : ℝ) (v : Space d) :
    (∀ x : Space d, ‖x‖ ≤ 1 → 0 ≤ a + ⟪v, x⟫ ∧ a + ⟪v, x⟫ ≤ 1) ↔
      ‖v‖ ≤ a ∧ ‖v‖ ≤ 1 - a := by
  constructor
  · intro hE
    by_cases hz : v = 0
    · have h0 := hE 0 (by simp)
      rw [hz, norm_zero, inner_zero_left, add_zero] at *
      exact ⟨h0.1, by linarith [h0.2]⟩
    · let u := ‖v‖⁻¹ • v
      have hu : ‖u‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hz
      have hvu : ⟪v, u⟫ = ‖v‖ := by
        unfold u
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
        have hne := norm_ne_zero_iff.mpr hz
        field_simp
      have h1 := (hE (-u) (by simp [hu])).1
      have h2 := (hE u (by simp [hu])).2
      rw [inner_neg_right, hvu] at h1
      rw [hvu] at h2
      constructor <;> linarith
  · rintro ⟨h0, h1⟩ x hx
    have hcs : |⟪v, x⟫| ≤ ‖v‖ :=
      (abs_real_inner_le_norm v x).trans (mul_le_of_le_one_right (norm_nonneg v) hx)
    have hbd := abs_le.mp hcs
    constructor <;> linarith

/-- Equality in `⟪u, x⟫ ≤ ‖u‖` for `u ≠ 0` and `‖x‖ ≤ 1` forces `x = ‖u‖⁻¹ • u` (unit vector). -/
lemma eq_unit_of_inner_eq_norm {d : ℕ} {u x : Space d} (hu : u ≠ 0) (hx : ‖x‖ ≤ 1)
    (heq : ⟪u, x⟫ = ‖u‖) : x = ‖u‖⁻¹ • u := by
  have hnu : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hsq : ‖x - ‖u‖⁻¹ • u‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm, heq, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hu))]
    have hmul : ‖u‖⁻¹ * ‖u‖ = 1 := inv_mul_cancel₀ hnu
    have hsq1 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    rw [hmul]
    nlinarith
  have hzero : ‖x - ‖u‖⁻¹ • u‖ = 0 := by nlinarith [norm_nonneg (x - ‖u‖⁻¹ • u)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- Equality in `⟪v, H⟫ ≤ ‖v‖ * ‖H‖` for `H ≠ 0` forces `v = (‖v‖ / ‖H‖) • H`. -/
lemma eq_smul_of_inner_eq_mul_norm {d : ℕ} {v H : Space d} (hH : H ≠ 0)
    (heq : ⟪v, H⟫ = ‖v‖ * ‖H‖) : v = (‖v‖ / ‖H‖) • H := by
  have hnH : ‖H‖ ≠ 0 := norm_ne_zero_iff.mpr hH
  have hsq : ‖v - (‖v‖ / ‖H‖) • H‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, real_inner_smul_right, heq, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (norm_nonneg v) (norm_nonneg H))]
    field_simp [hnH]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-! ## 3. Single-seed scores, supporting bound, and exact equality classification -/

/-- Acceptance table of a single seed `(r, a, v)`. -/
def seedTable {d : ℕ} (r : Label → Space d) (a : Label → ℝ) (v : Label → Space d)
    (i j : Label) : ℝ :=
  a j + ⟪v j, r i⟫

/-- Sum of diagonal entries of a table. -/
def trueScore (P : Label → Label → ℝ) : ℝ :=
  ∑ i, P i i

/-- Sum of off-diagonal entries of a table. -/
def falseScore (P : Label → Label → ℝ) : ℝ :=
  ∑ i, ∑ j ∈ univ.erase i, P i j

lemma falseScore_eq (P : Label → Label → ℝ) :
    falseScore P = (∑ i, ∑ j, P i j) - trueScore P := by
  simp [falseScore, sum_erase_eq_sub (mem_univ _), sum_sub_distrib, trueScore]

/-- Column contribution to `trueScore - b * falseScore`. -/
def colScore (b : ℝ) (P : Label → Label → ℝ) (j : Label) : ℝ :=
  (1 + b) * P j j - b * ∑ i, P i j

lemma score_eq_sum_colScore (b : ℝ) (P : Label → Label → ℝ) :
    trueScore P - b * falseScore P = ∑ j, colScore b P j := by
  rw [falseScore_eq, trueScore, sum_comm (f := P)]
  simp only [colScore, sum_sub_distrib, ← mul_sum]
  ring

/-- Linear combination `(1 + b) • x - b • y`. -/
def coeff {d : ℕ} (b : ℝ) (x y : Space d) : Space d :=
  (1 + b) • x - b • y

lemma colScore_formula {d : ℕ} (b : ℝ) (r : Label → Space d) (a : Label → ℝ)
    (v : Label → Space d) (j : Label) :
    colScore b (seedTable r a v) j =
      (1 - 3 * b) * a j + ⟪v j, coeff b (r j) (∑ i, r i)⟫ := by
  unfold colScore seedTable coeff
  rw [sum_add_distrib, sum_const, card_univ, card_label, nsmul_eq_mul, Nat.cast_ofNat,
    ← inner_sum, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  ring

/-- **Type A normal form:** four active columns, centered unit vectors, projective effects. -/
def IsTypeA {d : ℕ} (r : Label → Space d) (a : Label → ℝ) (v : Label → Space d) : Prop :=
  (∀ i, ‖r i‖ = 1) ∧
  (∑ i, r i = 0) ∧
  (∀ j, a j = 1 / 2 ∧ v j = (1 / 2 : ℝ) • r j)

/-- **Type B normal form:** two active columns `J = {a0, a1}` with orthonormal frame `(e0, e1)`. -/
def IsTypeB {d : ℕ} (b : ℝ) (J : Finset Label)
    (r : Label → Space d) (a : Label → ℝ) (v : Label → Space d) : Prop :=
  let s := Real.sqrt (1 + b)
  let t := Real.sqrt (3 - b)
  ∃ (a0 a1 : Label) (e0 e1 : Space d),
    a0 ≠ a1 ∧ J = {a0, a1} ∧
    ‖e0‖ = 1 ∧ ‖e1‖ = 1 ∧ ⟪e0, e1⟫ = 0 ∧
    r a0 = ((1 - b) / 2) • e0 + (s * t / 2) • e1 ∧
    r a1 = ((1 - b) / 2) • e0 - (s * t / 2) • e1 ∧
    (∀ c, c ∉ J → r c = -e0) ∧
    a a0 = 1 / 2 ∧ v a0 = (s / 4) • e0 + (t / 4) • e1 ∧
    a a1 = 1 / 2 ∧ v a1 = (s / 4) • e0 - (t / 4) • e1 ∧
    (∀ c, c ∉ J → a c = 0 ∧ v c = 0)

/-- Exact column bound for an active column (`0 < colScore`), plus equality characterization. -/
private lemma positive_column_bound {d : ℕ} {b : ℝ} (hb : RootSpec b)
    (r : Label → Space d) (a : Label → ℝ) (v : Label → Space d)
    (hv : ∀ j, ‖v j‖ ≤ a j ∧ ‖v j‖ ≤ 1 - a j)
    (j : Label) (hj : 0 < colScore b (seedTable r a v) j) :
    let H := coeff b (r j) (∑ i, r i)
    H ≠ 0 ∧ 0 < 1 - 3 * b + ‖H‖ ∧
    2 * colScore b (seedTable r a v) j ≤ 1 - 3 * b + ‖H‖ ∧
    (2 * colScore b (seedTable r a v) j = 1 - 3 * b + ‖H‖ →
      a j = 1 / 2 ∧ v j = (1 / 2 : ℝ) • (‖H‖⁻¹ • H)) := by
  intro H
  have heq : colScore b (seedTable r a v) j = (1 - 3 * b) * a j + ⟪v j, H⟫ :=
    colScore_formula b r a v j
  have hc : 1 - 3 * b < 0 := by linarith [hb.gt_72]
  have h1 : (1 - 3 * b) * a j ≤ (1 - 3 * b) * ‖v j‖ :=
    mul_le_mul_of_nonpos_left (hv j).1 hc.le
  have h2 : ⟪v j, H⟫ ≤ ‖v j‖ * ‖H‖ := real_inner_le_norm (v j) H
  have hbound : colScore b (seedTable r a v) j ≤ ‖v j‖ * (1 - 3 * b + ‖H‖) := by linarith
  have hp : 0 < 1 - 3 * b + ‖H‖ := by
    by_contra! hn
    linarith [mul_nonpos_of_nonneg_of_nonpos (norm_nonneg (v j)) hn]
  have hH : H ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hp
    linarith
  have hv_half : 2 * ‖v j‖ ≤ 1 := by linarith [(hv j).1, (hv j).2]
  have hmain : 2 * colScore b (seedTable r a v) j ≤ 1 - 3 * b + ‖H‖ := by
    nlinarith
  refine ⟨hH, hp, hmain, fun hsat => ?_⟩
  have hv_eq : ‖v j‖ = 1 / 2 := by nlinarith
  have ha_eq : a j = 1 / 2 := by nlinarith [(hv j).1, (hv j).2]
  have hinner_eq : ⟪v j, H⟫ = ‖v j‖ * ‖H‖ := by nlinarith
  have hveq : v j = (‖v j‖ / ‖H‖) • H := eq_smul_of_inner_eq_mul_norm hH hinner_eq
  rw [hv_eq, div_eq_mul_inv, mul_smul] at hveq
  exact ⟨ha_eq, hveq⟩

private lemma row_bound_with_eq {d : ℕ} {b : ℝ} (hb : RootSpec b)
    (J : Finset Label) (r m : Label → Space d) (hr : ∀ i, ‖r i‖ ≤ 1) :
    (∑ j ∈ J, ⟪m j, coeff b (r j) (∑ i, r i)⟫) ≤
      (∑ i ∈ J, ‖coeff b (m i) (∑ j ∈ J, m j)‖) +
        (4 - J.card : ℝ) * b * ‖∑ j ∈ J, m j‖ ∧
    ((∑ j ∈ J, ⟪m j, coeff b (r j) (∑ i, r i)⟫) =
        (∑ i ∈ J, ‖coeff b (m i) (∑ j ∈ J, m j)‖) +
          (4 - J.card : ℝ) * b * ‖∑ j ∈ J, m j‖ →
      (∀ i ∈ J, ⟪coeff b (m i) (∑ j ∈ J, m j), r i⟫ = ‖coeff b (m i) (∑ j ∈ J, m j)‖) ∧
      (∀ i ∈ Jᶜ, ⟪(-b) • (∑ j ∈ J, m j), r i⟫ = ‖(-b) • (∑ j ∈ J, m j)‖)) := by
  let M := ∑ j ∈ J, m j
  have hrew : (∑ j ∈ J, ⟪m j, coeff b (r j) (∑ i, r i)⟫) =
      (∑ i ∈ J, ⟪coeff b (m i) M, r i⟫) + ∑ i ∈ Jᶜ, ⟪(-b) • M, r i⟫ := by
    simp only [coeff, inner_sub_right, inner_sub_left, real_inner_smul_left,
      real_inner_smul_right, sum_sub_distrib, ← mul_sum]
    rw [← sum_inner, inner_sum, ← sum_add_sum_compl J (fun i => ⟪M, r i⟫)]
    ring
  have hbd (x : Space d) (i : Label) : ⟪x, r i⟫ ≤ ‖x‖ :=
    (real_inner_le_norm x (r i)).trans (mul_le_of_le_one_right (norm_nonneg x) (hr i))
  have h1 : (∑ i ∈ J, ⟪coeff b (m i) M, r i⟫) ≤ ∑ i ∈ J, ‖coeff b (m i) M‖ :=
    sum_le_sum fun i _ => hbd _ i
  have h2 : (∑ i ∈ Jᶜ, ⟪(-b) • M, r i⟫) ≤ ∑ _i ∈ Jᶜ, ‖(-b) • M‖ :=
    sum_le_sum fun i _ => hbd _ i
  have h2rhs : (∑ _i ∈ Jᶜ, ‖(-b) • M‖) = (4 - J.card : ℝ) * b * ‖M‖ := by
    rw [sum_const, nsmul_eq_mul, card_compl, Nat.cast_sub (card_le_univ _), card_label,
      Nat.cast_ofNat, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hb.pos, ← mul_assoc]
  refine ⟨by linarith, fun hsat => ?_⟩
  have h1eq : (∑ i ∈ J, ⟪coeff b (m i) M, r i⟫) = ∑ i ∈ J, ‖coeff b (m i) M‖ := by linarith
  have h2eq : (∑ i ∈ Jᶜ, ⟪(-b) • M, r i⟫) = ∑ _i ∈ Jᶜ, ‖(-b) • M‖ := by linarith
  exact ⟨(sum_eq_sum_iff_of_le (fun i _ => hbd _ i)).mp h1eq,
         (sum_eq_sum_iff_of_le (fun i _ => hbd _ i)).mp h2eq⟩

private lemma length_bound_with_eq {d : ℕ} {b : ℝ} (hb : RootSpec b)
    (J : Finset Label) (m : Label → Space d) (hm : ∀ j ∈ J, ‖m j‖ = 1) :
    (∑ i ∈ J, ‖coeff b (m i) (∑ j ∈ J, m j)‖) ^ 2 ≤
      J.card * (J.card * (1 + b) ^ 2 -
        b * (2 - (J.card - 2 : ℝ) * b) * ‖∑ j ∈ J, m j‖ ^ 2) := by
  let M := ∑ j ∈ J, m j
  let f (i : Label) := ‖coeff b (m i) M‖
  have hs : (∑ i ∈ J, f i) ^ 2 ≤ J.card * ∑ i ∈ J, f i ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq J (fun _ => (1 : ℝ)) f
  refine hs.trans (le_of_eq (congrArg ((J.card : ℝ) * ·) ?_))
  have term (i) (hi : i ∈ J) : f i ^ 2 =
      (1 + b) ^ 2 - 2 * (1 + b) * b * ⟪m i, M⟫ + b ^ 2 * ‖M‖ ^ 2 := by
    unfold f coeff
    rw [norm_sub_sq_real, norm_smul, norm_smul, hm i hi,
      real_inner_smul_left, real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hb.pos, abs_of_pos (by linarith [hb.pos] : 0 < 1 + b)]
    ring
  rw [sum_congr rfl term, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_inner,
    show ⟪∑ i ∈ J, m i, M⟫ = ‖M‖ ^ 2 from real_inner_self_eq_norm_sq M]
  simp only [sum_const, nsmul_eq_mul, M]
  ring

private lemma scalar_cs_with_slack {b k D n x t : ℝ} (hb : 0 < b) (hk : 0 < k) (hD : 0 < D)
    (h : x ^ 2 ≤ k * (k * (1 + b) ^ 2 - b * D * t ^ 2)) :
    k * D * (x + n * b * t) ^ 2 + b * (n * x - k * D * t) ^ 2 ≤
      k * ((k * D + n ^ 2 * b) * k * (1 + b) ^ 2) := by
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ k * D + n ^ 2 * b by positivity)]

/-- Main single-seed supporting inequality AND exact classification of all saturating seeds. -/
theorem single_seed_bound_and_extremizers {d : ℕ} {b : ℝ} (hb : RootSpec b)
    (r : Label → Space d) (a : Label → ℝ) (v : Label → Space d)
    (hr : ∀ i, ‖r i‖ ≤ 1)
    (hv : ∀ j, ‖v j‖ ≤ a j ∧ ‖v j‖ ≤ 1 - a j) :
    trueScore (seedTable r a v) - b * falseScore (seedTable r a v) ≤ 4 * (1 - b) ∧
    (trueScore (seedTable r a v) - b * falseScore (seedTable r a v) = 4 * (1 - b) →
      IsTypeA r a v ∨ ∃ J : Finset Label, J.card = 2 ∧ IsTypeB b J r a v) := by
  have h72 := hb.gt_72
  have h73 := hb.lt_73
  let P := seedTable r a v
  let J := univ.filter (fun j => 0 < colScore b P j)
  have hP_bd (i j : Label) : 0 ≤ P i j ∧ P i j ≤ 1 :=
    (isEffect_iff_norm_le (a j) (v j)).mpr (hv j) (r i) (hr i)
  have hcol_nonpos (j : Label) (hj : j ∈ Jᶜ) : colScore b P j ≤ 0 :=
    le_of_not_gt fun hj' => mem_compl.mp hj (mem_filter.mpr ⟨mem_univ _, hj'⟩)
  have hdrop : trueScore P - b * falseScore P ≤ ∑ j ∈ J, colScore b P j := by
    rw [score_eq_sum_colScore, ← sum_add_sum_compl J]
    exact add_le_of_nonpos_right (sum_nonpos hcol_nonpos)
  -- Case 1: `J.card ≤ 1` (strictly below `4 * (1 - b)`)
  by_cases hk1 : J.card ≤ 1
  · have hone (j : Label) : colScore b P j ≤ 1 := by
      have hsum := single_le_sum (f := fun i => P i j) (fun i _ => (hP_bd i j).1) (mem_univ j)
      have hdiag := (hP_bd j j).2
      unfold colScore
      linarith [mul_le_mul_of_nonneg_left hsum hb.pos.le]
    have hlt : ∑ j ∈ J, colScore b P j < 4 * (1 - b) := by
      have hle : ∑ j ∈ J, colScore b P j ≤ (J.card : ℝ) := by
        simpa using sum_le_sum (s := J) (fun j _ => hone j)
      have hk' : (J.card : ℝ) ≤ 1 := by exact_mod_cast hk1
      linarith
    exact ⟨(hdrop.trans hlt.le), fun hsat => by linarith⟩
  -- Now `2 ≤ J.card ≤ 4`
  have hk2 : 2 ≤ J.card := by omega
  have hk4 : J.card ≤ 4 := (card_le_univ J).trans card_label.le
  have hact (j : Label) (hj : j ∈ J) := positive_column_bound hb r a v hv j (mem_filter.mp hj).2
  let H (j : Label) : Space d := coeff b (r j) (∑ i, r i)
  let m (j : Label) : Space d := ‖H j‖⁻¹ • H j
  have hm_unit (j : Label) (hj : j ∈ J) : ‖m j‖ = 1 :=
    norm_smul_inv_norm (𝕜 := ℝ) (hact j hj).1
  have hm_inner (j : Label) (hj : j ∈ J) : ⟪m j, H j⟫ = ‖H j‖ := by
    unfold m
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hne := norm_ne_zero_iff.mpr (hact j hj).1
    field_simp
  have hcol_le (j : Label) (hj : j ∈ J) : 2 * colScore b P j ≤ 1 - 3 * b + ⟪m j, H j⟫ := by
    rw [hm_inner j hj]
    exact (hact j hj).2.2.1
  have hsum_col : 2 * ∑ j ∈ J, colScore b P j ≤
      (J.card : ℝ) * (1 - 3 * b) + ∑ j ∈ J, ⟪m j, H j⟫ := by
    rw [mul_sum]
    calc
      ∑ j ∈ J, 2 * colScore b P j ≤ ∑ j ∈ J, (1 - 3 * b + ⟪m j, H j⟫) := sum_le_sum hcol_le
      _ = (J.card : ℝ) * (1 - 3 * b) + ∑ j ∈ J, ⟪m j, H j⟫ := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  have ⟨hrow_le, hrow_eq⟩ := row_bound_with_eq hb J r m hr
  let M : Space d := ∑ j ∈ J, m j
  let X : ℝ := ∑ i ∈ J, ‖coeff b (m i) M‖
  have hlen : X ^ 2 ≤ J.card * (J.card * (1 + b) ^ 2 -
      b * (2 - (J.card - 2 : ℝ) * b) * ‖M‖ ^ 2) :=
    length_bound_with_eq hb J m hm_unit
  have hDpos : 0 < 2 - (J.card - 2 : ℝ) * b := by
    have hk4' : (J.card : ℝ) ≤ 4 := by exact_mod_cast hk4
    nlinarith [hb.pos, h73]
  have hcs := scalar_cs_with_slack (k := (J.card : ℝ)) (D := 2 - (J.card - 2 : ℝ) * b)
    (n := (4 - J.card : ℝ)) (x := X) (t := ‖M‖) hb.pos (by positivity) hDpos hlen
  have hA_nonneg : 0 ≤ 2 * (4 * (1 - b)) - (J.card : ℝ) * (1 - 3 * b) := by
    have hk0 : (0 : ℝ) ≤ J.card := Nat.cast_nonneg _
    nlinarith
  have hX_nonneg : 0 ≤ X + (4 - J.card : ℝ) * b * ‖M‖ := by
    have hX0 : 0 ≤ X := sum_nonneg fun i _ => norm_nonneg _
    have h4k : (0 : ℝ) ≤ 4 - J.card := by
      have : (J.card : ℝ) ≤ 4 := by exact_mod_cast hk4
      linarith
    positivity
  -- Split into `J.card = 2`, `J.card = 3`, `J.card = 4`
  have hcases : J.card = 2 ∨ J.card = 3 ∨ J.card = 4 := by omega
  rcases hcases with hk_eq2 | hk_eq3 | hk_eq4
  · -- Case `J.card = 2` (Type B)
    have hcs2 : 4 * (X + 2 * b * ‖M‖) ^ 2 + b * (2 * X - 4 * ‖M‖) ^ 2 ≤
        16 * (1 + b) ^ 3 := by
      rw [hk_eq2] at hcs
      norm_num at hcs
      linarith only [hcs]
    have hpoly : 4 * (1 + b) ^ 3 = (2 * (4 * (1 - b)) - 2 * (1 - 3 * b)) ^ 2 := by
      linear_combination 4 * hb.poly
    have hbound2 : (X + 2 * b * ‖M‖) ^ 2 + (b / 4) * (2 * X - 4 * ‖M‖) ^ 2 ≤
        (2 * (4 * (1 - b)) - 2 * (1 - 3 * b)) ^ 2 := by
      linarith only [hcs2, hpoly]
    have hcap2 : (X + (4 - (J.card : ℝ)) * b * ‖M‖) ^ 2 ≤
        (2 * (4 * (1 - b)) - (J.card : ℝ) * (1 - 3 * b)) ^ 2 := by
      rw [hk_eq2]
      norm_num
      nlinarith only [hbound2, sq_nonneg (2 * X - 4 * ‖M‖), hb.pos]
    have hlin2 : X + (4 - (J.card : ℝ)) * b * ‖M‖ ≤
        2 * (4 * (1 - b)) - (J.card : ℝ) * (1 - 3 * b) := by
      linarith only [le_of_sq_le_sq hcap2 hA_nonneg]
    refine ⟨by linarith only [hdrop, hsum_col, hrow_le, hlin2], fun hsat => Or.inr ⟨J, hk_eq2, ?_⟩⟩
    -- All intermediate inequalities are equalities!
    have hdrop_eq : ∑ j ∈ J, colScore b P j = 4 * (1 - b) := by
      linarith only [hdrop, hsum_col, hrow_le, hlin2, hsat]
    have hcol_zero : ∀ c ∈ Jᶜ, colScore b P c = 0 := by
      have hsum_c : ∑ c ∈ Jᶜ, colScore b P c = 0 := by
        have htot := score_eq_sum_colScore b P
        rw [← sum_add_sum_compl J] at htot
        linarith only [htot, hsat, hdrop_eq]
      intro c hc
      exact (sum_eq_zero_iff_of_nonpos hcol_nonpos).mp hsum_c c hc
    have hcol_each : ∀ j ∈ J, 2 * colScore b P j = 1 - 3 * b + ⟪m j, H j⟫ := by
      have hsum_eq : 2 * ∑ j ∈ J, colScore b P j =
          (J.card : ℝ) * (1 - 3 * b) + ∑ j ∈ J, ⟪m j, H j⟫ := by
        linarith only [hdrop_eq, hsum_col, hrow_le, hlin2]
      rw [mul_sum] at hsum_eq
      have hsum_eq' : ∑ j ∈ J, 2 * colScore b P j = ∑ j ∈ J, (1 - 3 * b + ⟪m j, H j⟫) := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul]
        exact hsum_eq
      exact (sum_eq_sum_iff_of_le hcol_le).mp hsum_eq'
    have hrow_sat : ∑ j ∈ J, ⟪m j, H j⟫ = X + (4 - J.card : ℝ) * b * ‖M‖ := by
      linarith only [hdrop_eq, hsum_col, hrow_le, hlin2]
    have ⟨hrow_in, hrow_out⟩ := hrow_eq hrow_sat
    have hX_sat : X + 2 * b * ‖M‖ = 2 * (4 * (1 - b)) - 2 * (1 - 3 * b) := by
      have hlin2' : X + (4 - (J.card : ℝ)) * b * ‖M‖ =
          2 * (4 * (1 - b)) - (J.card : ℝ) * (1 - 3 * b) := by
        linarith only [hdrop_eq, hsum_col, hrow_sat, hlin2]
      rw [hk_eq2] at hlin2'
      norm_num at hlin2'
      exact hlin2'
    have hslack_zero : 2 * X - 4 * ‖M‖ = 0 := by
      have hsq0 : (2 * X - 4 * ‖M‖) ^ 2 ≤ 0 := by
        nlinarith only [hbound2, hX_sat, hb.pos]
      nlinarith only [hsq0, sq_nonneg (2 * X - 4 * ‖M‖)]
    have hX_eq_2M : X = 2 * ‖M‖ := by linarith only [hslack_zero]
    -- Compute `‖M‖ = s = √(1 + b)`
    have hM_sq : ‖M‖ ^ 2 = 1 + b := by
      have hlower : ‖M‖ * (1 + b) = 3 - b := by linarith only [hX_sat, hX_eq_2M]
      have hsq_eq : (‖M‖ * (1 + b)) ^ 2 = (3 - b) ^ 2 := by rw [hlower]
      have hsq_eq' : ‖M‖ ^ 2 * (1 + b) ^ 2 = (1 + b) * (1 + b) ^ 2 := by
        linear_combination hsq_eq - hb.poly
      have hpos1b : (0 : ℝ) < (1 + b) ^ 2 := by positivity
      nlinarith only [hsq_eq', hpos1b]
    have hM_eq_s : ‖M‖ = Real.sqrt (1 + b) := by
      have hs := hb.s_sq
      have hs0 := hb.s_pos
      have hM0 : 0 ≤ ‖M‖ := norm_nonneg M
      nlinarith only [hM_sq, hs, hs0, hM0]
    -- Extract the two distinct elements `a0, a1` of `J`
    obtain ⟨a0, a1, hne, hJeq⟩ := Finset.card_eq_two.mp hk_eq2
    have ha0 : a0 ∈ J := by rw [hJeq]; simp
    have ha1 : a1 ∈ J := by rw [hJeq]; simp
    have hM_def : M = m a0 + m a1 := by
      simp [M, hJeq, Finset.sum_pair hne]
    have hm0 : ‖m a0‖ = 1 := hm_unit a0 ha0
    have hm1 : ‖m a1‖ = 1 := hm_unit a1 ha1
    have hinner_m : ⟪m a0, m a1⟫ = (b - 1) / 2 := by
      have h := norm_add_sq_real (m a0) (m a1)
      rw [← hM_def, hM_sq, hm0, hm1] at h
      linarith
    have hdiff_sq : ‖m a0 - m a1‖ ^ 2 = 3 - b := by
      rw [norm_sub_sq_real, hm0, hm1, hinner_m]
      ring
    have hdiff_eq_t : ‖m a0 - m a1‖ = Real.sqrt (3 - b) := by
      have ht := hb.t_sq
      have ht0 := hb.t_pos
      have hd0 : 0 ≤ ‖m a0 - m a1‖ := norm_nonneg _
      nlinarith only [hdiff_sq, ht, ht0, hd0]
    let s := Real.sqrt (1 + b)
    let t := Real.sqrt (3 - b)
    have hs_pos : 0 < s := hb.s_pos
    have ht_pos : 0 < t := hb.t_pos
    obtain ⟨e0, he0_def⟩ : ∃ e0 : Space d, e0 = s⁻¹ • (m a0 + m a1) := ⟨_, rfl⟩
    obtain ⟨e1, he1_def⟩ : ∃ e1 : Space d, e1 = t⁻¹ • (m a0 - m a1) := ⟨_, rfl⟩
    have he0_norm : ‖e0‖ = 1 := by
      rw [he0_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs_pos), ← hM_def, hM_eq_s]
      exact inv_mul_cancel₀ hs_pos.ne'
    have he1_norm : ‖e1‖ = 1 := by
      rw [he1_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos), hdiff_eq_t]
      exact inv_mul_cancel₀ ht_pos.ne'
    have he01 : ⟪e0, e1⟫ = 0 := by
      rw [he0_def, he1_def]
      simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left,
        inner_sub_right, real_inner_self_eq_norm_sq, hm0, hm1, real_inner_comm (m a1) (m a0)]
      ring
    have hm_a0 : m a0 = (s / 2) • e0 + (t / 2) • e1 := by
      rw [he0_def, he1_def, smul_smul, smul_smul]
      have hs1 : s / 2 * s⁻¹ = 1 / 2 := by field_simp [hs_pos.ne']
      have ht1 : t / 2 * t⁻¹ = 1 / 2 := by field_simp [ht_pos.ne']
      rw [hs1, ht1]
      module
    have hm_a1 : m a1 = (s / 2) • e0 - (t / 2) • e1 := by
      rw [he0_def, he1_def, smul_smul, smul_smul]
      have hs1 : s / 2 * s⁻¹ = 1 / 2 := by field_simp [hs_pos.ne']
      have ht1 : t / 2 * t⁻¹ = 1 / 2 := by field_simp [ht_pos.ne']
      rw [hs1, ht1]
      module
    have hM_e0 : M = s • e0 := by
      rw [hM_def, he0_def, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
    -- Determine `r c = -e0` for `c ∉ J`
    have hr_out (c : Label) (hc : c ∉ J) : r c = -e0 := by
      have hc' : c ∈ Jᶜ := mem_compl.mpr hc
      have heq := hrow_out c hc'
      have hne_bM : (-b) • M ≠ 0 := by
        intro hz
        have h0 : ‖(-b) • M‖ = 0 := by rw [hz, norm_zero]
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hb.pos, hM_eq_s] at h0
        nlinarith [hb.pos, hs_pos]
      have hr_c := eq_unit_of_inner_eq_norm hne_bM (hr c) heq
      rw [hr_c, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hb.pos, hM_eq_s, hM_e0,
        smul_smul, smul_smul]
      have hsc : (b * Real.sqrt (1 + b))⁻¹ * -b * s = -1 := by
        change (b * s)⁻¹ * -b * s = -1
        field_simp [hb.pos.ne', hs_pos.ne']
      rw [hsc, neg_one_smul]
    -- Determine `r a0` and `r a1`
    have hc_a0 : coeff b (m a0) M = (((1 - b) / 2) * s) • e0 + (((1 + b) / 2) * t) • e1 := by
      unfold coeff
      rw [hm_a0, hM_e0]
      module
    have hc_a1 : coeff b (m a1) M = (((1 - b) / 2) * s) • e0 - (((1 + b) / 2) * t) • e1 := by
      unfold coeff
      rw [hm_a1, hM_e0]
      module
    have hnorm_ca0 : ‖coeff b (m a0) M‖ = s := by
      have hsq : ‖coeff b (m a0) M‖ ^ 2 = s ^ 2 := by
        rw [hc_a0, norm_add_sq_real, norm_smul, norm_smul, he0_norm, he1_norm,
          real_inner_smul_left, real_inner_smul_right, he01, mul_zero, mul_zero, mul_zero,
          add_zero, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
        have hs2 : s ^ 2 = 1 + b := hb.s_sq
        have ht2 : t ^ 2 = 3 - b := hb.t_sq
        linear_combination ((1 - b) ^ 2 / 4 - 1) * hs2 + ((1 + b) ^ 2 / 4) * ht2
      have h0 : 0 ≤ ‖coeff b (m a0) M‖ := norm_nonneg _
      nlinarith only [hsq, hs_pos, h0]
    have hnorm_ca1 : ‖coeff b (m a1) M‖ = s := by
      have hsq : ‖coeff b (m a1) M‖ ^ 2 = s ^ 2 := by
        rw [hc_a1, norm_sub_sq_real, norm_smul, norm_smul, he0_norm, he1_norm,
          real_inner_smul_left, real_inner_smul_right, he01, mul_zero, mul_zero, mul_zero,
          sub_zero, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
        have hs2 : s ^ 2 = 1 + b := hb.s_sq
        have ht2 : t ^ 2 = 3 - b := hb.t_sq
        linear_combination ((1 - b) ^ 2 / 4 - 1) * hs2 + ((1 + b) ^ 2 / 4) * ht2
      have h0 : 0 ≤ ‖coeff b (m a1) M‖ := norm_nonneg _
      nlinarith only [hsq, hs_pos, h0]
    have hs_inv1 : s⁻¹ * ((1 - b) / 2 * s) = (1 - b) / 2 := by
      field_simp [hs_pos.ne']
    have hs_inv2 : s⁻¹ * ((1 + b) / 2 * t) = s * t / 2 := by
      have hs2 : s ^ 2 = 1 + b := hb.s_sq
      field_simp [hs_pos.ne']
      nlinarith only [hs2]
    have hr_a0 : r a0 = ((1 - b) / 2) • e0 + (s * t / 2) • e1 := by
      have hne0 : coeff b (m a0) M ≠ 0 := by
        intro hz; rw [hz, norm_zero] at hnorm_ca0; linarith only [hnorm_ca0, hs_pos]
      have hr0 := eq_unit_of_inner_eq_norm hne0 (hr a0) (hrow_in a0 ha0)
      rw [hr0, hnorm_ca0, hc_a0, smul_add, smul_smul, smul_smul, hs_inv1, hs_inv2]
    have hr_a1 : r a1 = ((1 - b) / 2) • e0 - (s * t / 2) • e1 := by
      have hne1 : coeff b (m a1) M ≠ 0 := by
        intro hz; rw [hz, norm_zero] at hnorm_ca1; linarith only [hnorm_ca1, hs_pos]
      have hr1 := eq_unit_of_inner_eq_norm hne1 (hr a1) (hrow_in a1 ha1)
      rw [hr1, hnorm_ca1, hc_a1, smul_sub, smul_smul, smul_smul, hs_inv1, hs_inv2]
    -- Determine active effects `a a0, v a0, a a1, v a1`
    have ha0_eff : a a0 = 1 / 2 ∧ v a0 = (s / 4) • e0 + (t / 4) • e1 := by
      have hsat0 : 2 * colScore b P a0 = 1 - 3 * b + ‖H a0‖ := by
        rw [← hm_inner a0 ha0]
        exact hcol_each a0 ha0
      obtain ⟨ha0eq, hv0eq⟩ := (hact a0 ha0).2.2.2 hsat0
      refine ⟨ha0eq, ?_⟩
      change v a0 = (1 / 2 : ℝ) • m a0 at hv0eq
      rw [hv0eq, hm_a0]
      module
    have ha1_eff : a a1 = 1 / 2 ∧ v a1 = (s / 4) • e0 - (t / 4) • e1 := by
      have hsat1 : 2 * colScore b P a1 = 1 - 3 * b + ‖H a1‖ := by
        rw [← hm_inner a1 ha1]
        exact hcol_each a1 ha1
      obtain ⟨ha1eq, hv1eq⟩ := (hact a1 ha1).2.2.2 hsat1
      refine ⟨ha1eq, ?_⟩
      change v a1 = (1 / 2 : ℝ) • m a1 at hv1eq
      rw [hv1eq, hm_a1]
      module
    -- Determine inactive effects `a c = 0, v c = 0` for `c ∉ J`
    have hsum_r : ∑ i : Label, r i = (-(1 + b)) • e0 := by
      rw [← sum_add_sum_compl J]
      have hsumJ : ∑ i ∈ J, r i = (1 - b) • e0 := by
        rw [hJeq, Finset.sum_pair hne, hr_a0, hr_a1]
        module
      have hcardJc : Jᶜ.card = 2 := by
        rw [card_compl, card_label, hk_eq2]
      have hsumJc : ∑ i ∈ Jᶜ, r i = (-2 : ℝ) • e0 := by
        calc
          ∑ i ∈ Jᶜ, r i = ∑ _i ∈ Jᶜ, (-e0) :=
            sum_congr rfl fun c hc => hr_out c (mem_compl.mp hc)
          _ = Jᶜ.card • (-e0) := sum_const _
          _ = (-2 : ℝ) • e0 := by rw [hcardJc]; module
      rw [hsumJ, hsumJc]
      module
    have heff_out (c : Label) (hc : c ∉ J) : a c = 0 ∧ v c = 0 := by
      have hc' : c ∈ Jᶜ := mem_compl.mpr hc
      have hcz := hcol_zero c hc'
      rw [colScore_formula] at hcz
      have hHc : coeff b (r c) (∑ i, r i) = (-(1 - b ^ 2)) • e0 := by
        unfold coeff
        rw [hr_out c hc, hsum_r]
        module
      have hnorm_Hc : ‖coeff b (r c) (∑ i, r i)‖ = 1 - b ^ 2 := by
        rw [hHc, norm_smul, he0_norm, mul_one, Real.norm_eq_abs, abs_neg,
          abs_of_pos (by nlinarith only [hb.pos, hb.lt_one])]
      have hle : 0 ≤ ‖v c‖ * (2 - 3 * b - b ^ 2) := by
        have h1 : (1 - 3 * b) * a c ≤ (1 - 3 * b) * ‖v c‖ :=
          mul_le_mul_of_nonpos_left (hv c).1 (by linarith only [h72])
        have h2 : ⟪v c, coeff b (r c) (∑ i, r i)⟫ ≤ ‖v c‖ * (1 - b ^ 2) := by
          rw [← hnorm_Hc]
          exact real_inner_le_norm _ _
        linarith only [hcz, h1, h2]
      have hneg : 2 - 3 * b - b ^ 2 < 0 := by nlinarith only [h72]
      have hvn0 : ‖v c‖ = 0 := by nlinarith only [hle, hneg, norm_nonneg (v c)]
      have hv0 : v c = 0 := norm_eq_zero.mp hvn0
      rw [hv0, inner_zero_left, add_zero] at hcz
      have ha0' : a c = 0 := by nlinarith only [hcz, h72]
      exact ⟨ha0', hv0⟩
    exact ⟨a0, a1, e0, e1, hne, hJeq, he0_norm, he1_norm, he01, hr_a0, hr_a1, hr_out,
      ha0_eff.1, ha0_eff.2, ha1_eff.1, ha1_eff.2, heff_out⟩
  · -- Case `J.card = 3` (strictly below `4 * (1 - b)`)
    have hstrict : (X + (4 - (J.card : ℝ)) * b * ‖M‖) ^ 2 <
        (2 * (4 * (1 - b)) - (J.card : ℝ) * (1 - 3 * b)) ^ 2 := by
      rw [hk_eq3] at hcs hDpos ⊢
      norm_num at hcs hDpos ⊢
      have hsq : b ^ 2 ≤ (73 / 100 : ℝ) ^ 2 := (sq_le_sq₀ hb.pos.le (by norm_num)).mpr h73.le
      have hcb : (72 / 100 : ℝ) ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ (by norm_num) h72.le 3
      have hgap : (3 * (2 - b) + b) * 3 * (1 + b) ^ 2 <
          (2 - b) * (2 * (4 * (1 - b)) - 3 * (1 - 3 * b)) ^ 2 := by
        nlinarith only [hsq, hcb, h72, h73]
      nlinarith only [hcs, hgap, hDpos, sq_nonneg ((1 : ℝ) * X - 3 * (2 - b) * ‖M‖), hb.pos]
    have hlt3 : X + (4 - (J.card : ℝ)) * b * ‖M‖ <
        2 * (4 * (1 - b)) - (J.card : ℝ) * (1 - 3 * b) := by
      nlinarith only [hstrict, hX_nonneg, hA_nonneg]
    exact ⟨by linarith only [hdrop, hsum_col, hrow_le, hlt3],
           fun hsat => by linarith only [hdrop, hsum_col, hrow_le, hlt3, hsat]⟩
  · -- Case `J.card = 4` (Type A)
    have hJ_univ : J = univ := eq_univ_of_card J (by rw [hk_eq4, card_label])
    have hX_sq : X ^ 2 ≤ 16 * (1 + b) ^ 2 - 8 * b * (1 - b) * ‖M‖ ^ 2 := by
      rw [hk_eq4] at hlen
      norm_num at hlen
      linarith only [hlen]
    have hX_le : X ≤ 4 * (1 + b) := by
      have hterm : 0 ≤ 8 * b * (1 - b) * ‖M‖ ^ 2 :=
        mul_nonneg (by nlinarith only [hb.pos, hb.lt_one]) (sq_nonneg ‖M‖)
      have hsq : X ^ 2 ≤ (4 * (1 + b)) ^ 2 := by linarith only [hX_sq, hterm]
      nlinarith only [hsq, hb.pos]
    have hle4 : trueScore P - b * falseScore P ≤ 4 * (1 - b) := by
      rw [hk_eq4] at hsum_col hrow_le
      norm_num at hsum_col hrow_le
      linarith only [hdrop, hsum_col, hrow_le, hX_le]
    refine ⟨hle4, fun hsat => Or.inl ?_⟩
    -- At equality: `X = 4 * (1 + b)`, forcing `‖M‖ = 0`, `M = 0`, `r i = m i`, `a j = 1/2`, `v j = (1/2) r j`!
    rw [hk_eq4] at hsum_col hrow_le
    norm_num at hsum_col hrow_le
    have hX_eq : X = 4 * (1 + b) := by linarith only [hdrop, hsum_col, hrow_le, hX_le, hsat]
    have hM_zero : M = 0 := by
      have hMsq : ‖M‖ ^ 2 ≤ 0 := by
        have hpos : 0 < 8 * b * (1 - b) := by nlinarith only [hb.pos, hb.lt_one]
        nlinarith only [hX_sq, hX_eq, hpos]
      exact norm_eq_zero.mp (by nlinarith only [hMsq, norm_nonneg M])
    have hrow_sat : ∑ j ∈ J, ⟪m j, H j⟫ = X + (4 - J.card : ℝ) * b * ‖M‖ := by
      rw [hk_eq4]
      norm_num
      linarith only [hdrop, hsum_col, hrow_le, hX_eq, hsat]
    have hrow_in := (hrow_eq hrow_sat).1
    have hrm (i : Label) : r i = m i := by
      have hi : i ∈ J := by rw [hJ_univ]; exact mem_univ i
      have heq := hrow_in i hi
      change ⟪coeff b (m i) M, r i⟫ = ‖coeff b (m i) M‖ at heq
      rw [hM_zero] at heq
      have hci : coeff b (m i) 0 = (1 + b) • m i := by simp [coeff]
      rw [hci] at heq
      have hne : (1 + b) • m i ≠ 0 := by
        intro hz
        have h0 : ‖(1 + b) • m i‖ = 0 := by rw [hz, norm_zero]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hb.pos]), hm_unit i hi,
          mul_one] at h0
        linarith only [h0, hb.pos]
      have hreq := eq_unit_of_inner_eq_norm hne (hr i) heq
      rw [hreq, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hb.pos]), hm_unit i hi,
        mul_one, smul_smul, inv_mul_cancel₀ (by linarith [hb.pos]), one_smul]
    have hr_norm (i : Label) : ‖r i‖ = 1 := by
      rw [hrm i]
      exact hm_unit i (by rw [hJ_univ]; exact mem_univ i)
    have hr_sum : ∑ i : Label, r i = 0 := by
      calc
        ∑ i : Label, r i = ∑ i ∈ J, m i := by
          rw [hJ_univ]
          exact sum_congr rfl fun i _ => hrm i
        _ = M := rfl
        _ = 0 := hM_zero
    have hcol_each : ∀ j ∈ J, 2 * colScore b P j = 1 - 3 * b + ⟪m j, H j⟫ := by
      have hsum_eq : ∑ j ∈ J, 2 * colScore b P j = ∑ j ∈ J, (1 - 3 * b + ⟪m j, H j⟫) := by
        rw [← mul_sum, sum_add_distrib, sum_const, hk_eq4, nsmul_eq_mul]
        norm_num
        linarith only [hdrop, hsum_col, hrow_le, hX_eq, hsat]
      exact (sum_eq_sum_iff_of_le hcol_le).mp hsum_eq
    have heff_all (j : Label) : a j = 1 / 2 ∧ v j = (1 / 2 : ℝ) • r j := by
      have hj : j ∈ J := by rw [hJ_univ]; exact mem_univ j
      have hsatj : 2 * colScore b P j = 1 - 3 * b + ‖H j‖ := by
        rw [← hm_inner j hj]
        exact hcol_each j hj
      obtain ⟨haj, hvj⟩ := (hact j hj).2.2.2 hsatj
      refine ⟨haj, ?_⟩
      rw [hrm j]
      exact hvj
    exact ⟨hr_norm, hr_sum, heff_all⟩

end
end JointEqualityXor.Internal
