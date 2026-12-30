module

/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache License, Version 2.0, as described in the file LICENSE.
Authors: Bryan Ehrlich
-/

public import JointEqualityXor.Core
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Walsh-Hadamard geometry of Type A and Type B extremizers

Develops the Walsh character expansion on `Label = Bool × Bool` for both extremizer families:
- Single-seed uniform XOR decoding bound `(1 + ‖walshVec r q‖) / 2`.
- Type A (`‖r i‖ = 1`, `∑ r i = 0`): pairwise orthogonal Walsh vectors with `∑ ‖v_q‖² = 1`,
  exact off-diagonal Gram-matrix formulas `⟪r i, r j⟫ = 2 ‖v_q‖² - 1`, zero-slot forcing
  in `d = 2`, and sharp Cauchy-Schwarz bounds `∑ ‖v_q‖ ≤ √(min d 3)` with equality cases.
- Type B (`J = {a₀, a₁}`): exact Walsh norms `(3 - b)/4` on the unique distinguished function
  `pairFunc a₀ a₁` and `s * t / 4` on the other two, plus exact table entries `T_B / 2`, `c_B`, `0`.
-/

@[expose] public section

namespace JointEqualityXor.Internal

open Finset
open scoped BigOperators RealInnerProductSpace

noncomputable section

/-- The three balanced XOR-triad target functions on `Label = Bool × Bool`. -/
def xorTarget (q : Fin 3) (i : Label) : Bool :=
  if q = 0 then i.1 else if q = 1 then i.2 else xor i.1 i.2

/-- Signed Walsh character `±1` for `xorTarget q`. -/
def walshSign (q : Fin 3) (i : Label) : ℝ :=
  if xorTarget q i then 1 else -1

lemma walshSign_sum_zero (q : Fin 3) : ∑ i : Label, walshSign q i = 0 := by
  fin_cases q <;>
    simp [Fintype.sum_prod_type, walshSign, xorTarget]

/-- Walsh vector `v_q = (1/4) ∑_i χ_q(i) r_i`. -/
def walshVec {d : ℕ} (r : Label → Space d) (q : Fin 3) : Space d :=
  (1 / 4 : ℝ) • ∑ i : Label, walshSign q i • r i

/-- Single-seed XOR correctness for decoding `xorTarget q i` via effect `(a, w)`. -/
def singleXorCorrect {d : ℕ} (r : Label → Space d) (a : ℝ) (w : Space d)
    (q : Fin 3) (i : Label) : ℝ :=
  if xorTarget q i then a + ⟪w, r i⟫ else 1 - (a + ⟪w, r i⟫)

/-- **Single-seed XOR decoding average bound:**
The average over all 4 inputs `i` of `singleXorCorrect r a w q i` is at most
`(1 + ‖walshVec r q‖) / 2`. -/
lemma single_seed_xor_avg_le {d : ℕ} (r : Label → Space d) (a : ℝ) (w : Space d)
    (hw : ‖w‖ ≤ a ∧ ‖w‖ ≤ 1 - a) (q : Fin 3) :
    (1 / 4 : ℝ) * ∑ i : Label, singleXorCorrect r a w q i ≤ (1 + ‖walshVec r q‖) / 2 := by
  have hterm (i : Label) :
      singleXorCorrect r a w q i = 1 / 2 + walshSign q i * (a - 1 / 2 + ⟪w, r i⟫) := by
    unfold singleXorCorrect walshSign
    cases xorTarget q i <;> simp <;> ring
  have hsum : ∑ i : Label, singleXorCorrect r a w q i = 2 + 4 * ⟪w, walshVec r q⟫ := by
    simp_rw [hterm, sum_add_distrib, mul_add, sum_add_distrib, ← sum_mul, walshSign_sum_zero,
      zero_mul, zero_add]
    have hconst : ∑ _i : Label, (1 / 2 : ℝ) = 2 := by
      rw [sum_const, card_univ, card_label, nsmul_eq_mul]
      norm_num
    have hinner : ∑ i : Label, walshSign q i * ⟪w, r i⟫ = 4 * ⟪w, walshVec r q⟫ := by
      unfold walshVec
      rw [real_inner_smul_right, inner_sum]
      simp_rw [real_inner_smul_right]
      ring
    rw [hconst, hinner]
  rw [hsum]
  have hw_half : ‖w‖ ≤ 1 / 2 := by linarith [hw.1, hw.2]
  have hcs : ⟪w, walshVec r q⟫ ≤ ‖w‖ * ‖walshVec r q‖ := real_inner_le_norm w (walshVec r q)
  have hmul : ‖w‖ * ‖walshVec r q‖ ≤ (1 / 2 : ℝ) * ‖walshVec r q‖ :=
    mul_le_mul_of_nonneg_right hw_half (norm_nonneg _)
  linarith

/-! ## 1. Type A Walsh expansion, orthogonality, Gram matrix, and dimension-2 zero slot -/

lemma typeA_walsh_inversion {d : ℕ} {r : Label → Space d} (hsum : ∑ i : Label, r i = 0)
    (i : Label) :
    r i = ∑ q : Fin 3, walshSign q i • walshVec r q := by
  have hsum' : r (false, false) + r (false, true) + r (true, false) + r (true, true) = 0 := by
    simp [Fintype.sum_prod_type] at hsum
    rw [← hsum]; abel
  have hv0 : walshVec r 0 =
      (1 / 4 : ℝ) • (-r (false, false) - r (false, true) + r (true, false) + r (true, true)) := by
    unfold walshVec
    simp [Fintype.sum_prod_type, walshSign, xorTarget]
    module
  have hv1 : walshVec r 1 =
      (1 / 4 : ℝ) • (-r (false, false) + r (false, true) - r (true, false) + r (true, true)) := by
    unfold walshVec
    simp [Fintype.sum_prod_type, walshSign, xorTarget]
    module
  have hv2 : walshVec r 2 =
      (1 / 4 : ℝ) • (-r (false, false) + r (false, true) + r (true, false) - r (true, true)) := by
    unfold walshVec
    simp [Fintype.sum_prod_type, walshSign, xorTarget]
    module
  rw [Fin.sum_univ_three, hv0, hv1, hv2]
  rcases i with ⟨a, b⟩
  cases a <;> cases b <;>
    simp [walshSign, xorTarget]
  · calc
      r (false, false)
          = r (false, false) - (1 / 4 : ℝ) •
              (r (false, false) + r (false, true) + r (true, false) + r (true, true)) := by
            rw [hsum', smul_zero, sub_zero]
      _ = _ := by module
  · calc
      r (false, true)
          = r (false, true) - (1 / 4 : ℝ) •
              (r (false, false) + r (false, true) + r (true, false) + r (true, true)) := by
            rw [hsum', smul_zero, sub_zero]
      _ = _ := by module
  · calc
      r (true, false)
          = r (true, false) - (1 / 4 : ℝ) •
              (r (false, false) + r (false, true) + r (true, false) + r (true, true)) := by
            rw [hsum', smul_zero, sub_zero]
      _ = _ := by module
  · calc
      r (true, true)
          = r (true, true) - (1 / 4 : ℝ) •
              (r (false, false) + r (false, true) + r (true, false) + r (true, true)) := by
            rw [hsum', smul_zero, sub_zero]
      _ = _ := by module

lemma typeA_walsh_orth_and_parseval {d : ℕ} {r : Label → Space d}
    (hnorm : ∀ i, ‖r i‖ = 1) (hsum : ∑ i : Label, r i = 0) :
    (∀ q1 q2 : Fin 3, q1 ≠ q2 → ⟪walshVec r q1, walshVec r q2⟫ = 0) ∧
    (∑ q : Fin 3, ‖walshVec r q‖ ^ 2 = 1) := by
  let v0 := walshVec r 0
  let v1 := walshVec r 1
  let v2 := walshVec r 2
  have hexp (i : Label) :
      ‖r i‖ ^ 2 =
        ‖v0‖ ^ 2 + ‖v1‖ ^ 2 + ‖v2‖ ^ 2 +
        2 * (walshSign 0 i * walshSign 1 i) * ⟪v0, v1⟫ +
        2 * (walshSign 0 i * walshSign 2 i) * ⟪v0, v2⟫ +
        2 * (walshSign 1 i * walshSign 2 i) * ⟪v1, v2⟫ := by
    rw [typeA_walsh_inversion hsum i, Fin.sum_univ_three]
    change ‖walshSign 0 i • v0 + walshSign 1 i • v1 + walshSign 2 i • v2‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    simp only [real_inner_self_eq_norm_sq, real_inner_comm v1 v0, real_inner_comm v2 v0,
      real_inner_comm v2 v1]
    have hsq0 : walshSign 0 i * walshSign 0 i = 1 := by
      unfold walshSign; cases xorTarget 0 i <;> norm_num
    have hsq1 : walshSign 1 i * walshSign 1 i = 1 := by
      unfold walshSign; cases xorTarget 1 i <;> norm_num
    have hsq2 : walshSign 2 i * walshSign 2 i = 1 := by
      unfold walshSign; cases xorTarget 2 i <;> norm_num
    linear_combination ‖v0‖ ^ 2 * hsq0 + ‖v1‖ ^ 2 * hsq1 + ‖v2‖ ^ 2 * hsq2
  have e00 := hexp (false, false)
  have e01 := hexp (false, true)
  have e10 := hexp (true, false)
  have e11 := hexp (true, true)
  rw [hnorm (false, false)] at e00
  rw [hnorm (false, true)] at e01
  rw [hnorm (true, false)] at e10
  rw [hnorm (true, true)] at e11
  simp [walshSign, xorTarget] at e00 e01 e10 e11
  have hS : ‖v0‖ ^ 2 + ‖v1‖ ^ 2 + ‖v2‖ ^ 2 = 1 := by linarith
  have h01 : ⟪v0, v1⟫ = 0 := by linarith
  have h02 : ⟪v0, v2⟫ = 0 := by linarith
  have h12 : ⟪v1, v2⟫ = 0 := by linarith
  refine ⟨?_, ?_⟩
  · intro q1 q2 hne
    fin_cases q1 <;> fin_cases q2
    · exact absurd rfl hne
    · exact h01
    · exact h02
    · rw [real_inner_comm]; exact h01
    · exact absurd rfl hne
    · exact h12
    · rw [real_inner_comm]; exact h02
    · rw [real_inner_comm]; exact h12
    · exact absurd rfl hne
  · rw [Fin.sum_univ_three]
    exact hS

/-- Exact off-diagonal inner products of a Type A encoding in terms of `‖walshVec r q‖²`. -/
lemma typeA_off_diag_inner {d : ℕ} {r : Label → Space d}
    (hnorm : ∀ i, ‖r i‖ = 1) (hsum : ∑ i : Label, r i = 0) :
    ⟪r (false, false), r (false, true)⟫ = 2 * ‖walshVec r 0‖ ^ 2 - 1 ∧
    ⟪r (false, false), r (true, false)⟫ = 2 * ‖walshVec r 1‖ ^ 2 - 1 ∧
    ⟪r (false, false), r (true, true)⟫ = 2 * ‖walshVec r 2‖ ^ 2 - 1 := by
  obtain ⟨horth, hparseval⟩ := typeA_walsh_orth_and_parseval hnorm hsum
  rw [Fin.sum_univ_three] at hparseval
  have h01 : ⟪walshVec r 0, walshVec r 1⟫ = 0 := horth 0 1 (by decide)
  have h02 : ⟪walshVec r 0, walshVec r 2⟫ = 0 := horth 0 2 (by decide)
  have h12 : ⟪walshVec r 1, walshVec r 2⟫ = 0 := horth 1 2 (by decide)
  have h10 : ⟪walshVec r 1, walshVec r 0⟫ = 0 := by rw [real_inner_comm, h01]
  have h20 : ⟪walshVec r 2, walshVec r 0⟫ = 0 := by rw [real_inner_comm, h02]
  have h21 : ⟪walshVec r 2, walshVec r 1⟫ = 0 := by rw [real_inner_comm, h12]
  have hgen (i j : Label) :
      ⟪r i, r j⟫ =
        walshSign 0 i * walshSign 0 j * ‖walshVec r 0‖ ^ 2 +
        walshSign 1 i * walshSign 1 j * ‖walshVec r 1‖ ^ 2 +
        walshSign 2 i * walshSign 2 j * ‖walshVec r 2‖ ^ 2 := by
    rw [typeA_walsh_inversion hsum i, typeA_walsh_inversion hsum j, Fin.sum_univ_three,
      Fin.sum_univ_three]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    simp only [real_inner_self_eq_norm_sq, h01, h02, h12, h10, h20, h21, mul_zero, add_zero, zero_add]
    ring
  refine ⟨?_, ?_, ?_⟩
  · have h := hgen (false, false) (false, true)
    simp [walshSign, xorTarget] at h
    linarith
  · have h := hgen (false, false) (true, false)
    simp [walshSign, xorTarget] at h
    linarith
  · have h := hgen (false, false) (true, true)
    simp [walshSign, xorTarget] at h
    linarith

/-- In dimension `d = 2`, at least one of the three orthogonal Type A Walsh vectors vanishes. -/
lemma typeA_dim2_exists_zero {r : Label → Space 2}
    (hnorm : ∀ i, ‖r i‖ = 1) (hsum : ∑ i : Label, r i = 0) :
    ∃ q0 : Fin 3, walshVec r q0 = 0 := by
  by_contra! hne
  obtain ⟨horth, _⟩ := typeA_walsh_orth_and_parseval hnorm hsum
  have hli : LinearIndependent ℝ (walshVec r) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc q
    have h0 := congrArg (fun x => ⟪walshVec r q, x⟫) hc
    rw [inner_zero_right, inner_sum, Finset.sum_eq_single q] at h0
    · rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at h0
      have hnq : ‖walshVec r q‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hne q))
      exact (mul_eq_zero.mp h0).resolve_right hnq
    · intro q' _ hq'
      rw [real_inner_smul_right, horth q q' hq'.symm, mul_zero]
    · intro hmem; exact absurd (mem_univ q) hmem
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_euclideanSpace_fin] at hcard
  omega

/-- Sharp Walsh norm sum bound for Type A in any dimension `d ≥ 2`, plus `d = 2` equality form. -/
lemma typeA_walsh_sum_bound {d : ℕ} (hd : 2 ≤ d) {r : Label → Space d}
    (hnorm : ∀ i, ‖r i‖ = 1) (hsum : ∑ i : Label, r i = 0) :
    (∑ q : Fin 3, ‖walshVec r q‖ ≤ Real.sqrt (min d 3 : ℕ)) ∧
    (d = 2 → ∑ q : Fin 3, ‖walshVec r q‖ = Real.sqrt 2 →
      ∃ q0 : Fin 3, ‖walshVec r q0‖ = 0 ∧ ∀ q : Fin 3, q ≠ q0 → ‖walshVec r q‖ ^ 2 = 1 / 2) := by
  obtain ⟨_, hparseval⟩ := typeA_walsh_orth_and_parseval hnorm hsum
  rw [Fin.sum_univ_three] at hparseval
  have hle3 : ∑ q : Fin 3, ‖walshVec r q‖ ≤ Real.sqrt 3 := by
    rw [Fin.sum_univ_three]
    have hsq : (‖walshVec r 0‖ + ‖walshVec r 1‖ + ‖walshVec r 2‖) ^ 2 ≤ 3 := by
      nlinarith [sq_nonneg (‖walshVec r 0‖ - ‖walshVec r 1‖),
        sq_nonneg (‖walshVec r 0‖ - ‖walshVec r 2‖),
        sq_nonneg (‖walshVec r 1‖ - ‖walshVec r 2‖), hparseval]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  by_cases hd2 : d = 2
  · subst hd2
    obtain ⟨q0, hq0⟩ := typeA_dim2_exists_zero hnorm hsum
    have hq0n : ‖walshVec r q0‖ = 0 := by rw [hq0, norm_zero]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hq0_cases : q0 = 0 ∨ q0 = 1 ∨ q0 = 2 := by
      have := q0.isLt; rcases q0 with ⟨v, hv⟩; interval_cases v <;> simp
    have hsq2 : (∑ q : Fin 3, ‖walshVec r q‖) ^ 2 ≤ 2 := by
      rw [Fin.sum_univ_three]
      rcases hq0_cases with rfl | rfl | rfl <;>
        (rw [hq0n] at hparseval ⊢; nlinarith [sq_nonneg (‖walshVec r 0‖ - ‖walshVec r 1‖),
          sq_nonneg (‖walshVec r 0‖ - ‖walshVec r 2‖), sq_nonneg (‖walshVec r 1‖ - ‖walshVec r 2‖)])
    have hle2 : ∑ q : Fin 3, ‖walshVec r q‖ ≤ Real.sqrt 2 := by
      nlinarith [Real.sqrt_nonneg 2]
    refine ⟨by simpa using hle2, fun _ hsat => ⟨q0, hq0n, ?_⟩⟩
    rw [Fin.sum_univ_three] at hsat
    intro q hq
    have hq_cases : q = 0 ∨ q = 1 ∨ q = 2 := by
      have := q.isLt; rcases q with ⟨v, hv⟩; interval_cases v <;> simp
    have hpair_half {x y : ℝ} (hs : x + y = Real.sqrt 2) (hp : x ^ 2 + y ^ 2 = 1) :
        x ^ 2 = 1 / 2 ∧ y ^ 2 = 1 / 2 := by
      have hsq : (x + y) ^ 2 = 2 := by rw [hs, h2]
      have hxy : x = y := by
        have h0 : (x - y) ^ 2 = 0 := by linarith
        nlinarith [sq_nonneg (x - y)]
      subst hxy
      exact ⟨by linarith, by linarith⟩
    rcases hq0_cases with rfl | rfl | rfl
    · rw [hq0n] at hparseval hsat
      have ⟨h1, h2'⟩ := hpair_half (by linarith : ‖walshVec r 1‖ + ‖walshVec r 2‖ = Real.sqrt 2)
        (by linarith : ‖walshVec r 1‖ ^ 2 + ‖walshVec r 2‖ ^ 2 = 1)
      rcases hq_cases with rfl | rfl | rfl
      · exact absurd rfl hq
      · exact h1
      · exact h2'
    · rw [hq0n] at hparseval hsat
      have ⟨h0, h2'⟩ := hpair_half (by linarith : ‖walshVec r 0‖ + ‖walshVec r 2‖ = Real.sqrt 2)
        (by linarith : ‖walshVec r 0‖ ^ 2 + ‖walshVec r 2‖ ^ 2 = 1)
      rcases hq_cases with rfl | rfl | rfl
      · exact h0
      · exact absurd rfl hq
      · exact h2'
    · rw [hq0n] at hparseval hsat
      have ⟨h0, h1⟩ := hpair_half (by linarith : ‖walshVec r 0‖ + ‖walshVec r 1‖ = Real.sqrt 2)
        (by linarith : ‖walshVec r 0‖ ^ 2 + ‖walshVec r 1‖ ^ 2 = 1)
      rcases hq_cases with rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact absurd rfl hq
  · have hmin : min d 3 = 3 := Nat.min_eq_right (by omega)
    rw [hmin]
    exact ⟨by simpa using hle3, fun h => absurd h hd2⟩

/-- Exact acceptance table and trueScore of a Type A seed. -/
lemma typeA_table_and_trueScore {d : ℕ} {r : Label → Space d} {a : Label → ℝ}
    {v : Label → Space d} (hA : IsTypeA r a v) :
    (∀ i j, seedTable r a v i j = (1 + ⟪r i, r j⟫) / 2) ∧
    trueScore (seedTable r a v) = 4 := by
  obtain ⟨hnorm, _, heff⟩ := hA
  have htab (i j : Label) : seedTable r a v i j = (1 + ⟪r i, r j⟫) / 2 := by
    unfold seedTable
    rw [(heff j).1, (heff j).2, real_inner_smul_left, real_inner_comm]
    ring
  refine ⟨htab, ?_⟩
  unfold trueScore
  have hdiag (i : Label) : seedTable r a v i i = 1 := by
    rw [htab i i, real_inner_self_eq_norm_sq, hnorm i]
    norm_num
  simp [hdiag]

/-! ## 2. Type B distinguished function, Walsh norms, and table entries -/

/-- The unique balanced function `q ∈ Fin 3` that is constant on `{a0, a1}` (for `a0 ≠ a1`). -/
def pairFunc (a0 a1 : Label) : Fin 3 :=
  if a0.1 = a1.1 then 0 else if a0.2 = a1.2 then 1 else 2

/-- For any 2-element subset `J = {a0, a1}`, the unique `q0 = pairFunc a0 a1` separates `J` from
`Jᶜ`, while the other two functions split both `J` and `Jᶜ` evenly. -/
lemma pairFunc_signs (a0 a1 : Label) (hne : a0 ≠ a1) :
    let J : Finset Label := {a0, a1}
    let q0 := pairFunc a0 a1
    (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      walshSign q0 a0 = σ ∧ walshSign q0 a1 = σ ∧
      ∀ c, c ∉ J → walshSign q0 c = -σ) ∧
    (∀ q : Fin 3, q ≠ q0 →
      walshSign q a0 + walshSign q a1 = 0 ∧
      ∑ c ∈ Jᶜ, walshSign q c = 0) := by
  have hcompl_of_pair (q : Fin 3) (hpair : walshSign q a0 + walshSign q a1 = 0) :
      ∑ c ∈ ({a0, a1} : Finset Label)ᶜ, walshSign q c = 0 := by
    have htot := walshSign_sum_zero q
    rw [← sum_add_sum_compl ({a0, a1} : Finset Label), Finset.sum_pair hne] at htot
    linarith
  suffices h :
      (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        walshSign (pairFunc a0 a1) a0 = σ ∧ walshSign (pairFunc a0 a1) a1 = σ ∧
        ∀ c : Label, c ∉ ({a0, a1} : Finset Label) → walshSign (pairFunc a0 a1) c = -σ) ∧
      (∀ q : Fin 3, q ≠ pairFunc a0 a1 → walshSign q a0 + walshSign q a1 = 0) by
    exact ⟨h.1, fun q hq => ⟨h.2 q hq, hcompl_of_pair q (h.2 q hq)⟩⟩
  clear hcompl_of_pair
  refine ⟨⟨walshSign (pairFunc a0 a1) a0, ?_, rfl, ?_, ?_⟩, ?_⟩
  · unfold walshSign; cases xorTarget (pairFunc a0 a1) a0 <;> simp
  · rcases a0 with ⟨x0, y0⟩; rcases a1 with ⟨x1, y1⟩
    cases x0 <;> cases y0 <;> cases x1 <;> cases y1 <;>
      first | exact absurd rfl hne | simp [pairFunc, walshSign, xorTarget]
  · intro c hc
    rcases a0 with ⟨x0, y0⟩; rcases a1 with ⟨x1, y1⟩; rcases c with ⟨cx, cy⟩
    cases x0 <;> cases y0 <;> cases x1 <;> cases y1 <;> cases cx <;> cases cy <;>
      simp_all [pairFunc, walshSign, xorTarget]
  · intro q hq
    rcases a0 with ⟨x0, y0⟩; rcases a1 with ⟨x1, y1⟩
    cases x0 <;> cases y0 <;> cases x1 <;> cases y1
    all_goals first
      | exact absurd rfl hne
      | (fin_cases q <;> simp_all [pairFunc, walshSign, xorTarget])

/-- Exact Walsh norms and acceptance table entries for a Type B seed. -/
lemma typeB_walsh_and_table {d : ℕ} {b : ℝ} (hb : RootSpec b) {J : Finset Label}
    {r : Label → Space d} {a : Label → ℝ} {v : Label → Space d}
    (hB : IsTypeB b J r a v) :
    let s := Real.sqrt (1 + b)
    let t := Real.sqrt (3 - b)
    (∃ q0 : Fin 3,
      (∀ x ∈ J, ∀ y ∈ J, x ≠ y → pairFunc x y = q0) ∧
      ‖walshVec r q0‖ = (3 - b) / 4 ∧
      (∀ q : Fin 3, q ≠ q0 → ‖walshVec r q‖ = s * t / 4) ∧
      ∑ q : Fin 3, ‖walshVec r q‖ = 3 * ((3 - b + 2 * s * t) / 12)) ∧
    (∀ j ∈ J, seedTable r a v j j = (1 + s * (1 - b / 2)) / 2) ∧
    (∀ j ∈ J, ∀ i : Label, i ≠ j → seedTable r a v i j = (1 - s / 2) / 2) ∧
    (∀ j ∉ J, ∀ i : Label, seedTable r a v i j = 0) ∧
    trueScore (seedTable r a v) = 1 + s * (1 - b / 2) := by
  intro s t
  obtain ⟨a0, a1, e0, e1, hne, hJeq, he0, he1, he01, hr0, hr1, hrout, ha0, hv0, ha1, hv1, hout⟩ := hB
  have hs2 : s ^ 2 = 1 + b := hb.s_sq
  have ht2 : t ^ 2 = 3 - b := hb.t_sq
  have hs_pos : 0 < s := hb.s_pos
  have ht_pos : 0 < t := hb.t_pos
  have he10 : ⟪e1, e0⟫ = 0 := by rw [real_inner_comm, he01]
  have hq0_spec := pairFunc_signs a0 a1 hne
  let q0 := pairFunc a0 a1
  -- Compute Walsh vectors of `r`
  have hwalsh_q0 : ‖walshVec r q0‖ = (3 - b) / 4 := by
    obtain ⟨σ, hσ, hs0, hs1, hsout⟩ := hq0_spec.1
    have hsum_all : ∑ i : Label, walshSign q0 i • r i = (σ * (3 - b)) • e0 := by
      rw [← sum_add_sum_compl J, hJeq, Finset.sum_pair hne, hs0, hs1, hr0, hr1]
      have hJc : Jᶜ.card = 2 := by
        rw [card_compl, card_label, hJeq, Finset.card_pair hne]
      have hsumJc : ∑ c ∈ ({a0, a1} : Finset Label)ᶜ, walshSign q0 c • r c = (2 * σ) • e0 := by
        have hterm (c : Label) (hc : c ∈ ({a0, a1} : Finset Label)ᶜ) :
            walshSign q0 c • r c = σ • e0 := by
          have hc' : c ∉ ({a0, a1} : Finset Label) := mem_compl.mp hc
          rw [hsout c hc', hrout c (hJeq ▸ hc')]
          module
        rw [sum_congr rfl hterm, sum_const, show ({a0, a1} : Finset Label)ᶜ.card = 2 from hJeq ▸ hJc]
        module
      rw [hsumJc]
      module
    unfold walshVec
    rw [hsum_all, smul_smul, norm_smul, he0, mul_one, Real.norm_eq_abs]
    rcases hσ with rfl | rfl
    · rw [abs_of_pos (by linarith [hb.lt_one])]; ring
    · rw [show (1 / 4 : ℝ) * (-1 * (3 - b)) = -((3 - b) / 4) by ring, abs_neg,
        abs_of_pos (by linarith [hb.lt_one])]
  have hwalsh_other (q : Fin 3) (hq : q ≠ q0) : ‖walshVec r q‖ = s * t / 4 := by
    obtain ⟨hpair0, hcompl0⟩ := hq0_spec.2 q hq
    have hsum_all : ∑ i : Label, walshSign q i • r i = (walshSign q a0 * (s * t)) • e1 := by
      rw [← sum_add_sum_compl J, hJeq, Finset.sum_pair hne, hr0, hr1]
      have hsumJc : ∑ c ∈ ({a0, a1} : Finset Label)ᶜ, walshSign q c • r c = 0 := by
        calc
          ∑ c ∈ ({a0, a1} : Finset Label)ᶜ, walshSign q c • r c
              = ∑ c ∈ ({a0, a1} : Finset Label)ᶜ, walshSign q c • (-e0) :=
                sum_congr rfl fun c hc => by rw [hrout c (hJeq ▸ mem_compl.mp hc)]
          _ = (∑ c ∈ ({a0, a1} : Finset Label)ᶜ, walshSign q c) • (-e0) := by rw [← sum_smul]
          _ = 0 := by rw [hcompl0, zero_smul]
      rw [hsumJc, add_zero]
      have hs1_eq : walshSign q a1 = -walshSign q a0 := by linarith
      rw [hs1_eq]
      module
    unfold walshVec
    rw [hsum_all, smul_smul, norm_smul, he1, mul_one, Real.norm_eq_abs]
    have hsign_abs : |walshSign q a0| = 1 := by
      unfold walshSign; cases xorTarget q a0 <;> norm_num
    rw [abs_mul, abs_mul, hsign_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
      abs_of_pos (mul_pos hs_pos ht_pos)]
    ring
  have hwalsh_sum : ∑ q : Fin 3, ‖walshVec r q‖ = 3 * ((3 - b + 2 * s * t) / 12) := by
    rw [Fin.sum_univ_three]
    have hq0_cases : q0 = 0 ∨ q0 = 1 ∨ q0 = 2 := by
      rcases q0 with ⟨v, hv⟩; interval_cases v <;> simp
    rcases hq0_cases with hq | hq | hq
    · rw [hq] at hwalsh_q0 hwalsh_other
      rw [hwalsh_q0, hwalsh_other 1 (by decide), hwalsh_other 2 (by decide)]; ring
    · rw [hq] at hwalsh_q0 hwalsh_other
      rw [hwalsh_other 0 (by decide), hwalsh_q0, hwalsh_other 2 (by decide)]; ring
    · rw [hq] at hwalsh_q0 hwalsh_other
      rw [hwalsh_other 0 (by decide), hwalsh_other 1 (by decide), hwalsh_q0]; ring
  have hpf_uniq (x : Label) (hx : x ∈ J) (y : Label) (hy : y ∈ J) (hxy : x ≠ y) :
      pairFunc x y = q0 := by
    rw [hJeq, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · rfl
    · unfold q0 pairFunc
      by_cases h1 : x.1 = y.1
      · simp only [h1, ite_true]
      · have h1' : y.1 ≠ x.1 := Ne.symm h1
        by_cases h2 : x.2 = y.2
        · simp only [h1, h1', h2, ite_false, ite_true]
        · have h2' : y.2 ≠ x.2 := Ne.symm h2
          simp only [h1, h1', h2, h2', ite_false]
    · exact absurd rfl hxy
  -- Compute table entries
  have hdiag (j : Label) (hj : j ∈ J) : seedTable r a v j j = (1 + s * (1 - b / 2)) / 2 := by
    rw [hJeq, mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl
    · unfold seedTable
      rw [ha0, hv0, hr0]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, he0, he1, he01, he10]
      linear_combination (s / 8) * ht2
    · unfold seedTable
      rw [ha1, hv1, hr1]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, he0, he1, he01, he10]
      linear_combination (s / 8) * ht2
  have hoff (j : Label) (hj : j ∈ J) (i : Label) (hij : i ≠ j) :
      seedTable r a v i j = (1 - s / 2) / 2 := by
    rw [hJeq, mem_insert, mem_singleton] at hj
    by_cases hi : i ∈ J
    · rw [hJeq, mem_insert, mem_singleton] at hi
      rcases hj with rfl | rfl <;> rcases hi with rfl | rfl
      · exact absurd rfl hij
      · unfold seedTable
        rw [ha0, hv0, hr1]
        simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, he0, he1, he01, he10]
        linear_combination -(s / 8) * ht2
      · unfold seedTable
        rw [ha1, hv1, hr0]
        simp only [inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, he0, he1, he01, he10]
        linear_combination -(s / 8) * ht2
      · exact absurd rfl hij
    · rcases hj with rfl | rfl
      · unfold seedTable
        rw [ha0, hv0, hrout i hi]
        simp only [inner_neg_right, inner_add_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, he0, he10]
        ring
      · unfold seedTable
        rw [ha1, hv1, hrout i hi]
        simp only [inner_neg_right, inner_sub_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, he0, he10]
        ring
  have hout_tab (j : Label) (hj : j ∉ J) (i : Label) : seedTable r a v i j = 0 := by
    unfold seedTable
    rw [(hout j hj).1, (hout j hj).2, inner_zero_left, add_zero]
  have htrue : trueScore (seedTable r a v) = 1 + s * (1 - b / 2) := by
    unfold trueScore
    rw [← sum_add_sum_compl J]
    have h1 : ∑ j ∈ J, seedTable r a v j j = 1 + s * (1 - b / 2) := by
      rw [hJeq, Finset.sum_pair hne, hdiag a0 (hJeq ▸ by simp), hdiag a1 (hJeq ▸ by simp)]
      ring
    have h2 : ∑ j ∈ Jᶜ, seedTable r a v j j = 0 :=
      sum_eq_zero fun j hj => hout_tab j (mem_compl.mp hj) j
    rw [h1, h2, add_zero]
  exact ⟨⟨q0, hpf_uniq, hwalsh_q0, hwalsh_other, hwalsh_sum⟩, hdiag, hoff, hout_tab, htrue⟩

end
end JointEqualityXor.Internal
