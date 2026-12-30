module

/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache License, Version 2.0, as described in the file LICENSE.
Authors: Bryan Ehrlich
-/

public import JointEqualityXor.Walsh

/-!
# Mixture rigidity, sharp XOR recovery frontier, and shared-seed lower bounds

Proves all lower bounds and rigidity theorems for positive-weight shared-randomness protocols
on `ℝ^d` (`d ≥ 2`):
1. Optimal equality error lower bound `e = b / (1 + 3 * b)`.
2. Exact equality-only seed lower bounds: `4 ≤ m` for `d = 2`, `3 ≤ m` for `d ≥ 3`.
3. Sharp XOR-triad recovery upper bound `R ≤ rMax(d)` among equality-optimal protocols.
4. Exact joint-optimality seed lower bounds: `9 ≤ m` for `d = 2`, `7 ≤ m` for `d ≥ 3`.
-/

@[expose] public section

namespace JointEqualityXor.Internal

open Finset
open scoped BigOperators RealInnerProductSpace

noncomputable section

/-- Averaged equality acceptance table of a mixture. -/
def mixEq {d m : ℕ} (w : Fin m → ℝ) (enc : Fin m → Label → Space d)
    (eqA : Fin m → Label → ℝ) (eqV : Fin m → Label → Space d) (i j : Label) : ℝ :=
  ∑ k, w k * seedTable (enc k) (eqA k) (eqV k) i j

/-- Averaged XOR correctness of a mixture. -/
def mixXor {d m : ℕ} (w : Fin m → ℝ) (enc : Fin m → Label → Space d)
    (xorA : Fin m → Fin 3 → ℝ) (xorV : Fin m → Fin 3 → Space d) (q : Fin 3) (i : Label) : ℝ :=
  ∑ k, w k * singleXorCorrect (enc k) (xorA k q) (xorV k q) q i

lemma mixEq_score_eq {d m : ℕ} (b : ℝ) (w : Fin m → ℝ) (enc : Fin m → Label → Space d)
    (eqA : Fin m → Label → ℝ) (eqV : Fin m → Label → Space d) :
    trueScore (mixEq w enc eqA eqV) - b * falseScore (mixEq w enc eqA eqV) =
      ∑ k, w k * (trueScore (seedTable (enc k) (eqA k) (eqV k)) -
        b * falseScore (seedTable (enc k) (eqA k) (eqV k))) := by
  unfold trueScore falseScore mixEq
  simp_rw [mul_sub, sum_sub_distrib]
  congr 1
  · rw [sum_comm]
    exact sum_congr rfl fun k _ => (mul_sum _ _ _).symm
  · have hswap : ∑ i : Label, ∑ j ∈ univ.erase i, ∑ k : Fin m,
          w k * seedTable (enc k) (eqA k) (eqV k) i j =
        ∑ k : Fin m, w k * ∑ i : Label, ∑ j ∈ univ.erase i,
          seedTable (enc k) (eqA k) (eqV k) i j := by
      calc
        ∑ i : Label, ∑ j ∈ univ.erase i, ∑ k : Fin m,
              w k * seedTable (enc k) (eqA k) (eqV k) i j
            = ∑ i : Label, ∑ k : Fin m, ∑ j ∈ univ.erase i,
                w k * seedTable (enc k) (eqA k) (eqV k) i j :=
              sum_congr rfl fun i _ => sum_comm
        _ = ∑ k : Fin m, ∑ i : Label, ∑ j ∈ univ.erase i,
              w k * seedTable (enc k) (eqA k) (eqV k) i j := sum_comm
        _ = ∑ k : Fin m, w k * ∑ i : Label, ∑ j ∈ univ.erase i,
              seedTable (enc k) (eqA k) (eqV k) i j := by
              refine sum_congr rfl fun k _ => ?_
              rw [mul_sum]
              exact sum_congr rfl fun i _ => (mul_sum _ _ _).symm
    rw [hswap, mul_sum]
    exact sum_congr rfl fun k _ => by ring

/-- Lower bound `4 - (4 + 12 * b) * δ ≤ T - b * F` from worst-case error `≤ δ`. -/
lemma score_lower_of_err {P : Label → Label → ℝ} {b δ : ℝ} (hb : 0 ≤ b)
    (hdiag : ∀ i, 1 - P i i ≤ δ) (hoff : ∀ i j, i ≠ j → P i j ≤ δ) :
    4 - (4 + 12 * b) * δ ≤ trueScore P - b * falseScore P := by
  have ht : 4 * (1 - δ) ≤ trueScore P := by
    have h := sum_le_sum (s := (univ : Finset Label)) fun i _ => show 1 - δ ≤ P i i by linarith [hdiag i]
    simp only [sum_const, card_univ, card_label, nsmul_eq_mul, Nat.cast_ofNat] at h
    unfold trueScore; linarith
  have hf : falseScore P ≤ 12 * δ := by
    calc
      falseScore P ≤ ∑ _i : Label, ∑ _j ∈ univ.erase _i, δ :=
        sum_le_sum fun i _ => sum_le_sum fun j hj => hoff i j (mem_erase.mp hj).1.symm
      _ = 12 * δ := by simp [card_erase_of_mem]; ring
  linarith [mul_le_mul_of_nonneg_left hf hb]

/-- **Theorem 1 (Equality lower bound for all mixtures on `ℝ^d`):** -/
theorem equality_lower_bound {d m : ℕ} {b : ℝ} (hb : RootSpec b)
    (w : Fin m → ℝ) (hw_pos : ∀ k, 0 < w k) (hw_sum : ∑ k, w k = 1)
    (enc : Fin m → Label → Space d) (henc : ∀ k i, ‖enc k i‖ ≤ 1)
    (eqA : Fin m → Label → ℝ) (eqV : Fin m → Label → Space d)
    (heq : ∀ k j, ‖eqV k j‖ ≤ eqA k j ∧ ‖eqV k j‖ ≤ 1 - eqA k j)
    (δ : ℝ) (hdiag : ∀ i, 1 - mixEq w enc eqA eqV i i ≤ δ)
    (hoff : ∀ i j, i ≠ j → mixEq w enc eqA eqV i j ≤ δ) :
    b / (1 + 3 * b) ≤ δ := by
  have hlow := score_lower_of_err hb.pos.le hdiag hoff
  have hup : trueScore (mixEq w enc eqA eqV) - b * falseScore (mixEq w enc eqA eqV) ≤ 4 * (1 - b) := by
    rw [mixEq_score_eq]
    calc
      ∑ k, w k * (trueScore (seedTable (enc k) (eqA k) (eqV k)) -
            b * falseScore (seedTable (enc k) (eqA k) (eqV k)))
          ≤ ∑ k, w k * (4 * (1 - b)) :=
            sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
              (single_seed_bound_and_extremizers hb (enc k) (eqA k) (eqV k) (henc k) (heq k)).1
              (hw_pos k).le
      _ = 4 * (1 - b) := by rw [← sum_mul, hw_sum, one_mul]
  rw [div_le_iff₀ (by linarith [hb.pos])]
  linarith

/-- Helper: exact list of all 6 two-element subsets of `Label`. -/
def pairAt (idx : Fin 6) : Finset Label :=
  match idx.val with
  | 0 => {(false, false), (false, true)}
  | 1 => {(true, false), (true, true)}
  | 2 => {(false, false), (true, false)}
  | 3 => {(false, true), (true, true)}
  | 4 => {(false, false), (true, true)}
  | _ => {(false, true), (true, false)}

lemma pairAt_card (idx : Fin 6) : (pairAt idx).card = 2 := by
  fin_cases idx <;> decide

lemma pairAt_injective : Function.Injective pairAt := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hij; decide)

lemma mem_pairAt_cases (J : Finset Label) (hJ : J.card = 2) :
    ∃ idx : Fin 6, J = pairAt idx := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hJ
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2
  all_goals first
    | exact absurd rfl hab
    | exact ⟨0, by decide⟩
    | exact ⟨1, by decide⟩
    | exact ⟨2, by decide⟩
    | exact ⟨3, by decide⟩
    | exact ⟨4, by decide⟩
    | exact ⟨5, by decide⟩

/-- Every 2-element subset of `Label` has a well-defined distinguished function `q ∈ Fin 3`. -/
def setFunc (J : Finset Label) : Fin 3 :=
  if J = pairAt 0 ∨ J = pairAt 1 then 0
  else if J = pairAt 2 ∨ J = pairAt 3 then 1
  else 2

lemma setFunc_eq_pairFunc {J : Finset Label} {a0 a1 : Label} (hne : a0 ≠ a1)
    (hJ : J = {a0, a1}) : setFunc J = pairFunc a0 a1 := by
  subst hJ
  rcases a0 with ⟨a01, a02⟩; rcases a1 with ⟨a11, a12⟩
  cases a01 <;> cases a02 <;> cases a11 <;> cases a12 <;>
    first | exact absurd rfl hne | decide

/-- **Theorem 2 & 3 & 4 (Complete rigidity, XOR frontier, and shared-seed lower bounds):** -/
theorem equality_and_xor_rigidity {d m : ℕ} (hd : 2 ≤ d) {b : ℝ} (hb : RootSpec b)
    (w : Fin m → ℝ) (hw_pos : ∀ k, 0 < w k) (hw_sum : ∑ k, w k = 1)
    (enc : Fin m → Label → Space d) (henc : ∀ k i, ‖enc k i‖ ≤ 1)
    (eqA : Fin m → Label → ℝ) (eqV : Fin m → Label → Space d)
    (heq : ∀ k j, ‖eqV k j‖ ≤ eqA k j ∧ ‖eqV k j‖ ≤ 1 - eqA k j)
    (xorA : Fin m → Fin 3 → ℝ) (xorV : Fin m → Fin 3 → Space d)
    (hxor : ∀ k q, ‖xorV k q‖ ≤ xorA k q ∧ ‖xorV k q‖ ≤ 1 - xorA k q)
    (hdiag : ∀ i, 1 - mixEq w enc eqA eqV i i ≤ b / (1 + 3 * b))
    (hoff : ∀ i j, i ≠ j → mixEq w enc eqA eqV i j ≤ b / (1 + 3 * b)) :
    let s := Real.sqrt (1 + b)
    let t := Real.sqrt (3 - b)
    let e := b / (1 + 3 * b)
    let α := 4 * e / (3 - s * (1 - b / 2))
    let h := (3 - b + 2 * s * t) / 12
    let rMax := (1 + α * h + (1 - α) * Real.sqrt (min d 3 : ℕ) / 3) / 2
    (d = 2 → 4 ≤ m) ∧
    (3 ≤ d → 3 ≤ m) ∧
    (∀ R, (∀ q i, R ≤ mixXor w enc xorA xorV q i) → R ≤ rMax) ∧
    ((∀ q i, rMax ≤ mixXor w enc xorA xorV q i) →
      (d = 2 → 9 ≤ m) ∧ (3 ≤ d → 7 ≤ m)) := by
  classical
  intro s t e α h rMax
  have hden1 : 0 < 1 + 3 * b := by linarith [hb.pos]
  have hden2 : 0 < 3 - s * (1 - b / 2) := hb.four_sub_TB_pos
  have hα_bd := hb.alpha_bounds
  have hα_pos : 0 < α := hα_bd.1
  have hα_lt1 : α < 1 := hα_bd.2
  have hTB_def : 1 + s * (1 - b / 2) = 4 - (3 - s * (1 - b / 2)) := by ring
  have hTB_pos : 0 < 1 + s * (1 - b / 2) := by
    have ⟨hs1, _⟩ := hb.s_bounds
    nlinarith [hb.lt_one]
  have hα_eq : α * (3 - s * (1 - b / 2)) = 4 * e := div_mul_cancel₀ _ hden2.ne'
  have he_poly : 4 - (4 + 12 * b) * e = 4 * (1 - b) := by
    have hdiv : (1 + 3 * b) * (b / (1 + 3 * b)) = b := mul_div_cancel₀ b hden1.ne'
    dsimp only [e]
    linear_combination -4 * hdiv
  -- Step 1: Every entry saturates `e` and every seed saturates `T_k - b F_k = 4(1 - b)`
  let tab (k : Fin m) := seedTable (enc k) (eqA k) (eqV k)
  let sc (k : Fin m) := trueScore (tab k) - b * falseScore (tab k)
  have hsc_le (k : Fin m) : sc k ≤ 4 * (1 - b) :=
    (single_seed_bound_and_extremizers hb (enc k) (eqA k) (eqV k) (henc k) (heq k)).1
  have hlow := score_lower_of_err hb.pos.le hdiag hoff
  have hup : trueScore (mixEq w enc eqA eqV) - b * falseScore (mixEq w enc eqA eqV) ≤ 4 * (1 - b) := by
    rw [mixEq_score_eq]
    calc
      ∑ k, w k * sc k ≤ ∑ k, w k * (4 * (1 - b)) :=
        sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hsc_le k) (hw_pos k).le
      _ = 4 * (1 - b) := by rw [← sum_mul, hw_sum, one_mul]
  have hscore_eq : trueScore (mixEq w enc eqA eqV) - b * falseScore (mixEq w enc eqA eqV) = 4 * (1 - b) := by
    linarith [he_poly]
  have hdiag_eq (i : Label) : mixEq w enc eqA eqV i i = 1 - e := by
    have ht_le : 4 * (1 - e) ≤ trueScore (mixEq w enc eqA eqV) := by
      have hh := sum_le_sum (s := (univ : Finset Label)) fun x _ =>
        show 1 - e ≤ mixEq w enc eqA eqV x x by linarith [hdiag x]
      simp only [sum_const, card_univ, card_label, nsmul_eq_mul, Nat.cast_ofNat] at hh
      unfold trueScore; linarith
    have hf_le : falseScore (mixEq w enc eqA eqV) ≤ 12 * e := by
      calc
        falseScore (mixEq w enc eqA eqV) ≤ ∑ _x : Label, ∑ _y ∈ univ.erase _x, e :=
          sum_le_sum fun x _ => sum_le_sum fun y hy => hoff x y (mem_erase.mp hy).1.symm
        _ = 12 * e := by simp [card_erase_of_mem]; ring
    have ht_eq : trueScore (mixEq w enc eqA eqV) = 4 * (1 - e) := by
      nlinarith only [hb.pos, hscore_eq, he_poly, ht_le, hf_le]
    have hsum_eq : ∑ _x : Label, (1 - e) = ∑ x : Label, mixEq w enc eqA eqV x x := by
      simp only [sum_const, card_univ, card_label, nsmul_eq_mul, Nat.cast_ofNat]
      exact ht_eq.symm
    exact ((sum_eq_sum_iff_of_le (fun x _ => show 1 - e ≤ mixEq w enc eqA eqV x x by
      linarith [hdiag x])).mp hsum_eq i (mem_univ i)).symm
  have hoff_eq (i j : Label) (hij : i ≠ j) : mixEq w enc eqA eqV i j = e := by
    have ht_eq : trueScore (mixEq w enc eqA eqV) = 4 * (1 - e) := by
      simp only [trueScore, hdiag_eq, sum_const, card_univ, card_label, nsmul_eq_mul, Nat.cast_ofNat]
    have hf_eq : falseScore (mixEq w enc eqA eqV) = 12 * e := by
      nlinarith only [hb.pos, hscore_eq, he_poly, ht_eq]
    have hsum_eq : ∑ x : Label, ∑ y ∈ univ.erase x, mixEq w enc eqA eqV x y =
        ∑ _x : Label, ∑ _y ∈ univ.erase _x, e := by
      have hrhs : ∑ _x : Label, ∑ _y ∈ univ.erase _x, e = 12 * e := by
        simp [card_erase_of_mem]; ring
      rw [hrhs]; exact hf_eq
    have hrow_eq := (sum_eq_sum_iff_of_le (fun x _ =>
      sum_le_sum fun y hy => hoff x y (mem_erase.mp hy).1.symm)).mp hsum_eq i (mem_univ i)
    exact (sum_eq_sum_iff_of_le (fun y hy => hoff i y (mem_erase.mp hy).1.symm)).mp hrow_eq j
      (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)
  have hsc_eq (k : Fin m) : sc k = 4 * (1 - b) := by
    have hsum : ∑ j, w j * sc j = ∑ j, w j * (4 * (1 - b)) := by
      rw [← sum_mul, hw_sum, one_mul, ← mixEq_score_eq]
      exact hscore_eq
    have hk := (sum_eq_sum_iff_of_le (fun j _ =>
      mul_le_mul_of_nonneg_left (hsc_le j) (hw_pos j).le)).mp hsum k (mem_univ k)
    exact mul_left_cancel₀ (hw_pos k).ne' hk
  -- Step 2: Partition `Fin m` into `A` (Type A) and `B` (Type B)
  let A : Finset (Fin m) := univ.filter (fun k => trueScore (tab k) = 4)
  let B : Finset (Fin m) := Aᶜ
  have hAB_card : A.card + B.card = m := by
    simp [B, Finset.card_add_card_compl]
  have hA_spec (k : Fin m) (hk : k ∈ A) : IsTypeA (enc k) (eqA k) (eqV k) := by
    have htrue4 : trueScore (tab k) = 4 := (mem_filter.mp hk).2
    rcases (single_seed_bound_and_extremizers hb (enc k) (eqA k) (eqV k) (henc k) (heq k)).2
        (hsc_eq k) with hA | ⟨J, _, hB⟩
    · exact hA
    · have hTB := (typeB_walsh_and_table hb hB).2.2.2.2
      change trueScore (tab k) = 1 + s * (1 - b / 2) at hTB
      linarith [hden2]
  have hB_spec (k : Fin m) (hk : k ∈ B) :
      ∃ J : Finset Label, J.card = 2 ∧ IsTypeB b J (enc k) (eqA k) (eqV k) := by
    have hnot4 : trueScore (tab k) ≠ 4 := fun h4 => mem_compl.mp hk (mem_filter.mpr ⟨mem_univ k, h4⟩)
    rcases (single_seed_bound_and_extremizers hb (enc k) (eqA k) (eqV k) (henc k) (heq k)).2
        (hsc_eq k) with hA | hB
    · exact absurd (typeA_table_and_trueScore hA).2 hnot4
    · exact hB
  let Jof (k : Fin m) : Finset Label :=
    if hk : k ∈ B then (hB_spec k hk).choose else ∅
  have hJof_card (k : Fin m) (hk : k ∈ B) : (Jof k).card = 2 := by
    simp only [Jof, hk, ↓reduceDIte]
    exact (hB_spec k hk).choose_spec.1
  have hJof_typeB (k : Fin m) (hk : k ∈ B) : IsTypeB b (Jof k) (enc k) (eqA k) (eqV k) := by
    simp only [Jof, hk, ↓reduceDIte]
    exact (hB_spec k hk).choose_spec.2
  -- Step 3: Total weights `∑_{k ∈ B} w k = α` and `∑_{k ∈ A} w k = 1 - α`
  have hwAB : ∑ k ∈ A, w k + ∑ k ∈ B, w k = 1 := by
    rw [sum_add_sum_compl A, hw_sum]
  have hwB : ∑ k ∈ B, w k = α := by
    have htrue_mix : trueScore (mixEq w enc eqA eqV) = 4 * (1 - e) := by
      simp only [trueScore, hdiag_eq, sum_const, card_univ, card_label, nsmul_eq_mul, Nat.cast_ofNat]
    have htrue_split : trueScore (mixEq w enc eqA eqV) =
        4 * (∑ k ∈ A, w k) + (1 + s * (1 - b / 2)) * (∑ k ∈ B, w k) := by
      unfold trueScore mixEq
      rw [sum_comm, ← sum_add_sum_compl A]
      congr 1
      · calc
          ∑ k ∈ A, ∑ i : Label, w k * tab k i i
              = ∑ k ∈ A, w k * trueScore (tab k) :=
                sum_congr rfl fun k _ => (mul_sum _ _ _).symm
          _ = ∑ k ∈ A, w k * 4 :=
                sum_congr rfl fun k hk => by rw [(typeA_table_and_trueScore (hA_spec k hk)).2]
          _ = 4 * ∑ k ∈ A, w k := by rw [← sum_mul]; ring
      · calc
          ∑ k ∈ B, ∑ i : Label, w k * tab k i i
              = ∑ k ∈ B, w k * trueScore (tab k) :=
                sum_congr rfl fun k _ => (mul_sum _ _ _).symm
          _ = ∑ k ∈ B, w k * (1 + s * (1 - b / 2)) :=
                sum_congr rfl fun k hk => by rw [(typeB_walsh_and_table hb (hJof_typeB k hk)).2.2.2.2]
          _ = (1 + s * (1 - b / 2)) * ∑ k ∈ B, w k := by rw [← sum_mul]; ring
    have hdiff : (3 - s * (1 - b / 2)) * (∑ k ∈ B, w k) = 4 * e := by
      linarith only [htrue_mix, htrue_split, hwAB]
    have hmul : (3 - s * (1 - b / 2)) * (∑ k ∈ B, w k) = (3 - s * (1 - b / 2)) * α := by
      linarith only [hdiff, hα_eq]
    exact mul_left_cancel₀ hden2.ne' hmul
  have hwA : ∑ k ∈ A, w k = 1 - α := by linarith
  have hA_ge1 : 1 ≤ A.card := by
    by_contra! h0
    have hAe : A = ∅ := card_eq_zero.mp (by omega)
    rw [hAe, sum_empty] at hwA
    linarith [hα_lt1]
  -- Step 4: Per-label active weight `∑_{k ∈ B, j ∈ Jof k} w k = α / 2`
  have hact_wt (j : Label) : ∑ k ∈ B.filter (fun k => j ∈ Jof k), w k = α / 2 := by
    have hj := hdiag_eq j
    unfold mixEq at hj
    rw [← sum_add_sum_compl A] at hj
    have hA_part : ∑ k ∈ A, w k * tab k j j = 1 - α := by
      calc
        ∑ k ∈ A, w k * tab k j j = ∑ k ∈ A, w k * 1 := by
          refine sum_congr rfl fun k hk => ?_
          dsimp only [tab]
          have ⟨htab, _⟩ := typeA_table_and_trueScore (hA_spec k hk)
          rw [htab j j, real_inner_self_eq_norm_sq, (hA_spec k hk).1 j]
          norm_num
        _ = 1 - α := by simp [hwA]
    have hB_part : ∑ k ∈ B, w k * tab k j j =
        ((1 + s * (1 - b / 2)) / 2) * ∑ k ∈ B.filter (fun k => j ∈ Jof k), w k := by
      rw [← sum_filter_add_sum_filter_not B (fun k => j ∈ Jof k)]
      have hzero : ∑ k ∈ B.filter (fun k => j ∉ Jof k), w k * tab k j j = 0 := by
        refine sum_eq_zero fun k hk => ?_
        dsimp only [tab]
        have hmem := mem_filter.mp hk
        rw [(typeB_walsh_and_table hb (hJof_typeB k hmem.1)).2.2.2.1 j hmem.2 j, mul_zero]
      have hval : ∑ k ∈ B.filter (fun k => j ∈ Jof k), w k * tab k j j =
          ((1 + s * (1 - b / 2)) / 2) * ∑ k ∈ B.filter (fun k => j ∈ Jof k), w k := by
        rw [mul_sum]
        refine sum_congr rfl fun k hk => ?_
        dsimp only [tab]
        have hmem := mem_filter.mp hk
        rw [(typeB_walsh_and_table hb (hJof_typeB k hmem.1)).2.1 j hmem.2]
        ring
      rw [hzero, add_zero, hval]
    have heq_mul : ((1 + s * (1 - b / 2)) / 2) * ∑ k ∈ B.filter (fun k => j ∈ Jof k), w k =
        ((1 + s * (1 - b / 2)) / 2) * (α / 2) := by
      have : α - e = ((1 + s * (1 - b / 2)) / 2) * (α / 2) := by linarith only [hα_eq]
      linarith only [hj, hA_part, hB_part, this]
    exact mul_left_cancel₀ (by linarith [hTB_pos]) heq_mul
  -- Complementary pair weights are equal!
  let pairWt (idx : Fin 6) : ℝ := ∑ k ∈ B.filter (fun k => Jof k = pairAt idx), w k
  have hpairWt_nonneg (idx : Fin 6) : 0 ≤ pairWt idx :=
    sum_nonneg fun k _ => (hw_pos k).le
  have hlabel_pairWt (j : Label) :
      ∑ k ∈ B.filter (fun k => j ∈ Jof k), w k =
        ∑ idx ∈ univ.filter (fun idx : Fin 6 => j ∈ pairAt idx), pairWt idx := by
    have hsplit : B.filter (fun k => j ∈ Jof k) =
        (univ.filter (fun idx : Fin 6 => j ∈ pairAt idx)).biUnion
          (fun idx => B.filter (fun k => Jof k = pairAt idx)) := by
      ext k
      simp only [mem_filter, mem_biUnion, mem_univ, true_and]
      constructor
      · rintro ⟨hkB, hj⟩
        obtain ⟨idx, hidx⟩ := mem_pairAt_cases (Jof k) (hJof_card k hkB)
        exact ⟨idx, hidx ▸ hj, hkB, hidx⟩
      · rintro ⟨idx, hj, hkB, hidx⟩
        exact ⟨hkB, hidx.symm ▸ hj⟩
    rw [hsplit, sum_biUnion]
    intro i _ i' _ hii'
    simp only [Function.onFun, Finset.disjoint_left]
    intro k hk1 hk2
    have h1 := (mem_filter.mp hk1).2
    have h2 := (mem_filter.mp hk2).2
    exact hii' (pairAt_injective (h1.symm.trans h2))
  have hcomp_eq : pairWt 0 = pairWt 1 ∧ pairWt 2 = pairWt 3 ∧ pairWt 4 = pairWt 5 := by
    have hff := (hlabel_pairWt (false, false)).symm.trans (hact_wt (false, false))
    have hft := (hlabel_pairWt (false, true)).symm.trans (hact_wt (false, true))
    have htf := (hlabel_pairWt (true, false)).symm.trans (hact_wt (true, false))
    have htt := (hlabel_pairWt (true, true)).symm.trans (hact_wt (true, true))
    have fff : (univ.filter fun idx : Fin 6 => (false, false) ∈ pairAt idx) = {0, 2, 4} := by decide
    have fft : (univ.filter fun idx : Fin 6 => (false, true) ∈ pairAt idx) = {0, 3, 5} := by decide
    have ftf : (univ.filter fun idx : Fin 6 => (true, false) ∈ pairAt idx) = {1, 2, 5} := by decide
    have ftt : (univ.filter fun idx : Fin 6 => (true, true) ∈ pairAt idx) = {1, 3, 4} := by decide
    rw [fff] at hff; rw [fft] at hft; rw [ftf] at htf; rw [ftt] at htt
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, Fin.reduceEq, or_self,
      not_false_eq_true] at hff hft htf htt
    exact ⟨by linarith, by linarith, by linarith⟩
  have hB_ge2 : 2 ≤ B.card := by
    by_contra! hlt
    have hle1 : B.card ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · have hBe : B = ∅ := card_eq_zero.mp h0
      rw [hBe, sum_empty] at hwB
      linarith [hα_pos]
    · obtain ⟨k0, hk0⟩ := card_eq_one.mp h1
      have hk0B : k0 ∈ B := hk0.symm ▸ mem_singleton_self k0
      have hne_compl : (Jof k0)ᶜ.Nonempty := by
        rw [← card_pos, card_compl, card_label, hJof_card k0 hk0B]
        omega
      obtain ⟨j, hj⟩ := hne_compl
      have hj_not : j ∉ Jof k0 := mem_compl.mp hj
      have hempty : B.filter (fun k => j ∈ Jof k) = ∅ := by
        rw [hk0, filter_singleton]; simp [hj_not]
      have hact := hact_wt j
      rw [hempty, sum_empty] at hact
      linarith [hα_pos]
  -- Step 5: Type A Walsh averages `∑_{k ∈ A} w k * ‖walshVec (enc k) q‖^2 = (1 - α) / 3`
  have htypeA_walsh_sq (q : Fin 3) :
      ∑ k ∈ A, w k * ‖walshVec (enc k) q‖ ^ 2 = (1 - α) / 3 := by
    have hpair_eq (i j : Label) (hij : i ≠ j) :
        ∑ k ∈ A, w k * ((1 + ⟪enc k i, enc k j⟫) / 2) = (1 - α) / 3 := by
      have hmij := hoff_eq i j hij
      unfold mixEq at hmij
      rw [← sum_add_sum_compl A] at hmij
      have hA_eq : ∑ k ∈ A, w k * tab k i j = ∑ k ∈ A, w k * ((1 + ⟪enc k i, enc k j⟫) / 2) :=
        sum_congr rfl fun k hk => by
          dsimp only [tab]
          rw [(typeA_table_and_trueScore (hA_spec k hk)).1 i j]
      have hB_eq : ∑ k ∈ B, w k * tab k i j = ((1 - s / 2) / 2) * (α / 2) := by
        rw [← sum_filter_add_sum_filter_not B (fun k => j ∈ Jof k)]
        have hzero : ∑ k ∈ B.filter (fun k => j ∉ Jof k), w k * tab k i j = 0 := by
          refine sum_eq_zero fun k hk => ?_
          dsimp only [tab]
          have hmem := mem_filter.mp hk
          rw [(typeB_walsh_and_table hb (hJof_typeB k hmem.1)).2.2.2.1 j hmem.2 i, mul_zero]
        have hval : ∑ k ∈ B.filter (fun k => j ∈ Jof k), w k * tab k i j =
            ((1 - s / 2) / 2) * ∑ k ∈ B.filter (fun k => j ∈ Jof k), w k := by
          rw [mul_sum]
          refine sum_congr rfl fun k hk => ?_
          dsimp only [tab]
          have hmem := mem_filter.mp hk
          rw [(typeB_walsh_and_table hb (hJof_typeB k hmem.1)).2.2.1 j hmem.2 i hij]
          ring
        rw [hzero, add_zero, hval, hact_wt j]
      -- Algebraic identity: `e - ((1 - s / 2) / 2) * (α / 2) = (1 - α) / 3`
      have halg : e - ((1 - s / 2) / 2) * (α / 2) = (1 - α) / 3 := by
        have hTB_FB : (1 + s * (1 - b / 2)) - b * (3 - 3 * s / 2) = 4 * (1 - b) := by
          linear_combination hb.s_mul_one_add
        have h12e : 12 * e = 4 * (1 - α) + α * (3 - 3 * s / 2) := by
          have hb_pos := hb.pos
          have hlin : (4 - 4 * e) - b * (12 * e) = 4 * (1 - b) := by linarith only [he_poly]
          have hlin2 : (4 - 4 * e) - b * (4 * (1 - α) + α * (3 - 3 * s / 2)) = 4 * (1 - b) := by
            linear_combination hα_eq + α * hTB_FB
          nlinarith only [hb_pos, hlin, hlin2]
        linarith only [h12e]
      linarith only [hmij, hA_eq, hB_eq, halg]
    fin_cases q
    · dsimp only
      have h0 := hpair_eq (false, false) (false, true) (by decide)
      have hrew : ∑ k ∈ A, w k * ((1 + ⟪enc k (false, false), enc k (false, true)⟫) / 2) =
          ∑ k ∈ A, w k * ‖walshVec (enc k) 0‖ ^ 2 := by
        refine sum_congr rfl fun k hk => ?_
        have hA := hA_spec k hk
        rw [(typeA_off_diag_inner hA.1 hA.2.1).1]
        ring
      exact hrew.symm.trans h0
    · dsimp only
      have h1 := hpair_eq (false, false) (true, false) (by decide)
      have hrew : ∑ k ∈ A, w k * ((1 + ⟪enc k (false, false), enc k (true, false)⟫) / 2) =
          ∑ k ∈ A, w k * ‖walshVec (enc k) 1‖ ^ 2 := by
        refine sum_congr rfl fun k hk => ?_
        have hA := hA_spec k hk
        rw [(typeA_off_diag_inner hA.1 hA.2.1).2.1]
        ring
      exact hrew.symm.trans h1
    · dsimp only
      have h2 := hpair_eq (false, false) (true, true) (by decide)
      have hrew : ∑ k ∈ A, w k * ((1 + ⟪enc k (false, false), enc k (true, true)⟫) / 2) =
          ∑ k ∈ A, w k * ‖walshVec (enc k) 2‖ ^ 2 := by
        refine sum_congr rfl fun k hk => ?_
        have hA := hA_spec k hk
        rw [(typeA_off_diag_inner hA.1 hA.2.1).2.2]
        ring
      exact hrew.symm.trans h2
  -- Equality-only seed lower bounds: `4 ≤ m` for `d = 2`, `3 ≤ m` for `3 ≤ d`
  have hm_ge3 : 3 ≤ m := by omega
  have hm_ge4_d2 (hd2 : d = 2) : 4 ≤ m := by
    subst hd2
    suffices 2 ≤ A.card by omega
    by_contra! hlt
    have h1 : A.card = 1 := by omega
    obtain ⟨k0, hk0⟩ := card_eq_one.mp h1
    have hk0A : k0 ∈ A := hk0.symm ▸ mem_singleton_self k0
    obtain ⟨q0, hq0⟩ := typeA_dim2_exists_zero (hA_spec k0 hk0A).1 (hA_spec k0 hk0A).2.1
    have havg := htypeA_walsh_sq q0
    rw [hk0, sum_singleton, hq0, norm_zero, zero_pow (by norm_num), mul_zero] at havg
    linarith [hα_lt1]
  -- Step 6: XOR recovery upper bound `R ≤ rMax` and joint seed lower bounds
  have hxor_q_le (q : Fin 3) :
      (1 / 4 : ℝ) * ∑ i : Label, mixXor w enc xorA xorV q i ≤
        (1 + ∑ k, w k * ‖walshVec (enc k) q‖) / 2 := by
    unfold mixXor
    rw [sum_comm, mul_sum]
    calc
      ∑ k : Fin m, (1 / 4 : ℝ) * ∑ i : Label,
            w k * singleXorCorrect (enc k) (xorA k q) (xorV k q) q i
          = ∑ k : Fin m, w k * ((1 / 4 : ℝ) * ∑ i : Label,
              singleXorCorrect (enc k) (xorA k q) (xorV k q) q i) := by
            refine sum_congr rfl fun k _ => ?_
            rw [← mul_sum]; ring
      _ ≤ ∑ k : Fin m, w k * ((1 + ‖walshVec (enc k) q‖) / 2) :=
            sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
              (single_seed_xor_avg_le (enc k) (xorA k q) (xorV k q) (hxor k q) q) (hw_pos k).le
      _ = (1 + ∑ k : Fin m, w k * ‖walshVec (enc k) q‖) / 2 := by
            simp_rw [mul_div_assoc', mul_add, mul_one]
            rw [← sum_div, sum_add_distrib, hw_sum]
  have hsum_walsh_le :
      ∑ q : Fin 3, ∑ k : Fin m, w k * ‖walshVec (enc k) q‖ ≤
        α * (3 * h) + (1 - α) * Real.sqrt (min d 3 : ℕ) := by
    rw [sum_comm, ← sum_add_sum_compl A]
    have hA_le : ∑ k ∈ A, ∑ q : Fin 3, w k * ‖walshVec (enc k) q‖ ≤
        (1 - α) * Real.sqrt (min d 3 : ℕ) := by
      calc
        ∑ k ∈ A, ∑ q : Fin 3, w k * ‖walshVec (enc k) q‖
            = ∑ k ∈ A, w k * ∑ q : Fin 3, ‖walshVec (enc k) q‖ :=
              sum_congr rfl fun k _ => (mul_sum _ _ _).symm
        _ ≤ ∑ k ∈ A, w k * Real.sqrt (min d 3 : ℕ) :=
              sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
                (typeA_walsh_sum_bound hd (hA_spec k hk).1 (hA_spec k hk).2.1).1 (hw_pos k).le
        _ = (1 - α) * Real.sqrt (min d 3 : ℕ) := by rw [← sum_mul, hwA]
    have hB_eq : ∑ k ∈ B, ∑ q : Fin 3, w k * ‖walshVec (enc k) q‖ = α * (3 * h) := by
      calc
        ∑ k ∈ B, ∑ q : Fin 3, w k * ‖walshVec (enc k) q‖
            = ∑ k ∈ B, w k * ∑ q : Fin 3, ‖walshVec (enc k) q‖ :=
              sum_congr rfl fun k _ => (mul_sum _ _ _).symm
        _ = ∑ k ∈ B, w k * (3 * h) :=
              sum_congr rfl fun k hk => by
                obtain ⟨_, _, _, _, hsumB⟩ := (typeB_walsh_and_table hb (hJof_typeB k hk)).1
                rw [hsumB]
        _ = α * (3 * h) := by rw [← sum_mul, hwB]
    linarith
  have hR_le (R : ℝ) (hR : ∀ q i, R ≤ mixXor w enc xorA xorV q i) : R ≤ rMax := by
    have hq_low (q : Fin 3) : R ≤ (1 / 4 : ℝ) * ∑ i : Label, mixXor w enc xorA xorV q i := by
      have hh := sum_le_sum (s := (univ : Finset Label)) fun i _ => hR q i
      simp only [sum_const, card_univ, card_label, nsmul_eq_mul, Nat.cast_ofNat] at hh
      linarith
    have h3 : 3 * R ≤ ∑ q : Fin 3, (1 + ∑ k, w k * ‖walshVec (enc k) q‖) / 2 := by
      calc
        3 * R = ∑ _q : Fin 3, R := by simp
        _ ≤ ∑ q : Fin 3, (1 / 4 : ℝ) * ∑ i : Label, mixXor w enc xorA xorV q i :=
              sum_le_sum fun q _ => hq_low q
        _ ≤ ∑ q : Fin 3, (1 + ∑ k, w k * ‖walshVec (enc k) q‖) / 2 :=
              sum_le_sum fun q _ => hxor_q_le q
    rw [← sum_div, sum_add_distrib] at h3
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_ofNat] at h3
    dsimp only [rMax]
    linarith only [h3, hsum_walsh_le]
  refine ⟨hm_ge4_d2, fun _ => hm_ge3, hR_le, fun hRmax => ?_⟩
  -- Step 7: Joint optimality `R = rMax` forces `9 ≤ m` (`d = 2`) and `7 ≤ m` (`3 ≤ d`)
  have hq_each_eq (q : Fin 3) :
      ∑ k : Fin m, w k * ‖walshVec (enc k) q‖ =
        α * h + (1 - α) * Real.sqrt (min d 3 : ℕ) / 3 := by
    have hq_ge (q' : Fin 3) :
        α * h + (1 - α) * Real.sqrt (min d 3 : ℕ) / 3 ≤
          ∑ k : Fin m, w k * ‖walshVec (enc k) q'‖ := by
      have h1 : rMax ≤ (1 / 4 : ℝ) * ∑ i : Label, mixXor w enc xorA xorV q' i := by
        have hh := sum_le_sum (s := (univ : Finset Label)) fun i _ => hRmax q' i
        simp only [sum_const, card_univ, card_label, nsmul_eq_mul, Nat.cast_ofNat] at hh
        linarith only [hh]
      have hq := hxor_q_le q'
      dsimp only [rMax] at h1
      linarith only [h1, hq]
    have hsum_ge : ∑ _q' : Fin 3, (α * h + (1 - α) * Real.sqrt (min d 3 : ℕ) / 3) =
        ∑ q' : Fin 3, ∑ k : Fin m, w k * ‖walshVec (enc k) q'‖ := by
      have hle := sum_le_sum (s := (univ : Finset (Fin 3))) fun q' _ => hq_ge q'
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hle ⊢
      linarith [hsum_walsh_le]
    exact ((sum_eq_sum_iff_of_le (fun q' _ => hq_ge q')).mp hsum_ge q (mem_univ q)).symm
  have hA_each_sat (k : Fin m) (hk : k ∈ A) :
      ∑ q : Fin 3, ‖walshVec (enc k) q‖ = Real.sqrt (min d 3 : ℕ) := by
    have htot : ∑ q : Fin 3, ∑ j : Fin m, w j * ‖walshVec (enc j) q‖ =
        α * (3 * h) + (1 - α) * Real.sqrt (min d 3 : ℕ) := by
      simp_rw [hq_each_eq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      ring
    rw [sum_comm, ← sum_add_sum_compl A] at htot
    have hB_eq : ∑ j ∈ B, ∑ q : Fin 3, w j * ‖walshVec (enc j) q‖ = α * (3 * h) := by
      calc
        ∑ j ∈ B, ∑ q : Fin 3, w j * ‖walshVec (enc j) q‖
            = ∑ j ∈ B, w j * ∑ q : Fin 3, ‖walshVec (enc j) q‖ :=
              sum_congr rfl fun j _ => (mul_sum _ _ _).symm
        _ = ∑ j ∈ B, w j * (3 * h) :=
              sum_congr rfl fun j hj => by
                obtain ⟨_, _, _, _, hsumB⟩ := (typeB_walsh_and_table hb (hJof_typeB j hj)).1
                rw [hsumB]
        _ = α * (3 * h) := by rw [← sum_mul, hwB]
    have hA_sum : ∑ j ∈ A, w j * ∑ q : Fin 3, ‖walshVec (enc j) q‖ =
        ∑ j ∈ A, w j * Real.sqrt (min d 3 : ℕ) := by
      rw [← sum_mul, hwA]
      have hrew : ∑ j ∈ A, w j * ∑ q : Fin 3, ‖walshVec (enc j) q‖ =
          ∑ j ∈ A, ∑ q : Fin 3, w j * ‖walshVec (enc j) q‖ :=
        sum_congr rfl fun j _ => mul_sum _ _ _
      linarith
    have hkeq := (sum_eq_sum_iff_of_le (fun j hj => mul_le_mul_of_nonneg_left
      (typeA_walsh_sum_bound hd (hA_spec j hj).1 (hA_spec j hj).2.1).1 (hw_pos j).le)).mp hA_sum k hk
    exact mul_left_cancel₀ (hw_pos k).ne' hkeq
  -- Helper: from constant Type A linear sum across `q`, prove `6 ≤ B.card`!
  have hB_ge6_of_constA
      (hA_const : ∀ q : Fin 3, ∑ k ∈ A, w k * ‖walshVec (enc k) q‖ =
        (1 - α) * Real.sqrt (min d 3 : ℕ) / 3) : 6 ≤ B.card := by
    have hB_const (q : Fin 3) : ∑ k ∈ B, w k * ‖walshVec (enc k) q‖ = α * h := by
      have htot := hq_each_eq q
      rw [← sum_add_sum_compl A] at htot
      linarith [hA_const q]
    have hB_pf_wt (q : Fin 3) : ∑ k ∈ B.filter (fun k => setFunc (Jof k) = q), w k = α / 3 := by
      have hval := hB_const q
      rw [← sum_filter_add_sum_filter_not B (fun k => setFunc (Jof k) = q)] at hval
      have hmatch : ∑ k ∈ B.filter (fun k => setFunc (Jof k) = q), w k * ‖walshVec (enc k) q‖ =
          ((3 - b) / 4) * ∑ k ∈ B.filter (fun k => setFunc (Jof k) = q), w k := by
        rw [mul_sum]
        refine sum_congr rfl fun k hk => ?_
        have hmem := mem_filter.mp hk
        obtain ⟨q0, hpf, hq0_norm, _, _⟩ := (typeB_walsh_and_table hb (hJof_typeB k hmem.1)).1
        obtain ⟨a0, a1, hne, hJeq⟩ := Finset.card_eq_two.mp (hJof_card k hmem.1)
        have hq0_eq : q0 = q := by
          have hp1 := hpf a0 (hJeq ▸ by simp) a1 (hJeq ▸ by simp) hne
          rw [← hmem.2, setFunc_eq_pairFunc hne hJeq, hp1]
        rw [← hq0_eq, hq0_norm]; ring
      have hother : ∑ k ∈ B.filter (fun k => setFunc (Jof k) ≠ q), w k * ‖walshVec (enc k) q‖ =
          (s * t / 4) * ∑ k ∈ B.filter (fun k => setFunc (Jof k) ≠ q), w k := by
        rw [mul_sum]
        refine sum_congr rfl fun k hk => ?_
        have hmem := mem_filter.mp hk
        obtain ⟨q0, hpf, _, hq_other, _⟩ := (typeB_walsh_and_table hb (hJof_typeB k hmem.1)).1
        obtain ⟨a0, a1, hne, hJeq⟩ := Finset.card_eq_two.mp (hJof_card k hmem.1)
        have hq0_ne : q ≠ q0 := by
          have hp1 := hpf a0 (hJeq ▸ by simp) a1 (hJeq ▸ by simp) hne
          intro heq
          apply hmem.2
          rw [setFunc_eq_pairFunc hne hJeq, hp1, ← heq]
        rw [hq_other q hq0_ne]; ring
      have hsum_split : ∑ k ∈ B.filter (fun k => setFunc (Jof k) = q), w k +
          ∑ k ∈ B.filter (fun k => setFunc (Jof k) ≠ q), w k = α := by
        rw [sum_filter_add_sum_filter_not, hwB]
      have hdiff_pos : 0 < (3 - b) / 4 - s * t / 4 := sub_pos.mpr hb.walshB_strict
      have hlin : ((3 - b) / 4 - s * t / 4) *
            ∑ k ∈ B.filter (fun k => setFunc (Jof k) = q), w k =
          ((3 - b) / 4 - s * t / 4) * (α / 3) := by
        dsimp only [h] at hval
        linear_combination hval - hmatch - hother - (s * t / 4) * hsum_split
      exact mul_left_cancel₀ hdiff_pos.ne' hlin
    -- All 6 pair weights equal `α / 6 > 0`
    have hpair_pos (idx : Fin 6) : 0 < pairWt idx := by
      have hW (q : Fin 3) (i0 i1 : Fin 6)
          (hset : ∀ J : Finset Label, J.card = 2 → (setFunc J = q ↔ J = pairAt i0 ∨ J = pairAt i1))
          (hne : i0 ≠ i1) :
          pairWt i0 + pairWt i1 = α / 3 := by
        have hfilt : B.filter (fun k => setFunc (Jof k) = q) =
            B.filter (fun k => Jof k = pairAt i0) ∪ B.filter (fun k => Jof k = pairAt i1) := by
          ext k
          simp only [mem_filter, mem_union]
          constructor
          · rintro ⟨hkB, hq⟩
            rcases (hset (Jof k) (hJof_card k hkB)).mp hq with h0 | h1
            · exact Or.inl ⟨hkB, h0⟩
            · exact Or.inr ⟨hkB, h1⟩
          · rintro (⟨hkB, h0⟩ | ⟨hkB, h1⟩)
            · exact ⟨hkB, (hset (Jof k) (hJof_card k hkB)).mpr (Or.inl h0)⟩
            · exact ⟨hkB, (hset (Jof k) (hJof_card k hkB)).mpr (Or.inr h1)⟩
        have hdisj : Disjoint (B.filter (fun k => Jof k = pairAt i0))
            (B.filter (fun k => Jof k = pairAt i1)) := by
          rw [Finset.disjoint_left]
          intro k hk0 hk1
          exact hne (pairAt_injective ((mem_filter.mp hk0).2.symm.trans (mem_filter.mp hk1).2))
        have := hB_pf_wt q
        rw [hfilt, sum_union hdisj] at this
        exact this
      have h01 : pairWt 0 + pairWt 1 = α / 3 := by
        refine hW 0 0 1 (fun J hJc => ?_) (by decide)
        obtain ⟨j, rfl⟩ := mem_pairAt_cases J hJc
        fin_cases j <;> (dsimp only; decide)
      have h23 : pairWt 2 + pairWt 3 = α / 3 := by
        refine hW 1 2 3 (fun J hJc => ?_) (by decide)
        obtain ⟨j, rfl⟩ := mem_pairAt_cases J hJc
        fin_cases j <;> (dsimp only; decide)
      have h45 : pairWt 4 + pairWt 5 = α / 3 := by
        refine hW 2 4 5 (fun J hJc => ?_) (by decide)
        obtain ⟨j, rfl⟩ := mem_pairAt_cases J hJc
        fin_cases j <;> (dsimp only; decide)
      have hidx6 : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 := by
        fin_cases idx <;> decide
      rcases hidx6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        linarith only [h01, h23, h45, hcomp_eq.1, hcomp_eq.2.1, hcomp_eq.2.2, hα_pos]
    -- Each of the 6 fibers is nonempty and pairwise disjoint inside `B` -> `6 ≤ B.card`
    have hnonempty (idx : Fin 6) : (B.filter (fun k => Jof k = pairAt idx)).Nonempty := by
      by_contra! hempty
      have hp := hpair_pos idx
      unfold pairWt at hp
      rw [hempty, sum_empty] at hp
      linarith
    let pick (idx : Fin 6) : Fin m := (hnonempty idx).choose
    have hpick_mem (idx : Fin 6) : pick idx ∈ B := (mem_filter.mp (hnonempty idx).choose_spec).1
    have hpick_J (idx : Fin 6) : Jof (pick idx) = pairAt idx :=
      (mem_filter.mp (hnonempty idx).choose_spec).2
    have hpick_inj : Function.Injective pick := by
      intro i j hij
      apply pairAt_injective
      rw [← hpick_J i, ← hpick_J j, hij]
    have hsub : Finset.image pick univ ⊆ B := by
      intro k hk
      rcases mem_image.mp hk with ⟨idx, _, rfl⟩
      exact hpick_mem idx
    have hcard := card_le_card hsub
    rw [card_image_of_injective _ hpick_inj, card_univ, Fintype.card_fin] at hcard
    exact hcard
  -- Finish both branches `d = 2` (`9 ≤ m`) and `3 ≤ d` (`7 ≤ m`)!
  constructor
  · intro hd2
    subst hd2
    have hA_slot (k : Fin m) (hk : k ∈ A) :
        ∃ q0 : Fin 3, ‖walshVec (enc k) q0‖ = 0 ∧
          ∀ q : Fin 3, q ≠ q0 → ‖walshVec (enc k) q‖ ^ 2 = 1 / 2 := by
      have hsat := hA_each_sat k hk
      have hmin2 : ((min 2 3 : ℕ) : ℝ) = 2 := by norm_num
      rw [hmin2] at hsat
      exact (typeA_walsh_sum_bound (le_refl 2) (hA_spec k hk).1 (hA_spec k hk).2.1).2 rfl hsat
    let zof (k : Fin m) : Fin 3 := if hk : k ∈ A then (hA_slot k hk).choose else 0
    have hz_zero (k : Fin m) (hk : k ∈ A) : ‖walshVec (enc k) (zof k)‖ = 0 := by
      simp only [zof, hk, ↓reduceDIte]
      exact (hA_slot k hk).choose_spec.1
    have hz_other_sq (k : Fin m) (hk : k ∈ A) (q : Fin 3) (hq : q ≠ zof k) :
        ‖walshVec (enc k) q‖ ^ 2 = 1 / 2 := by
      simp only [zof, hk, ↓reduceDIte] at hq ⊢
      exact (hA_slot k hk).choose_spec.2 q hq
    have hz_other_norm (k : Fin m) (hk : k ∈ A) (q : Fin 3) (hq : q ≠ zof k) :
        ‖walshVec (enc k) q‖ = Real.sqrt 2 / 2 := by
      have hsq := hz_other_sq k hk q hq
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hn0 : 0 ≤ ‖walshVec (enc k) q‖ := norm_nonneg _
      nlinarith only [hsq, h2, hn0, Real.sqrt_nonneg 2]
    let U (q : Fin 3) : ℝ := ∑ k ∈ A.filter (fun k => zof k = q), w k
    have hU_eq (q : Fin 3) : U q = (1 - α) / 3 := by
      have hsq := htypeA_walsh_sq q
      rw [← sum_filter_add_sum_filter_not A (fun k => zof k = q)] at hsq
      have hzero : ∑ k ∈ A.filter (fun k => zof k = q), w k * ‖walshVec (enc k) q‖ ^ 2 = 0 := by
        refine sum_eq_zero fun k hk => ?_
        have hmem := mem_filter.mp hk
        rw [← hmem.2, hz_zero k hmem.1, zero_pow (by norm_num), mul_zero]
      have hhalf : ∑ k ∈ A.filter (fun k => zof k ≠ q), w k * ‖walshVec (enc k) q‖ ^ 2 =
          (1 / 2 : ℝ) * ∑ k ∈ A.filter (fun k => zof k ≠ q), w k := by
        rw [mul_sum]
        refine sum_congr rfl fun k hk => ?_
        have hmem := mem_filter.mp hk
        rw [hz_other_sq k hmem.1 q hmem.2.symm]; ring
      have hsplit : U q + ∑ k ∈ A.filter (fun k => zof k ≠ q), w k = 1 - α := by
        unfold U
        rw [sum_filter_add_sum_filter_not, hwA]
      linarith
    have hA_ge3 : 3 ≤ A.card := by
      have hne (q : Fin 3) : (A.filter (fun k => zof k = q)).Nonempty := by
        by_contra! hempty
        have hu := hU_eq q
        unfold U at hu
        rw [hempty, sum_empty] at hu
        linarith [hα_lt1]
      let pick (q : Fin 3) : Fin m := (hne q).choose
      have hp_mem (q : Fin 3) : pick q ∈ A := (mem_filter.mp (hne q).choose_spec).1
      have hp_z (q : Fin 3) : zof (pick q) = q := (mem_filter.mp (hne q).choose_spec).2
      have hp_inj : Function.Injective pick := fun q1 q2 h => by rw [← hp_z q1, ← hp_z q2, h]
      have hsub : Finset.image pick univ ⊆ A := by
        intro k hk; rcases mem_image.mp hk with ⟨q, _, rfl⟩; exact hp_mem q
      have hc := card_le_card hsub
      rw [card_image_of_injective _ hp_inj, card_univ, Fintype.card_fin] at hc
      exact hc
    have hA_const (q : Fin 3) :
        ∑ k ∈ A, w k * ‖walshVec (enc k) q‖ = (1 - α) * Real.sqrt (min 2 3 : ℕ) / 3 := by
      have hmin2 : ((min 2 3 : ℕ) : ℝ) = 2 := by norm_num
      rw [hmin2, ← sum_filter_add_sum_filter_not A (fun k => zof k = q)]
      have hzero : ∑ k ∈ A.filter (fun k => zof k = q), w k * ‖walshVec (enc k) q‖ = 0 := by
        refine sum_eq_zero fun k hk => ?_
        have hmem := mem_filter.mp hk
        rw [← hmem.2, hz_zero k hmem.1, mul_zero]
      have hval : ∑ k ∈ A.filter (fun k => zof k ≠ q), w k * ‖walshVec (enc k) q‖ =
          (Real.sqrt 2 / 2) * ∑ k ∈ A.filter (fun k => zof k ≠ q), w k := by
        rw [mul_sum]
        refine sum_congr rfl fun k hk => ?_
        have hmem := mem_filter.mp hk
        rw [hz_other_norm k hmem.1 q hmem.2.symm]; ring
      have hsplit : U q + ∑ k ∈ A.filter (fun k => zof k ≠ q), w k = 1 - α := by
        unfold U
        rw [sum_filter_add_sum_filter_not, hwA]
      rw [hzero, zero_add, hval, show ∑ k ∈ A.filter (fun k => zof k ≠ q), w k = 1 - α - U q by linarith,
        hU_eq q]
      ring
    have hB_ge6 := hB_ge6_of_constA hA_const
    omega
  · intro hd3
    have hmin3 : ((min d 3 : ℕ) : ℝ) = 3 := by
      have : min d 3 = 3 := Nat.min_eq_right hd3
      simp [this]
    have hA_each_eq (k : Fin m) (hk : k ∈ A) (q : Fin 3) :
        ‖walshVec (enc k) q‖ = Real.sqrt 3 / 3 := by
      have hsat := hA_each_sat k hk
      rw [hmin3, Fin.sum_univ_three] at hsat
      have hpars := (typeA_walsh_orth_and_parseval (hA_spec k hk).1 (hA_spec k hk).2.1).2
      rw [Fin.sum_univ_three] at hpars
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have h0 : (‖walshVec (enc k) 0‖ - ‖walshVec (enc k) 1‖) ^ 2 +
          (‖walshVec (enc k) 0‖ - ‖walshVec (enc k) 2‖) ^ 2 +
          (‖walshVec (enc k) 1‖ - ‖walshVec (enc k) 2‖) ^ 2 = 0 := by
        linear_combination 3 * hpars -
          (‖walshVec (enc k) 0‖ + ‖walshVec (enc k) 1‖ + ‖walshVec (enc k) 2‖ + Real.sqrt 3) * hsat - h3
      have heq01 : ‖walshVec (enc k) 0‖ = ‖walshVec (enc k) 1‖ := by
        nlinarith only [h0, sq_nonneg (‖walshVec (enc k) 0‖ - ‖walshVec (enc k) 1‖),
          sq_nonneg (‖walshVec (enc k) 0‖ - ‖walshVec (enc k) 2‖),
          sq_nonneg (‖walshVec (enc k) 1‖ - ‖walshVec (enc k) 2‖)]
      have heq02 : ‖walshVec (enc k) 0‖ = ‖walshVec (enc k) 2‖ := by
        nlinarith only [h0, sq_nonneg (‖walshVec (enc k) 0‖ - ‖walshVec (enc k) 1‖),
          sq_nonneg (‖walshVec (enc k) 0‖ - ‖walshVec (enc k) 2‖),
          sq_nonneg (‖walshVec (enc k) 1‖ - ‖walshVec (enc k) 2‖)]
      have hq3 : q = 0 ∨ q = 1 ∨ q = 2 := by fin_cases q <;> decide
      rcases hq3 with rfl | rfl | rfl <;> linarith only [hsat, heq01, heq02]
    have hA_const (q : Fin 3) :
        ∑ k ∈ A, w k * ‖walshVec (enc k) q‖ = (1 - α) * Real.sqrt (min d 3 : ℕ) / 3 := by
      rw [hmin3]
      calc
        ∑ k ∈ A, w k * ‖walshVec (enc k) q‖ = ∑ k ∈ A, w k * (Real.sqrt 3 / 3) :=
          sum_congr rfl fun k hk => by rw [hA_each_eq k hk q]
        _ = (1 - α) * Real.sqrt 3 / 3 := by rw [← sum_mul, hwA]; ring
    have hB_ge6 := hB_ge6_of_constA hA_const
    omega

end
end JointEqualityXor.Internal
