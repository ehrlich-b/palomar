module

/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache License, Version 2.0, as described in the file LICENSE.
Authors: Bryan Ehrlich
-/

public import JointEqualityXor.Rigidity

/-!
# Explicit optimal constructions attaining the equality and XOR frontiers

Constructs the four exact optimal protocols matching all four lower bounds:
1. 3-seed equality-optimal protocol for `d ≥ 3` (2 complementary Type B seeds + 1 tetrahedron).
2. 4-seed equality-optimal protocol for `d = 2` (2 complementary Type B seeds + 1 line + 1 square).
3. 7-seed jointly optimal protocol for `d ≥ 3` (all 6 Type B pairs + 1 tetrahedron).
4. 9-seed jointly optimal protocol for `d = 2` (all 6 Type B pairs + all 3 centered squares).
-/

@[expose] public section

namespace JointEqualityXor.Internal

open Finset
open scoped BigOperators RealInnerProductSpace

noncomputable section

/-! ## 1. Standard 2D and 3D coordinate embeddings into `Space d` -/

/-- Embedding of `ℝ²` into the first two coordinates of `Space d` (`2 ≤ d`). -/
def embed2 {d : ℕ} (hd : 2 ≤ d) (x y : ℝ) : Space d :=
  EuclideanSpace.single ⟨0, by omega⟩ x + EuclideanSpace.single ⟨1, by omega⟩ y

/-- Embedding of `ℝ³` into the first three coordinates of `Space d` (`3 ≤ d`). -/
def embed3 {d : ℕ} (hd : 3 ≤ d) (x y z : ℝ) : Space d :=
  EuclideanSpace.single ⟨0, by omega⟩ x +
  EuclideanSpace.single ⟨1, by omega⟩ y +
  EuclideanSpace.single ⟨2, by omega⟩ z

lemma embed2_inner {d : ℕ} (hd : 2 ≤ d) (x y z w : ℝ) :
    ⟪embed2 hd x y, embed2 hd z w⟫ = x * z + y * w := by
  have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp
  simp [embed2, inner_add_left, inner_add_right, EuclideanSpace.inner_single_left, h01, h01.symm]

lemma embed2_norm_sq {d : ℕ} (hd : 2 ≤ d) (x y : ℝ) :
    ‖embed2 hd x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, embed2_inner]
  ring

lemma embed2_norm_le {d : ℕ} (hd : 2 ≤ d) {x y r : ℝ} (hr : 0 ≤ r) (h : x ^ 2 + y ^ 2 ≤ r ^ 2) :
    ‖embed2 hd x y‖ ≤ r := by
  have hsq : ‖embed2 hd x y‖ ^ 2 ≤ r ^ 2 := by rw [embed2_norm_sq]; exact h
  exact le_of_sq_le_sq hsq hr

lemma embed3_inner {d : ℕ} (hd : 3 ≤ d) (x y z x' y' z' : ℝ) :
    ⟪embed3 hd x y z, embed3 hd x' y' z'⟫ = x * x' + y * y' + z * z' := by
  have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp
  have h02 : (⟨0, by omega⟩ : Fin d) ≠ ⟨2, by omega⟩ := by simp
  have h12 : (⟨1, by omega⟩ : Fin d) ≠ ⟨2, by omega⟩ := by simp
  simp [embed3, inner_add_left, inner_add_right, EuclideanSpace.inner_single_left,
    h01, h01.symm, h02, h02.symm, h12, h12.symm]

lemma embed3_norm_sq {d : ℕ} (hd : 3 ≤ d) (x y z : ℝ) :
    ‖embed3 hd x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, embed3_inner]
  ring

lemma embed3_norm_le {d : ℕ} (hd : 3 ≤ d) {x y z r : ℝ} (hr : 0 ≤ r)
    (h : x ^ 2 + y ^ 2 + z ^ 2 ≤ r ^ 2) :
    ‖embed3 hd x y z‖ ≤ r := by
  have hsq : ‖embed3 hd x y z‖ ^ 2 ≤ r ^ 2 := by rw [embed3_norm_sq]; exact h
  exact le_of_sq_le_sq hsq hr

/-! ## 2. Explicit Type B seed for any ordered active pair `(a0, a1)` -/

/-- The 6 ordered active pairs `(a0, a1)` covering all 6 two-element subsets of `Label`. -/
def activePair (idx : Fin 6) : Label × Label :=
  match idx.val with
  | 0 => ((false, false), (false, true))
  | 1 => ((true, false), (true, true))
  | 2 => ((false, false), (true, false))
  | 3 => ((false, true), (true, true))
  | 4 => ((false, false), (true, true))
  | _ => ((false, true), (true, false))

lemma activePair_ne (idx : Fin 6) : (activePair idx).1 ≠ (activePair idx).2 := by
  fin_cases idx <;> decide

/-- Type B state encoding for active pair `(a0, a1)` inside `Space d` (`2 ≤ d`). -/
def typeBEnc {d : ℕ} (hd : 2 ≤ d) (b : ℝ) (a0 a1 : Label) (i : Label) : Space d :=
  let s := Real.sqrt (1 + b)
  let t := Real.sqrt (3 - b)
  if i = a0 then embed2 hd ((1 - b) / 2) (s * t / 2)
  else if i = a1 then embed2 hd ((1 - b) / 2) (-(s * t / 2))
  else embed2 hd (-1) 0

/-- Type B equality effect bias for active pair `(a0, a1)`. -/
def typeBEqA (a0 a1 : Label) (j : Label) : ℝ :=
  if j = a0 ∨ j = a1 then 1 / 2 else 0

/-- Type B equality effect vector for active pair `(a0, a1)`. -/
def typeBEqV {d : ℕ} (hd : 2 ≤ d) (b : ℝ) (a0 a1 : Label) (j : Label) : Space d :=
  let s := Real.sqrt (1 + b)
  let t := Real.sqrt (3 - b)
  if j = a0 then embed2 hd (s / 4) (t / 4)
  else if j = a1 then embed2 hd (s / 4) (-(t / 4))
  else 0

/-- Type B XOR decoder bias (always `1/2`). -/
def typeBXorA (_ : Fin 3) : ℝ := 1 / 2

/-- Type B XOR decoder vector for active pair `(a0, a1)`. -/
def typeBXorV {d : ℕ} (hd : 2 ≤ d) (a0 a1 : Label) (q : Fin 3) : Space d :=
  if q = pairFunc a0 a1 then embed2 hd (walshSign q a0 / 2) 0
  else embed2 hd 0 (walshSign q a0 / 2)

lemma typeBEnc_norm {d : ℕ} (hd : 2 ≤ d) {b : ℝ} (hb : RootSpec b) (a0 a1 i : Label) :
    ‖typeBEnc hd b a0 a1 i‖ ≤ 1 := by
  have hs := hb.s_sq
  have ht := hb.t_sq
  unfold typeBEnc
  split_ifs
  · refine embed2_norm_le hd (by norm_num) ?_
    have hmul : (Real.sqrt (1 + b) * Real.sqrt (3 - b) / 2) ^ 2 = (1 + b) * (3 - b) / 4 := by
      rw [div_pow, mul_pow, hs, ht]; norm_num
    nlinarith [hmul]
  · refine embed2_norm_le hd (by norm_num) ?_
    have hmul : (-(Real.sqrt (1 + b) * Real.sqrt (3 - b) / 2)) ^ 2 = (1 + b) * (3 - b) / 4 := by
      rw [neg_sq, div_pow, mul_pow, hs, ht]; norm_num
    nlinarith [hmul]
  · refine embed2_norm_le hd (by norm_num) (by norm_num)

lemma typeBEq_valid {d : ℕ} (hd : 2 ≤ d) {b : ℝ} (hb : RootSpec b) (a0 a1 j : Label) :
    ‖typeBEqV hd b a0 a1 j‖ ≤ typeBEqA a0 a1 j ∧
    ‖typeBEqV hd b a0 a1 j‖ ≤ 1 - typeBEqA a0 a1 j := by
  have hs := hb.s_sq
  have ht := hb.t_sq
  unfold typeBEqV typeBEqA
  by_cases h0 : j = a0
  · simp only [h0, true_or, ite_true]
    have hle : ‖embed2 hd (Real.sqrt (1 + b) / 4) (Real.sqrt (3 - b) / 4)‖ ≤ 1 / 2 := by
      refine embed2_norm_le hd (by norm_num) ?_
      rw [div_pow, div_pow, hs, ht]; ring_nf; norm_num
    exact ⟨hle, by linarith⟩
  · by_cases h1 : j = a1
    · simp only [h0, false_or, ite_false]
      simp only [h1, ite_true]
      have hle : ‖embed2 hd (Real.sqrt (1 + b) / 4) (-(Real.sqrt (3 - b) / 4))‖ ≤ 1 / 2 := by
        refine embed2_norm_le hd (by norm_num) ?_
        rw [div_pow, neg_sq, div_pow, hs, ht]; ring_nf; norm_num
      exact ⟨hle, by linarith⟩
    · simp [h0, h1]

lemma typeBXor_valid {d : ℕ} (hd : 2 ≤ d) (a0 a1 : Label) (q : Fin 3) :
    ‖typeBXorV hd a0 a1 q‖ ≤ typeBXorA q ∧ ‖typeBXorV hd a0 a1 q‖ ≤ 1 - typeBXorA q := by
  have hsq : (walshSign q a0 / 2) ^ 2 = 1 / 4 := by
    unfold walshSign; cases xorTarget q a0 <;> norm_num
  unfold typeBXorV typeBXorA
  split_ifs
  · have hle : ‖embed2 hd (walshSign q a0 / 2) 0‖ ≤ 1 / 2 :=
      embed2_norm_le hd (by norm_num) (by linarith)
    exact ⟨hle, by linarith⟩
  · have hle : ‖embed2 hd 0 (walshSign q a0 / 2)‖ ≤ 1 / 2 :=
      embed2_norm_le hd (by norm_num) (by linarith)
    exact ⟨hle, by linarith⟩

lemma typeB_seedTable_eval {d : ℕ} (hd : 2 ≤ d) {b : ℝ} (hb : RootSpec b)
    (a0 a1 : Label) (hne : a0 ≠ a1) (i j : Label) :
    let s := Real.sqrt (1 + b)
    seedTable (typeBEnc hd b a0 a1) (typeBEqA a0 a1) (typeBEqV hd b a0 a1) i j =
      if j = a0 ∨ j = a1 then
        (if i = j then (1 + s * (1 - b / 2)) / 2 else (1 - s / 2) / 2)
      else 0 := by
  intro s
  have ht2 : Real.sqrt (3 - b) ^ 2 = 3 - b := hb.t_sq
  unfold seedTable typeBEnc typeBEqA typeBEqV
  by_cases hj0 : j = a0
  · subst hj0
    simp only [true_or, ite_true]
    by_cases hi0 : i = j
    · subst hi0
      simp only [ite_true, embed2_inner]
      linear_combination (s / 8) * ht2
    · by_cases hi1 : i = a1
      · subst hi1
        simp only [hi0, ite_false, ite_true, embed2_inner]
        linear_combination -(s / 8) * ht2
      · simp only [hi0, hi1, ite_false, embed2_inner]
        ring
  · by_cases hj1 : j = a1
    · subst hj1
      simp only [hj0, false_or, ite_false, ite_true]
      by_cases hi0 : i = a0
      · subst hi0
        simp only [ite_true, embed2_inner]
        have hne' : i ≠ j := fun h => hj0 h.symm
        simp only [hne', ite_false]
        linear_combination -(s / 8) * ht2
      · by_cases hi1 : i = j
        · subst hi1
          simp only [hi0, ite_false, ite_true, embed2_inner]
          linear_combination (s / 8) * ht2
        · simp only [hi0, hi1, ite_false, embed2_inner]
          ring
    · simp [hj0, hj1]

lemma typeB_xorCorrect_eval {d : ℕ} (hd : 2 ≤ d) {b : ℝ} (_hb : RootSpec b)
    (a0 a1 : Label) (hne : a0 ≠ a1) (q : Fin 3) (i : Label) :
    let s := Real.sqrt (1 + b)
    let t := Real.sqrt (3 - b)
    singleXorCorrect (typeBEnc hd b a0 a1) (typeBXorA q) (typeBXorV hd a0 a1 q) q i =
      if q = pairFunc a0 a1 then
        (if i = a0 ∨ i = a1 then 1 / 2 + (1 - b) / 4 else 1)
      else
        (if i = a0 ∨ i = a1 then 1 / 2 + s * t / 4 else 1 / 2) := by
  intro s t
  have hrew : singleXorCorrect (typeBEnc hd b a0 a1) (typeBXorA q) (typeBXorV hd a0 a1 q) q i =
      1 / 2 + walshSign q i * ⟪typeBXorV hd a0 a1 q, typeBEnc hd b a0 a1 i⟫ := by
    unfold singleXorCorrect typeBXorA walshSign
    cases xorTarget q i
    · simp; ring
    · simp
  rw [hrew]
  have hp := pairFunc_signs a0 a1 hne
  have hsq_sign (x : Label) : walshSign q x * walshSign q x = 1 := by
    unfold walshSign; cases xorTarget q x <;> norm_num
  by_cases hq : q = pairFunc a0 a1
  · subst hq
    obtain ⟨σ, hσ, hs0, hs1, hsout⟩ := hp.1
    have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    simp only [ite_true, typeBXorV, typeBEnc]
    by_cases hi0 : i = a0
    · subst hi0
      simp only [ite_true, true_or, embed2_inner, hs0]
      linear_combination ((1 - b) / 4) * hσ2
    · by_cases hi1 : i = a1
      · subst hi1
        simp only [hi0, ite_false, ite_true, false_or, embed2_inner, hs0, hs1]
        linear_combination ((1 - b) / 4) * hσ2
      · have hnot : i ∉ ({a0, a1} : Finset Label) := by simp [hi0, hi1]
        simp only [hi0, hi1, ite_false, or_self, embed2_inner, hs0, hsout i hnot]
        linear_combination (1 / 2 : ℝ) * hσ2
  · obtain ⟨hpair0, _⟩ := hp.2 q hq
    have hs1 : walshSign q a1 = -walshSign q a0 := by linarith
    simp only [hq, ite_false, typeBXorV, typeBEnc]
    by_cases hi0 : i = a0
    · subst hi0
      simp only [ite_true, true_or, embed2_inner]
      linear_combination (s * t / 4) * hsq_sign i
    · by_cases hi1 : i = a1
      · subst hi1
        simp only [hi0, ite_false, ite_true, false_or, embed2_inner, hs1]
        linear_combination (s * t / 4) * hsq_sign a0
      · simp only [hi0, hi1, ite_false, or_self, embed2_inner]
        ring

/-! ## 3. Shared algebraic identities connecting `α, e, T_B, F_B` -/

private lemma alpha_eq_identities {b : ℝ} (hb : RootSpec b) :
    let s := Real.sqrt (1 + b)
    let e := b / (1 + 3 * b)
    let α := 4 * e / (3 - s * (1 - b / 2))
    (α / 2) * ((1 + s * (1 - b / 2)) / 2) + (1 - α) = 1 - e ∧
    (α / 2) * ((1 - s / 2) / 2) + (1 - α) / 3 = e := by
  intro s e α
  have hden1 : 0 < 1 + 3 * b := by linarith [hb.pos]
  have hden2 : 0 < 3 - s * (1 - b / 2) := hb.four_sub_TB_pos
  have hα : α * (3 - s * (1 - b / 2)) = 4 * e := div_mul_cancel₀ _ hden2.ne'
  have he_poly : 4 - (4 + 12 * b) * e = 4 * (1 - b) := by
    have hdiv : (1 + 3 * b) * (b / (1 + 3 * b)) = b := mul_div_cancel₀ b hden1.ne'
    dsimp only [e]
    linear_combination -4 * hdiv
  have hTB_FB : (1 + s * (1 - b / 2)) - b * (3 - 3 * s / 2) = 4 * (1 - b) := by
    linear_combination hb.s_mul_one_add
  have h12e : 12 * e = 4 * (1 - α) + α * (3 - 3 * s / 2) := by
    have hb_pos := hb.pos
    have hlin : (4 - 4 * e) - b * (12 * e) = 4 * (1 - b) := by linarith only [he_poly]
    have hlin2 : (4 - 4 * e) - b * (4 * (1 - α) + α * (3 - 3 * s / 2)) = 4 * (1 - b) := by
      linear_combination hα + α * hTB_FB
    nlinarith only [hb_pos, hlin, hlin2]
  exact ⟨by linarith only [hα], by linarith only [h12e]⟩

/-! ## 4. Explicit Type A seeds: Tetrahedron (`3 ≤ d`), Line & Squares (`2 ≤ d`) -/

/-- Regular tetrahedron encoding in `Space d` (`3 ≤ d`). -/
def tetEnc {d : ℕ} (hd : 3 ≤ d) (i : Label) : Space d :=
  embed3 hd (walshSign 0 i / Real.sqrt 3) (walshSign 1 i / Real.sqrt 3) (walshSign 2 i / Real.sqrt 3)

lemma tetEnc_inner {d : ℕ} (hd : 3 ≤ d) (i j : Label) :
    ⟪tetEnc hd i, tetEnc hd j⟫ = if i = j then 1 else -1 / 3 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  unfold tetEnc
  rw [embed3_inner]
  rcases i with ⟨i1, i2⟩; rcases j with ⟨j1, j2⟩
  cases i1 <;> cases i2 <;> cases j1 <;> cases j2 <;>
    simp [walshSign, xorTarget] <;> field_simp [h3ne] <;> nlinarith [h3]

lemma tetEnc_norm {d : ℕ} (hd : 3 ≤ d) (i : Label) : ‖tetEnc hd i‖ ≤ 1 := by
  have hsq : ‖tetEnc hd i‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, tetEnc_inner]; simp
  exact le_of_sq_le_sq (by linarith) (by norm_num)

/-- Tetrahedron XOR decoder vector `(1/2) e_q` in `Space d` (`3 ≤ d`). -/
def tetXorV {d : ℕ} (hd : 3 ≤ d) (q : Fin 3) : Space d :=
  if q = 0 then embed3 hd (1 / 2) 0 0
  else if q = 1 then embed3 hd 0 (1 / 2) 0
  else embed3 hd 0 0 (1 / 2)

lemma tetXor_valid {d : ℕ} (hd : 3 ≤ d) (q : Fin 3) :
    ‖tetXorV hd q‖ ≤ 1 / 2 ∧ ‖tetXorV hd q‖ ≤ 1 - 1 / 2 := by
  have h : ‖tetXorV hd q‖ ≤ 1 / 2 := by
    unfold tetXorV
    split_ifs <;> refine embed3_norm_le hd (by norm_num) (by norm_num)
  exact ⟨h, by linarith⟩

lemma tet_xorCorrect {d : ℕ} (hd : 3 ≤ d) (q : Fin 3) (i : Label) :
    singleXorCorrect (tetEnc hd) (1 / 2) (tetXorV hd q) q i =
      (1 + Real.sqrt 3 / 3) / 2 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hrew : singleXorCorrect (tetEnc hd) (1 / 2) (tetXorV hd q) q i =
      1 / 2 + walshSign q i * ⟪tetXorV hd q, tetEnc hd i⟫ := by
    unfold singleXorCorrect walshSign
    cases xorTarget q i
    · simp; ring
    · simp
  rw [hrew]
  unfold tetXorV tetEnc
  fin_cases q <;> rcases i with ⟨i1, i2⟩ <;> cases i1 <;> cases i2 <;>
    simp [walshSign, xorTarget, embed3_inner] <;> field_simp [h3ne] <;> nlinarith [h3]

/-- Centered square in `Space 2` omitting Walsh direction `om : Fin 3`. -/
def sqEnc (om : Fin 3) (i : Label) : Space 2 :=
  let s2 := Real.sqrt 2
  if om = 0 then embed2 (le_refl 2) (walshSign 1 i / s2) (walshSign 2 i / s2)
  else if om = 1 then embed2 (le_refl 2) (walshSign 0 i / s2) (walshSign 2 i / s2)
  else embed2 (le_refl 2) (walshSign 0 i / s2) (walshSign 1 i / s2)

lemma sqEnc_norm (om : Fin 3) (i : Label) : ‖sqEnc om i‖ ≤ 1 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq (q : Fin 3) : (walshSign q i / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, h2]; unfold walshSign; cases xorTarget q i <;> norm_num
  unfold sqEnc
  split_ifs <;> refine embed2_norm_le (le_refl 2) (by norm_num) (by linarith [hsq 0, hsq 1, hsq 2])

lemma sqEnc_inner (om : Fin 3) (i j : Label) :
    ⟪sqEnc om i, sqEnc om j⟫ =
      if om = 0 then (walshSign 1 i * walshSign 1 j + walshSign 2 i * walshSign 2 j) / 2
      else if om = 1 then (walshSign 0 i * walshSign 0 j + walshSign 2 i * walshSign 2 j) / 2
      else (walshSign 0 i * walshSign 0 j + walshSign 1 i * walshSign 1 j) / 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  unfold sqEnc
  split_ifs <;> (rw [embed2_inner]; field_simp [h2ne]; rw [h2]; ring)

/-- XOR decoder vector for centered square omitting `om : Fin 3`. -/
def sqXorV (om q : Fin 3) : Space 2 :=
  if q = om then 0
  else if om = 0 then (if q = 1 then embed2 (le_refl 2) (1 / 2) 0 else embed2 (le_refl 2) 0 (1 / 2))
  else if om = 1 then (if q = 0 then embed2 (le_refl 2) (1 / 2) 0 else embed2 (le_refl 2) 0 (1 / 2))
  else (if q = 0 then embed2 (le_refl 2) (1 / 2) 0 else embed2 (le_refl 2) 0 (1 / 2))

lemma sqXor_valid (om q : Fin 3) :
    ‖sqXorV om q‖ ≤ 1 / 2 ∧ ‖sqXorV om q‖ ≤ 1 - 1 / 2 := by
  have h : ‖sqXorV om q‖ ≤ 1 / 2 := by
    unfold sqXorV
    split_ifs
    · simp
    all_goals refine embed2_norm_le (le_refl 2) (by norm_num) (by norm_num)
  exact ⟨h, by linarith⟩

lemma sq_xorCorrect (om q : Fin 3) (i : Label) :
    singleXorCorrect (sqEnc om) (1 / 2) (sqXorV om q) q i =
      if q = om then 1 / 2 else (1 + Real.sqrt 2 / 2) / 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hrew : singleXorCorrect (sqEnc om) (1 / 2) (sqXorV om q) q i =
      1 / 2 + walshSign q i * ⟪sqXorV om q, sqEnc om i⟫ := by
    unfold singleXorCorrect walshSign
    cases xorTarget q i
    · simp; ring
    · simp
  rw [hrew]
  unfold sqXorV sqEnc
  fin_cases om <;> fin_cases q <;> rcases i with ⟨i1, i2⟩ <;> cases i1 <;> cases i2 <;>
    simp [walshSign, xorTarget, embed2_inner] <;> field_simp [h2ne] <;> nlinarith [h2]

/-- Line encoding in `Space 2`: `i ↦ (walshSign 0 i, 0)`. -/
def lineEnc (i : Label) : Space 2 := embed2 (le_refl 2) (walshSign 0 i) 0

lemma lineEnc_norm (i : Label) : ‖lineEnc i‖ ≤ 1 := by
  refine embed2_norm_le (le_refl 2) (by norm_num) ?_
  unfold walshSign; cases xorTarget 0 i <;> norm_num

lemma lineEnc_inner (i j : Label) :
    ⟪lineEnc i, lineEnc j⟫ = walshSign 0 i * walshSign 0 j := by
  unfold lineEnc; rw [embed2_inner]; ring

/-! ## 5. The four exact attaining constructions -/

/-- **Construction 1:** 3-seed equality-optimal protocol for any `d ≥ 3`. -/
theorem exists_three_seed_eq {d : ℕ} (hd : 3 ≤ d) {b : ℝ} (hb : RootSpec b) :
    let e := b / (1 + 3 * b)
    ∃ (w : Fin 3 → ℝ) (enc : Fin 3 → Label → Space d)
      (eqA : Fin 3 → Label → ℝ) (eqV : Fin 3 → Label → Space d)
      (xorA : Fin 3 → Fin 3 → ℝ) (xorV : Fin 3 → Fin 3 → Space d),
      (∀ k, 0 < w k) ∧ (∑ k, w k = 1) ∧
      (∀ k i, ‖enc k i‖ ≤ 1) ∧
      (∀ k j, ‖eqV k j‖ ≤ eqA k j ∧ ‖eqV k j‖ ≤ 1 - eqA k j) ∧
      (∀ k q, ‖xorV k q‖ ≤ xorA k q ∧ ‖xorV k q‖ ≤ 1 - xorA k q) ∧
      (∀ i, 1 - mixEq w enc eqA eqV i i ≤ e) ∧
      (∀ i j, i ≠ j → mixEq w enc eqA eqV i j ≤ e) := by
  intro e
  let s := Real.sqrt (1 + b)
  have hd2 : 2 ≤ d := by omega
  let α := 4 * e / (3 - s * (1 - b / 2))
  have ⟨hα0, hα1⟩ := hb.alpha_bounds
  have ⟨halg_diag, halg_off⟩ := alpha_eq_identities hb
  let w : Fin 3 → ℝ := ![α / 2, α / 2, 1 - α]
  let enc : Fin 3 → Label → Space d :=
    ![typeBEnc hd2 b (false, false) (false, true),
      typeBEnc hd2 b (true, false) (true, true),
      tetEnc hd]
  let eqA : Fin 3 → Label → ℝ :=
    ![typeBEqA (false, false) (false, true),
      typeBEqA (true, false) (true, true),
      fun _ => 1 / 2]
  let eqV : Fin 3 → Label → Space d :=
    ![typeBEqV hd2 b (false, false) (false, true),
      typeBEqV hd2 b (true, false) (true, true),
      fun j => (1 / 2 : ℝ) • tetEnc hd j]
  refine ⟨w, enc, eqA, eqV, fun _ _ => 1 / 2, fun _ _ => 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; fin_cases k
    · change 0 < α / 2; linarith
    · change 0 < α / 2; linarith
    · change 0 < 1 - α; linarith
  · rw [Fin.sum_univ_three]; simp [w]
  · intro k i; fin_cases k
    · exact typeBEnc_norm hd2 hb _ _ i
    · exact typeBEnc_norm hd2 hb _ _ i
    · exact tetEnc_norm hd i
  · intro k j; fin_cases k
    · exact typeBEq_valid hd2 hb _ _ j
    · exact typeBEq_valid hd2 hb _ _ j
    · change ‖(1 / 2 : ℝ) • tetEnc hd j‖ ≤ 1 / 2 ∧ ‖(1 / 2 : ℝ) • tetEnc hd j‖ ≤ 1 - 1 / 2
      have hn : ‖(1 / 2 : ℝ) • tetEnc hd j‖ ≤ 1 / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith [tetEnc_norm hd j]
      exact ⟨hn, by linarith⟩
  · intro k q; simp; norm_num
  · intro i
    have hval : mixEq w enc eqA eqV i i = 1 - e := by
      unfold mixEq
      rw [Fin.sum_univ_three]
      simp only [w, enc, eqA, eqV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [typeB_seedTable_eval hd2 hb _ _ (by decide), typeB_seedTable_eval hd2 hb _ _ (by decide)]
      have htet : seedTable (tetEnc hd) (fun _ => 1 / 2) (fun j => (1 / 2 : ℝ) • tetEnc hd j) i i = 1 := by
        unfold seedTable; rw [real_inner_smul_left, tetEnc_inner]; simp; norm_num
      rw [htet]
      rcases i with ⟨i1, i2⟩; cases i1 <;> cases i2 <;> simp <;> linarith [halg_diag]
    linarith
  · intro i j hij
    have hval : mixEq w enc eqA eqV i j = e := by
      unfold mixEq
      rw [Fin.sum_univ_three]
      simp only [w, enc, eqA, eqV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [typeB_seedTable_eval hd2 hb _ _ (by decide), typeB_seedTable_eval hd2 hb _ _ (by decide)]
      have htet : seedTable (tetEnc hd) (fun _ => 1 / 2) (fun j => (1 / 2 : ℝ) • tetEnc hd j) i j = 1 / 3 := by
        unfold seedTable; rw [real_inner_smul_left, real_inner_comm, tetEnc_inner]; simp [hij]; ring
      rw [htet]
      rcases i with ⟨i1, i2⟩; rcases j with ⟨j1, j2⟩
      cases i1 <;> cases i2 <;> cases j1 <;> cases j2 <;>
        first | exact absurd rfl hij | (simp; linarith [halg_off])
    linarith

/-- **Construction 2:** 4-seed equality-optimal protocol for `d = 2`. -/
theorem exists_four_seed_eq {b : ℝ} (hb : RootSpec b) :
    let e := b / (1 + 3 * b)
    ∃ (w : Fin 4 → ℝ) (enc : Fin 4 → Label → Space 2)
      (eqA : Fin 4 → Label → ℝ) (eqV : Fin 4 → Label → Space 2)
      (xorA : Fin 4 → Fin 3 → ℝ) (xorV : Fin 4 → Fin 3 → Space 2),
      (∀ k, 0 < w k) ∧ (∑ k, w k = 1) ∧
      (∀ k i, ‖enc k i‖ ≤ 1) ∧
      (∀ k j, ‖eqV k j‖ ≤ eqA k j ∧ ‖eqV k j‖ ≤ 1 - eqA k j) ∧
      (∀ k q, ‖xorV k q‖ ≤ xorA k q ∧ ‖xorV k q‖ ≤ 1 - xorA k q) ∧
      (∀ i, 1 - mixEq w enc eqA eqV i i ≤ e) ∧
      (∀ i j, i ≠ j → mixEq w enc eqA eqV i j ≤ e) := by
  intro e
  let s := Real.sqrt (1 + b)
  let α := 4 * e / (3 - s * (1 - b / 2))
  have ⟨hα0, hα1⟩ := hb.alpha_bounds
  have ⟨halg_diag, halg_off⟩ := alpha_eq_identities hb
  let w : Fin 4 → ℝ := ![α / 2, α / 2, (1 - α) / 3, 2 * (1 - α) / 3]
  let enc : Fin 4 → Label → Space 2 :=
    ![typeBEnc (le_refl 2) b (false, false) (false, true),
      typeBEnc (le_refl 2) b (true, false) (true, true),
      lineEnc,
      sqEnc 0]
  let eqA : Fin 4 → Label → ℝ :=
    ![typeBEqA (false, false) (false, true),
      typeBEqA (true, false) (true, true),
      fun _ => 1 / 2,
      fun _ => 1 / 2]
  let eqV : Fin 4 → Label → Space 2 :=
    ![typeBEqV (le_refl 2) b (false, false) (false, true),
      typeBEqV (le_refl 2) b (true, false) (true, true),
      fun j => (1 / 2 : ℝ) • lineEnc j,
      fun j => (1 / 2 : ℝ) • sqEnc 0 j]
  refine ⟨w, enc, eqA, eqV, fun _ _ => 1 / 2, fun _ _ => 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; fin_cases k
    · change 0 < α / 2; linarith
    · change 0 < α / 2; linarith
    · change 0 < (1 - α) / 3; linarith
    · change 0 < 2 * (1 - α) / 3; linarith
  · rw [Fin.sum_univ_four]; simp [w]; ring
  · intro k i; fin_cases k
    · exact typeBEnc_norm (le_refl 2) hb _ _ i
    · exact typeBEnc_norm (le_refl 2) hb _ _ i
    · exact lineEnc_norm i
    · exact sqEnc_norm 0 i
  · intro k j; fin_cases k
    · exact typeBEq_valid (le_refl 2) hb _ _ j
    · exact typeBEq_valid (le_refl 2) hb _ _ j
    · change ‖(1 / 2 : ℝ) • lineEnc j‖ ≤ 1 / 2 ∧ ‖(1 / 2 : ℝ) • lineEnc j‖ ≤ 1 - 1 / 2
      have hn : ‖(1 / 2 : ℝ) • lineEnc j‖ ≤ 1 / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith [lineEnc_norm j]
      exact ⟨hn, by linarith⟩
    · change ‖(1 / 2 : ℝ) • sqEnc 0 j‖ ≤ 1 / 2 ∧ ‖(1 / 2 : ℝ) • sqEnc 0 j‖ ≤ 1 - 1 / 2
      have hn : ‖(1 / 2 : ℝ) • sqEnc 0 j‖ ≤ 1 / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith [sqEnc_norm 0 j]
      exact ⟨hn, by linarith⟩
  · intro k q; simp; norm_num
  · intro i
    have hval : mixEq w enc eqA eqV i i = 1 - e := by
      unfold mixEq
      rw [Fin.sum_univ_four]
      simp only [w, enc, eqA, eqV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      rw [typeB_seedTable_eval (le_refl 2) hb _ _ (by decide),
          typeB_seedTable_eval (le_refl 2) hb _ _ (by decide)]
      have hline : seedTable lineEnc (fun _ => 1 / 2) (fun j => (1 / 2 : ℝ) • lineEnc j) i i = 1 := by
        unfold seedTable; rw [real_inner_smul_left, lineEnc_inner]
        unfold walshSign; cases xorTarget 0 i <;> norm_num
      have hsq : seedTable (sqEnc 0) (fun _ => 1 / 2) (fun j => (1 / 2 : ℝ) • sqEnc 0 j) i i = 1 := by
        unfold seedTable; rw [real_inner_smul_left, sqEnc_inner]
        simp only [ite_true]
        rcases i with ⟨i1, i2⟩; cases i1 <;> cases i2 <;> simp [walshSign, xorTarget] <;> norm_num
      rw [hline, hsq]
      rcases i with ⟨i1, i2⟩; cases i1 <;> cases i2 <;> simp <;> linarith [halg_diag]
    linarith
  · intro i j hij
    have hval : mixEq w enc eqA eqV i j = e := by
      unfold mixEq
      rw [Fin.sum_univ_four]
      simp only [w, enc, eqA, eqV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      rw [typeB_seedTable_eval (le_refl 2) hb _ _ (by decide),
          typeB_seedTable_eval (le_refl 2) hb _ _ (by decide)]
      have hline : seedTable lineEnc (fun _ => 1 / 2) (fun j => (1 / 2 : ℝ) • lineEnc j) i j =
          (1 + walshSign 0 i * walshSign 0 j) / 2 := by
        unfold seedTable; rw [real_inner_smul_left, real_inner_comm, lineEnc_inner]; ring
      have hsq : seedTable (sqEnc 0) (fun _ => 1 / 2) (fun j => (1 / 2 : ℝ) • sqEnc 0 j) i j =
          (1 + (walshSign 1 i * walshSign 1 j + walshSign 2 i * walshSign 2 j) / 2) / 2 := by
        unfold seedTable; rw [real_inner_smul_left, real_inner_comm, sqEnc_inner]; simp; ring
      rw [hline, hsq]
      rcases i with ⟨i1, i2⟩; rcases j with ⟨j1, j2⟩
      cases i1 <;> cases i2 <;> cases j1 <;> cases j2 <;>
        first | exact absurd rfl hij | (simp [walshSign, xorTarget]; linarith [halg_off])
    linarith

/-- Helper: sum of the 6 Type B seeds (each weight `α/6`) on equality and XOR! -/
private lemma six_typeB_sums {d : ℕ} (hd : 2 ≤ d) {b : ℝ} (hb : RootSpec b) :
    let s := Real.sqrt (1 + b)
    let t := Real.sqrt (3 - b)
    let h := (3 - b + 2 * s * t) / 12
    (∀ i : Label,
      ∑ k : Fin 6, (1 / 6 : ℝ) *
        seedTable (typeBEnc hd b (activePair k).1 (activePair k).2)
          (typeBEqA (activePair k).1 (activePair k).2)
          (typeBEqV hd b (activePair k).1 (activePair k).2) i i =
        (1 + s * (1 - b / 2)) / 4) ∧
    (∀ i j : Label, i ≠ j →
      ∑ k : Fin 6, (1 / 6 : ℝ) *
        seedTable (typeBEnc hd b (activePair k).1 (activePair k).2)
          (typeBEqA (activePair k).1 (activePair k).2)
          (typeBEqV hd b (activePair k).1 (activePair k).2) i j =
        (1 - s / 2) / 4) ∧
    (∀ q : Fin 3, ∀ i : Label,
      ∑ k : Fin 6, (1 / 6 : ℝ) *
        singleXorCorrect (typeBEnc hd b (activePair k).1 (activePair k).2)
          (typeBXorA q) (typeBXorV hd (activePair k).1 (activePair k).2 q) q i =
        (1 + h) / 2) := by
  intro s t h
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [Fin.sum_univ_six]
    simp_rw [typeB_seedTable_eval hd hb _ _ (activePair_ne _)]
    rcases i with ⟨i1, i2⟩; cases i1 <;> cases i2 <;>
      simp [activePair] <;> ring
  · intro i j hij
    rw [Fin.sum_univ_six]
    simp_rw [typeB_seedTable_eval hd hb _ _ (activePair_ne _)]
    rcases i with ⟨i1, i2⟩; rcases j with ⟨j1, j2⟩
    cases i1 <;> cases i2 <;> cases j1 <;> cases j2 <;>
      first | exact absurd rfl hij | (simp [activePair]; ring)
  · intro q i
    rw [Fin.sum_univ_six]
    simp_rw [typeB_xorCorrect_eval hd hb _ _ (activePair_ne _)]
    fin_cases q <;> (dsimp only; rcases i with ⟨i1, i2⟩; cases i1 <;> cases i2 <;>
      simp [activePair, pairFunc] <;> dsimp only [h] <;> ring)

/-- **Construction 3:** 7-seed jointly optimal protocol for any `d ≥ 3`. -/
theorem exists_seven_seed_joint {d : ℕ} (hd : 3 ≤ d) {b : ℝ} (hb : RootSpec b) :
    let s := Real.sqrt (1 + b)
    let t := Real.sqrt (3 - b)
    let e := b / (1 + 3 * b)
    let α := 4 * e / (3 - s * (1 - b / 2))
    let h := (3 - b + 2 * s * t) / 12
    let rMax := (1 + α * h + (1 - α) * Real.sqrt (min d 3 : ℕ) / 3) / 2
    ∃ (w : Fin 7 → ℝ) (enc : Fin 7 → Label → Space d)
      (eqA : Fin 7 → Label → ℝ) (eqV : Fin 7 → Label → Space d)
      (xorA : Fin 7 → Fin 3 → ℝ) (xorV : Fin 7 → Fin 3 → Space d),
      (∀ k, 0 < w k) ∧ (∑ k, w k = 1) ∧
      (∀ k i, ‖enc k i‖ ≤ 1) ∧
      (∀ k j, ‖eqV k j‖ ≤ eqA k j ∧ ‖eqV k j‖ ≤ 1 - eqA k j) ∧
      (∀ k q, ‖xorV k q‖ ≤ xorA k q ∧ ‖xorV k q‖ ≤ 1 - xorA k q) ∧
      (∀ i, 1 - mixEq w enc eqA eqV i i ≤ e) ∧
      (∀ i j, i ≠ j → mixEq w enc eqA eqV i j ≤ e) ∧
      (∀ q i, rMax ≤ mixXor w enc xorA xorV q i) := by
  intro s t e α h rMax
  have hd2 : 2 ≤ d := by omega
  have ⟨hα0, hα1⟩ := hb.alpha_bounds
  have ⟨halg_diag, halg_off⟩ := alpha_eq_identities hb
  have ⟨h6d, h6o, h6x⟩ := six_typeB_sums hd2 hb
  have hmin3 : ((min d 3 : ℕ) : ℝ) = 3 := by
    have : min d 3 = 3 := Nat.min_eq_right hd; simp [this]
  let w : Fin 7 → ℝ := fun k => if k.val < 6 then α / 6 else 1 - α
  let enc : Fin 7 → Label → Space d := fun k =>
    if hk : k.val < 6 then
      typeBEnc hd2 b (activePair ⟨k.val, hk⟩).1 (activePair ⟨k.val, hk⟩).2
    else tetEnc hd
  let eqA : Fin 7 → Label → ℝ := fun k =>
    if hk : k.val < 6 then
      typeBEqA (activePair ⟨k.val, hk⟩).1 (activePair ⟨k.val, hk⟩).2
    else fun _ => 1 / 2
  let eqV : Fin 7 → Label → Space d := fun k =>
    if hk : k.val < 6 then
      typeBEqV hd2 b (activePair ⟨k.val, hk⟩).1 (activePair ⟨k.val, hk⟩).2
    else fun j => (1 / 2 : ℝ) • tetEnc hd j
  let xorA : Fin 7 → Fin 3 → ℝ := fun _ _ => 1 / 2
  let xorV : Fin 7 → Fin 3 → Space d := fun k =>
    if hk : k.val < 6 then
      typeBXorV hd2 (activePair ⟨k.val, hk⟩).1 (activePair ⟨k.val, hk⟩).2
    else tetXorV hd
  refine ⟨w, enc, eqA, eqV, xorA, xorV, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; by_cases hk : k.val < 6 <;> (simp only [w, hk, ite_true, ite_false]; linarith)
  · rw [Fin.sum_univ_castSucc]
    have h6 : ∑ k : Fin 6, w k.castSucc = α := by
      have : ∑ k : Fin 6, w k.castSucc = ∑ _k : Fin 6, (α / 6) :=
        sum_congr rfl fun k _ => by simp only [w, Fin.val_castSucc, k.isLt, ite_true]
      rw [this]; simp; ring
    have hlast : w (Fin.last 6) = 1 - α := by simp [w]
    rw [h6, hlast]; ring
  · intro k i; by_cases hk : k.val < 6
    · simp only [enc, hk, ↓reduceDIte]; exact typeBEnc_norm hd2 hb _ _ i
    · simp only [enc, hk, ↓reduceDIte]; exact tetEnc_norm hd i
  · intro k j; by_cases hk : k.val < 6
    · simp only [eqA, eqV, hk, ↓reduceDIte]; exact typeBEq_valid hd2 hb _ _ j
    · simp only [eqA, eqV, hk, ↓reduceDIte]
      have hn : ‖(1 / 2 : ℝ) • tetEnc hd j‖ ≤ 1 / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith [tetEnc_norm hd j]
      exact ⟨hn, by linarith⟩
  · intro k q; by_cases hk : k.val < 6
    · simp only [xorA, xorV, hk, ↓reduceDIte]
      exact typeBXor_valid hd2 _ _ q
    · simp only [xorA, xorV, hk, ↓reduceDIte]; exact tetXor_valid hd q
  · intro i
    have hsum : mixEq w enc eqA eqV i i = 1 - e := by
      unfold mixEq
      rw [Fin.sum_univ_castSucc]
      have h6 : ∑ k : Fin 6, w k.castSucc * seedTable (enc k.castSucc) (eqA k.castSucc) (eqV k.castSucc) i i =
          α * ((1 + s * (1 - b / 2)) / 4) := by
        rw [← h6d i, mul_sum]
        refine sum_congr rfl fun k _ => ?_
        simp only [w, enc, eqA, eqV, Fin.val_castSucc, k.isLt, ite_true, ↓reduceDIte, Fin.eta]
        ring
      have hlast : w (Fin.last 6) * seedTable (enc (Fin.last 6)) (eqA (Fin.last 6)) (eqV (Fin.last 6)) i i = 1 - α := by
        simp only [w, enc, eqA, eqV, Fin.val_last, lt_self_iff_false, ite_false, ↓reduceDIte]
        unfold seedTable; rw [real_inner_smul_left, tetEnc_inner]; simp; ring
      rw [h6, hlast]; linarith [halg_diag]
    linarith
  · intro i j hij
    have hsum : mixEq w enc eqA eqV i j = e := by
      unfold mixEq
      rw [Fin.sum_univ_castSucc]
      have h6 : ∑ k : Fin 6, w k.castSucc * seedTable (enc k.castSucc) (eqA k.castSucc) (eqV k.castSucc) i j =
          α * ((1 - s / 2) / 4) := by
        rw [← h6o i j hij, mul_sum]
        refine sum_congr rfl fun k _ => ?_
        simp only [w, enc, eqA, eqV, Fin.val_castSucc, k.isLt, ite_true, ↓reduceDIte, Fin.eta]
        ring
      have hlast : w (Fin.last 6) * seedTable (enc (Fin.last 6)) (eqA (Fin.last 6)) (eqV (Fin.last 6)) i j = (1 - α) / 3 := by
        simp only [w, enc, eqA, eqV, Fin.val_last, lt_self_iff_false, ite_false, ↓reduceDIte]
        unfold seedTable; rw [real_inner_smul_left, real_inner_comm, tetEnc_inner]; simp [hij]; ring
      rw [h6, hlast]; linarith [halg_off]
    linarith
  · intro q i
    have hsum : mixXor w enc xorA xorV q i = rMax := by
      unfold mixXor
      rw [Fin.sum_univ_castSucc]
      have h6 : ∑ k : Fin 6, w k.castSucc *
            singleXorCorrect (enc k.castSucc) (xorA k.castSucc q) (xorV k.castSucc q) q i =
          α * ((1 + h) / 2) := by
        rw [← h6x q i, mul_sum]
        refine sum_congr rfl fun k _ => ?_
        simp only [w, enc, xorA, xorV, typeBXorA, Fin.val_castSucc, k.isLt, ite_true, ↓reduceDIte, Fin.eta]
        ring
      have hlast : w (Fin.last 6) *
            singleXorCorrect (enc (Fin.last 6)) (xorA (Fin.last 6) q) (xorV (Fin.last 6) q) q i =
          (1 - α) * ((1 + Real.sqrt 3 / 3) / 2) := by
        simp only [w, enc, xorA, xorV, Fin.val_last, lt_self_iff_false, ite_false, ↓reduceDIte]
        rw [tet_xorCorrect hd q i]
      rw [h6, hlast]
      dsimp only [rMax]
      rw [hmin3]
      ring
    linarith

/-- **Construction 4:** 9-seed jointly optimal protocol for `d = 2`. -/
theorem exists_nine_seed_joint {b : ℝ} (hb : RootSpec b) :
    let s := Real.sqrt (1 + b)
    let t := Real.sqrt (3 - b)
    let e := b / (1 + 3 * b)
    let α := 4 * e / (3 - s * (1 - b / 2))
    let h := (3 - b + 2 * s * t) / 12
    let rMax := (1 + α * h + (1 - α) * Real.sqrt (min 2 3 : ℕ) / 3) / 2
    ∃ (w : Fin 9 → ℝ) (enc : Fin 9 → Label → Space 2)
      (eqA : Fin 9 → Label → ℝ) (eqV : Fin 9 → Label → Space 2)
      (xorA : Fin 9 → Fin 3 → ℝ) (xorV : Fin 9 → Fin 3 → Space 2),
      (∀ k, 0 < w k) ∧ (∑ k, w k = 1) ∧
      (∀ k i, ‖enc k i‖ ≤ 1) ∧
      (∀ k j, ‖eqV k j‖ ≤ eqA k j ∧ ‖eqV k j‖ ≤ 1 - eqA k j) ∧
      (∀ k q, ‖xorV k q‖ ≤ xorA k q ∧ ‖xorV k q‖ ≤ 1 - xorA k q) ∧
      (∀ i, 1 - mixEq w enc eqA eqV i i ≤ e) ∧
      (∀ i j, i ≠ j → mixEq w enc eqA eqV i j ≤ e) ∧
      (∀ q i, rMax ≤ mixXor w enc xorA xorV q i) := by
  intro s t e α h rMax
  have ⟨hα0, hα1⟩ := hb.alpha_bounds
  have ⟨halg_diag, halg_off⟩ := alpha_eq_identities hb
  have ⟨h6d, h6o, h6x⟩ := six_typeB_sums (le_refl 2) hb
  have hmin2 : ((min 2 3 : ℕ) : ℝ) = 2 := by norm_num
  let w : Fin 9 → ℝ := fun k => if k.val < 6 then α / 6 else (1 - α) / 3
  let enc : Fin 9 → Label → Space 2 := fun k =>
    if hk : k.val < 6 then
      typeBEnc (le_refl 2) b (activePair ⟨k.val, hk⟩).1 (activePair ⟨k.val, hk⟩).2
    else sqEnc ⟨k.val - 6, by omega⟩
  let eqA : Fin 9 → Label → ℝ := fun k =>
    if hk : k.val < 6 then
      typeBEqA (activePair ⟨k.val, hk⟩).1 (activePair ⟨k.val, hk⟩).2
    else fun _ => 1 / 2
  let eqV : Fin 9 → Label → Space 2 := fun k =>
    if hk : k.val < 6 then
      typeBEqV (le_refl 2) b (activePair ⟨k.val, hk⟩).1 (activePair ⟨k.val, hk⟩).2
    else fun j => (1 / 2 : ℝ) • sqEnc ⟨k.val - 6, by omega⟩ j
  let xorA : Fin 9 → Fin 3 → ℝ := fun _ _ => 1 / 2
  let xorV : Fin 9 → Fin 3 → Space 2 := fun k =>
    if hk : k.val < 6 then
      typeBXorV (le_refl 2) (activePair ⟨k.val, hk⟩).1 (activePair ⟨k.val, hk⟩).2
    else sqXorV ⟨k.val - 6, by omega⟩
  -- Helper splitting `Fin 9` sum into `Fin 6` + `Fin 3` via `Fin.sum_univ_add`
  have hsplit9 (f : Fin 9 → ℝ) :
      ∑ k : Fin 9, f k =
        (∑ k : Fin 6, f (Fin.castAdd 3 k)) + (∑ m : Fin 3, f (Fin.natAdd 6 m)) :=
    Fin.sum_univ_add (a := 6) (b := 3) f
  refine ⟨w, enc, eqA, eqV, xorA, xorV, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; by_cases hk : k.val < 6 <;> (simp only [w, hk, ite_true, ite_false]; linarith)
  · rw [hsplit9]
    have h6 : ∑ k : Fin 6, w (Fin.castAdd 3 k) = α := by
      have : ∑ k : Fin 6, w (Fin.castAdd 3 k) = ∑ _k : Fin 6, (α / 6) :=
        sum_congr rfl fun k _ => by simp only [w, Fin.val_castAdd, k.isLt, ite_true]
      rw [this]; simp; ring
    have h3 : ∑ m : Fin 3, w (Fin.natAdd 6 m) = 1 - α := by
      have : ∑ m : Fin 3, w (Fin.natAdd 6 m) = ∑ _m : Fin 3, ((1 - α) / 3) :=
        sum_congr rfl fun m _ => by
          have hnlt : ¬ (Fin.natAdd 6 m).val < 6 := by simp
          simp only [w, hnlt, ite_false]
      rw [this]; simp; ring
    rw [h6, h3]; ring
  · intro k i; by_cases hk : k.val < 6
    · simp only [enc, hk, ↓reduceDIte]; exact typeBEnc_norm (le_refl 2) hb _ _ i
    · simp only [enc, hk, ↓reduceDIte]; exact sqEnc_norm _ i
  · intro k j; by_cases hk : k.val < 6
    · simp only [eqA, eqV, hk, ↓reduceDIte]; exact typeBEq_valid (le_refl 2) hb _ _ j
    · simp only [eqA, eqV, hk, ↓reduceDIte]
      have hn : ‖(1 / 2 : ℝ) • sqEnc ⟨k.val - 6, by omega⟩ j‖ ≤ 1 / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith [sqEnc_norm ⟨k.val - 6, by omega⟩ j]
      exact ⟨hn, by linarith⟩
  · intro k q; by_cases hk : k.val < 6
    · simp only [xorA, xorV, hk, ↓reduceDIte]; exact typeBXor_valid (le_refl 2) _ _ q
    · simp only [xorA, xorV, hk, ↓reduceDIte]; exact sqXor_valid _ q
  · intro i
    have hsum : mixEq w enc eqA eqV i i = 1 - e := by
      unfold mixEq
      rw [hsplit9]
      have h6 : ∑ k : Fin 6, w (Fin.castAdd 3 k) *
            seedTable (enc (Fin.castAdd 3 k)) (eqA (Fin.castAdd 3 k)) (eqV (Fin.castAdd 3 k)) i i =
          α * ((1 + s * (1 - b / 2)) / 4) := by
        rw [← h6d i, mul_sum]
        refine sum_congr rfl fun k _ => ?_
        simp only [w, enc, eqA, eqV, Fin.val_castAdd, k.isLt, ite_true, ↓reduceDIte, Fin.eta]
        ring
      have h3 : ∑ m : Fin 3, w (Fin.natAdd 6 m) *
            seedTable (enc (Fin.natAdd 6 m)) (eqA (Fin.natAdd 6 m)) (eqV (Fin.natAdd 6 m)) i i =
          1 - α := by
        have hterm (m : Fin 3) :
            seedTable (sqEnc m) (fun _ => 1 / 2) (fun j => (1 / 2 : ℝ) • sqEnc m j) i i = 1 := by
          unfold seedTable; rw [real_inner_smul_left, sqEnc_inner]
          fin_cases m <;> rcases i with ⟨i1, i2⟩ <;> cases i1 <;> cases i2 <;>
            simp [walshSign, xorTarget] <;> norm_num
        have heval (m : Fin 3) :
            w (Fin.natAdd 6 m) *
              seedTable (enc (Fin.natAdd 6 m)) (eqA (Fin.natAdd 6 m)) (eqV (Fin.natAdd 6 m)) i i =
            (1 - α) / 3 := by
          have hnlt : ¬ 6 + m.val < 6 := by omega
          simp only [w, enc, eqA, eqV, Fin.val_natAdd, hnlt, ite_false, ↓reduceDIte,
            Nat.add_sub_cancel_left, Fin.eta, hterm m]
          ring
        simp_rw [heval]; simp; ring
      rw [h6, h3]; linarith [halg_diag]
    linarith
  · intro i j hij
    have hsum : mixEq w enc eqA eqV i j = e := by
      unfold mixEq
      rw [hsplit9]
      have h6 : ∑ k : Fin 6, w (Fin.castAdd 3 k) *
            seedTable (enc (Fin.castAdd 3 k)) (eqA (Fin.castAdd 3 k)) (eqV (Fin.castAdd 3 k)) i j =
          α * ((1 - s / 2) / 4) := by
        rw [← h6o i j hij, mul_sum]
        refine sum_congr rfl fun k _ => ?_
        simp only [w, enc, eqA, eqV, Fin.val_castAdd, k.isLt, ite_true, ↓reduceDIte, Fin.eta]
        ring
      have h3 : ∑ m : Fin 3, w (Fin.natAdd 6 m) *
            seedTable (enc (Fin.natAdd 6 m)) (eqA (Fin.natAdd 6 m)) (eqV (Fin.natAdd 6 m)) i j =
          (1 - α) / 3 := by
        have htab (m : Fin 3) :
            seedTable (sqEnc m) (fun _ => 1 / 2) (fun j => (1 / 2 : ℝ) • sqEnc m j) i j =
              (1 + ⟪sqEnc m i, sqEnc m j⟫) / 2 := by
          unfold seedTable; rw [real_inner_smul_left, real_inner_comm]; ring
        have heval (m : Fin 3) :
            w (Fin.natAdd 6 m) *
              seedTable (enc (Fin.natAdd 6 m)) (eqA (Fin.natAdd 6 m)) (eqV (Fin.natAdd 6 m)) i j =
            ((1 - α) / 3) * ((1 + ⟪sqEnc m i, sqEnc m j⟫) / 2) := by
          have hnlt : ¬ 6 + m.val < 6 := by omega
          simp only [w, enc, eqA, eqV, Fin.val_natAdd, hnlt, ite_false, ↓reduceDIte,
            Nat.add_sub_cancel_left, Fin.eta, htab m]
        simp_rw [heval]
        rw [Fin.sum_univ_three, sqEnc_inner 0, sqEnc_inner 1, sqEnc_inner 2]
        rcases i with ⟨i1, i2⟩; rcases j with ⟨j1, j2⟩
        cases i1 <;> cases i2 <;> cases j1 <;> cases j2 <;>
          first | exact absurd rfl hij | (simp [walshSign, xorTarget]; ring)
      rw [h6, h3]; linarith [halg_off]
    linarith
  · intro q i
    have hsum : mixXor w enc xorA xorV q i = rMax := by
      unfold mixXor
      rw [hsplit9]
      have h6 : ∑ k : Fin 6, w (Fin.castAdd 3 k) *
            singleXorCorrect (enc (Fin.castAdd 3 k)) (xorA (Fin.castAdd 3 k) q)
              (xorV (Fin.castAdd 3 k) q) q i =
          α * ((1 + h) / 2) := by
        rw [← h6x q i, mul_sum]
        refine sum_congr rfl fun k _ => ?_
        simp only [w, enc, xorA, xorV, typeBXorA, Fin.val_castAdd, k.isLt, ite_true, ↓reduceDIte, Fin.eta]
        ring
      have h3 : ∑ m : Fin 3, w (Fin.natAdd 6 m) *
            singleXorCorrect (enc (Fin.natAdd 6 m)) (xorA (Fin.natAdd 6 m) q)
              (xorV (Fin.natAdd 6 m) q) q i =
          (1 - α) * ((1 + Real.sqrt 2 / 3) / 2) := by
        have heval (m : Fin 3) :
            w (Fin.natAdd 6 m) *
              singleXorCorrect (enc (Fin.natAdd 6 m)) (xorA (Fin.natAdd 6 m) q)
                (xorV (Fin.natAdd 6 m) q) q i =
            ((1 - α) / 3) * (if q = m then 1 / 2 else (1 + Real.sqrt 2 / 2) / 2) := by
          have hnlt : ¬ 6 + m.val < 6 := by omega
          simp only [w, enc, xorA, xorV, Fin.val_natAdd, hnlt, ite_false, ↓reduceDIte,
            Nat.add_sub_cancel_left, Fin.eta, sq_xorCorrect m q i]
        simp_rw [heval]
        rw [Fin.sum_univ_three]
        fin_cases q <;> simp <;> ring
      rw [h6, h3]
      dsimp only [rMax]
      rw [hmin2]
      ring
    linarith

end
end JointEqualityXor.Internal
