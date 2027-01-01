/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Forecast.Groups

/-!
# A rule that charges a toll

A step tolls the outcome `b` if `b` weighs at least `1 - η` and less than its parent. With
`η ≤ 1 / 4` there is at most one such outcome (`big_unique`), so the rule finds it by its weight and
never by its label. It pays up to `ε` to the outcomes that split off with it, in proportion to their
weights. All other families divide in proportion to the weights.

The rule obeys accounting and causality, and skipping a page of any duration moves an event on the
next page by at most `ε` (`toll_skip`). The work is in `short_kernel`, which compares any two steps
with the one step that leaves out the page between them.
-/

@[expose] public section

namespace ForecastBound

/-! ## The rule -/

/-- The turn tolls line `b` of `Q`, whose parent is line `a` of `P`: `b` is still at least `1 - η`, and smaller than `a`. -/
def Tolled (η : ℝ) (P Q : Page) (k : ℕ → ℕ) (a b : ℕ) : Prop :=
  b ∈ Q.lines ∧ k b = a ∧ 1 - η ≤ Q.weight b ∧ Q.weight b < P.weight a

/-- Give the siblings of `b` up to `ε` of the parent's forecast in proportion to their weights.
Other families divide their forecasts proportionally. -/
noncomputable def toll (ε : ℝ) (P Q : Page) (k : ℕ → ℕ) (a b : ℕ) (h : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = b then h a - min ε (h a)
  else if k i = a then min ε (h a) * (Q.weight i / (P.weight a - Q.weight b))
  else plain P Q k h i

open Classical in
/-- Toll the line of `Q` that is at least `1 - η` and smaller than its parent, if there is one. -/
noncomputable def turnOdds (ε η : ℝ) (P Q : Page) (k : ℕ → ℕ) (h : ℕ → ℝ) : ℕ → ℝ :=
  if hb : ∃ b, Tolled η P Q k (k b) b then toll ε P Q k (k hb.choose) hb.choose h else plain P Q k h

/-- **The toll rule.** It starts with the weights. -/
noncomputable def tollRule (ε η : ℝ) (S : History) : ℕ → ℕ → ℝ
  | 0, i => (S.page 0).weight i
  | t + 1, i => turnOdds ε η (S.page t) (S.page (t + 1)) (S.back t) (tollRule ε η S t) i

variable {ε η : ℝ}

theorem ratio_nonneg (P Q : Page) (i j : ℕ) : 0 ≤ Q.weight i / P.weight j :=
  div_nonneg (Q.weight_nonneg i) (P.weight_nonneg j)

/-- With `η < 1 / 2`, a page has at most one line of size at least `1 - η`. -/
theorem big_unique (hη : η < 1 / 2) (P : Page) {b b' : ℕ} (hb : b ∈ P.lines) (hb' : b' ∈ P.lines)
    (s : 1 - η ≤ P.weight b) (s' : 1 - η ≤ P.weight b') : b = b' := by
  classical
  by_contra hne
  have : P.weight b + P.weight b' ≤ 1 := by
    rw [← P.sum_one, ← Finset.sum_pair (f := fun j => P.weight j) hne]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun _ _ _ => P.weight_nonneg _
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact hb
    · rw [Finset.mem_singleton.1 hj]; exact hb'
  linarith

theorem parent_mem {P Q : Page} {k : ℕ → ℕ} {a b : ℕ} (c : Refines k P Q) (ht : Tolled η P Q k a b) : a ∈ P.lines := by
  rw [← ht.2.1]; exact c.1 b ht.1

theorem odds_some {P Q : Page} {k : ℕ → ℕ} (hb : ∃ b, Tolled η P Q k (k b) b) (h : ℕ → ℝ) :
    turnOdds ε η P Q k h = toll ε P Q k (k hb.choose) hb.choose h := by
  unfold turnOdds; rw [dite_eq_left hb]

theorem odds_plain {P Q : Page} {k : ℕ → ℕ} (hb : ¬ ∃ b, Tolled η P Q k (k b) b) (h : ℕ → ℝ) :
    turnOdds ε η P Q k h = plain P Q k h := by
  unfold turnOdds; rw [dite_eq_right hb]

/-- A tolled turn tolls its one big line. -/
theorem odds_toll (hη : η < 1 / 2) {P Q : Page} {k : ℕ → ℕ} {a b : ℕ} (t : Tolled η P Q k a b) (h : ℕ → ℝ) :
    turnOdds ε η P Q k h = toll ε P Q k a b h := by
  have hb : ∃ b, Tolled η P Q k (k b) b := ⟨b, by rw [t.2.1]; exact t⟩
  have e : hb.choose = b := big_unique hη Q hb.choose_spec.1 t.1 hb.choose_spec.2.2.1 t.2.2.1
  rw [odds_some hb, e, t.2.1]

theorem plain_adds {P Q : Page} {k : ℕ → ℕ} (c : Refines k P Q) (h : ℕ → ℝ) {j : ℕ} (hj : j ∈ P.lines) :
    h j = ∑ i ∈ Q.lines with k i = j, plain P Q k h i := by
  have p := (P.pos j hj).ne'
  rw [Finset.sum_congr rfl fun i hi => show plain P Q k h i = h j / P.weight j * Q.weight i by
    rw [plain, (Finset.mem_filter.1 hi).2]; ring, ← Finset.mul_sum, ← c.2 j hj]
  field_simp

/-- What splits off with the tolled line has the size it lost. -/
theorem lost {P Q : Page} {k : ℕ → ℕ} {a b : ℕ} (c : Refines k P Q) (ht : Tolled η P Q k a b) :
    ∑ i ∈ (Q.lines.filter fun i => k i = a).erase b, Q.weight i = P.weight a - Q.weight b := by
  have m0 : b ∈ Q.lines.filter fun i => k i = a := Finset.mem_filter.2 ⟨ht.1, ht.2.1⟩
  rw [c.2 a (parent_mem c ht), ← Finset.add_sum_erase _ _ m0]; ring

theorem toll_adds {P Q : Page} {k : ℕ → ℕ} {a b : ℕ} (c : Refines k P Q) (ht : Tolled η P Q k a b) (h : ℕ → ℝ)
    {j : ℕ} (hj : j ∈ P.lines) : h j = ∑ i ∈ Q.lines with k i = j, toll ε P Q k a b h i := by
  classical
  by_cases j0 : j = a
  · rw [j0]
    have m0 : b ∈ Q.lines.filter fun i => k i = a := Finset.mem_filter.2 ⟨ht.1, ht.2.1⟩
    have T := lost c ht
    have Tp : 0 < P.weight a - Q.weight b := by linarith [ht.2.2.2]
    rw [← Finset.add_sum_erase _ _ m0, Finset.sum_congr rfl fun i hi => show toll ε P Q k a b h i =
      min ε (h a) / (P.weight a - Q.weight b) * Q.weight i by
        rw [toll, ite_eq_right (Finset.mem_erase.1 hi).1, ite_eq_left (Finset.mem_filter.1 (Finset.mem_erase.1 hi).2).2]; ring,
      ← Finset.mul_sum, T, toll, ite_eq_left rfl]
    field_simp
    ring
  · rw [plain_adds c h hj]
    refine Finset.sum_congr rfl fun i hi => ?_
    have ki := (Finset.mem_filter.1 hi).2
    have i0 : i ≠ b := fun z => j0 (by rw [← ki, z, ht.2.1])
    have ka : ¬ k i = a := by rw [ki]; exact j0
    rw [toll, ite_eq_right i0, ite_eq_right ka]

theorem turn_adds {P Q : Page} {k : ℕ → ℕ} (c : Refines k P Q) (h : ℕ → ℝ) {j : ℕ} (hj : j ∈ P.lines) :
    h j = ∑ i ∈ Q.lines with k i = j, turnOdds ε η P Q k h i := by
  by_cases hb : ∃ b, Tolled η P Q k (k b) b
  · rw [odds_some hb]; exact toll_adds c hb.choose_spec h hj
  · rw [odds_plain hb]; exact plain_adds c h hj

theorem toll_nonneg (hε : 0 ≤ ε) {P Q : Page} {k : ℕ → ℕ} {a b : ℕ} (c : Refines k P Q) (ht : Tolled η P Q k a b) {h : ℕ → ℝ}
    (h0 : ∀ j ∈ P.lines, 0 ≤ h j) {i : ℕ} (hi : i ∈ Q.lines) : 0 ≤ toll ε P Q k a b h i := by
  have pl : 0 ≤ plain P Q k h i := mul_nonneg (h0 _ (c.1 i hi)) (ratio_nonneg _ _ _ _)
  have hp : 0 ≤ h a := h0 a (parent_mem c ht)
  have Tp : 0 < P.weight a - Q.weight b := by linarith [ht.2.2.2]
  unfold toll
  split_ifs
  · linarith [min_le_right ε (h a)]
  · exact mul_nonneg (le_min hε hp) (div_nonneg (Q.weight_nonneg _) Tp.le)
  · exact pl

theorem turn_nonneg (hε : 0 ≤ ε) {P Q : Page} {k : ℕ → ℕ} (c : Refines k P Q) {h : ℕ → ℝ} (h0 : ∀ j ∈ P.lines, 0 ≤ h j)
    {i : ℕ} (hi : i ∈ Q.lines) : 0 ≤ turnOdds ε η P Q k h i := by
  by_cases hb : ∃ b, Tolled η P Q k (k b) b
  · rw [odds_some hb]; exact toll_nonneg hε c hb.choose_spec h0 hi
  · rw [odds_plain hb]; exact mul_nonneg (h0 _ (c.1 i hi)) (ratio_nonneg _ _ _ _)

theorem rule_facts (hε : 0 ≤ ε) (S : History) :
    ∀ t, (∀ i ∈ (S.page t).lines, 0 ≤ tollRule ε η S t i) ∧
      ∑ i ∈ (S.page t).lines, tollRule ε η S t i = 1
  | 0 => ⟨fun _ _ => (S.page 0).weight_nonneg _, (S.page 0).sum_one⟩
  | t + 1 => by
    obtain ⟨p, o⟩ := rule_facts hε S t
    refine ⟨fun i hi => turn_nonneg hε (S.flows t) p hi, ?_⟩
    rw [← o, ← Finset.sum_fiberwise_of_maps_to (s := (S.page (t + 1)).lines)
      (t := (S.page t).lines) (g := S.back t) fun i hi => (S.flows t).1 i hi]
    exact Finset.sum_congr rfl fun j hj => (turn_adds (S.flows t) _ hj).symm

theorem toll_accounting (hε : 0 ≤ ε) : Accounting (tollRule ε η) where
  nonneg S t := (rule_facts hε S t).1
  sum_one S t := (rule_facts hε S t).2
  parent_sum S t _ hj := turn_adds (S.flows t) _ hj

/-- A step uses only the parents of live labels and the forecasts of live parents. -/
theorem turn_congr (hη : η < 1 / 2) {P Q : Page} {k k' : ℕ → ℕ} (c : Refines k P Q)
    (hk : ∀ i ∈ Q.lines, k i = k' i) {h h' : ℕ → ℝ} (hh : ∀ j ∈ P.lines, h j = h' j) {i : ℕ}
    (hi : i ∈ Q.lines) : turnOdds ε η P Q k h i = turnOdds ε η P Q k' h' i := by
  have pl : plain P Q k h i = plain P Q k' h' i := by
    unfold plain; rw [← hk i hi, hh _ (c.1 i hi)]
  by_cases hb : ∃ b, Tolled η P Q k (k b) b
  · obtain ⟨b, t⟩ := hb
    have t' : Tolled η P Q k' (k b) b := ⟨t.1, (hk b t.1).symm, t.2.2⟩
    rw [odds_toll hη t, odds_toll hη t']
    unfold toll
    rw [← hk i hi, hh _ (parent_mem c t), pl]
  · have hb' : ¬ ∃ b, Tolled η P Q k' (k' b) b := fun ⟨b, t⟩ =>
      hb ⟨b, t.1, rfl, t.2.2.1, by rw [hk b t.1]; exact t.2.2.2⟩
    rw [odds_plain hb, odds_plain hb', pl]

theorem toll_causal (hη : η < 1 / 2) : Causal (tollRule ε η) := by
  intro S S' n p b w
  clear w
  induction n with
  | zero => intro i _; simp only [tollRule, p 0 le_rfl]
  | succ n ih =>
    intro i hi
    change turnOdds ε η _ _ _ _ i = turnOdds ε η _ _ _ _ i
    rw [← p n (by omega), ← p (n + 1) le_rfl]
    exact turn_congr hη (S.flows n) (b n n.lt_succ_self)
      (ih (fun u hu => p u (by omega)) fun u hu => b u (by omega)) hi

/-! ## Two turns against one -/

/-- Two proportional steps compose to a single proportional step. -/
theorem plain_plain (P : Page) {Z Q : Page} (k₁ : ℕ → ℕ) {k₂ : ℕ → ℕ} (c₂ : Refines k₂ Z Q) (h : ℕ → ℝ) {i : ℕ} (hi : i ∈ Q.lines) :
    plain Z Q k₂ (plain P Z k₁ h) i = plain P Q (k₁ ∘ k₂) h i := by
  have := (Z.pos _ (c₂.1 i hi)).ne'
  simp only [plain, Function.comp_apply]
  field_simp

/-- The toll rule and proportional division both give the siblings between `0` and `ε`,
in the same proportions. -/
theorem toll_plain (hε : 0 ≤ ε) (hη : 2 * η ≤ ε) (hη1 : η ≤ 1 / 4) {P Q : Page} {k : ℕ → ℕ} {a b : ℕ} (c : Refines k P Q)
    (ht : Tolled η P Q k a b) {h : ℕ → ℝ} (h0 : 0 ≤ h a) (h1 : h a ≤ 1) {B : Finset ℕ} (hB : B ⊆ Q.lines) :
    |∑ i ∈ B, (toll ε P Q k a b h i - plain P Q k h i)| ≤ ε := by
  classical
  have p0 := P.weight_le_one (parent_mem c ht)
  have q1 := ht.2.2.1
  have q2 := ht.2.2.2
  have Tp : 0 < P.weight a - Q.weight b := by linarith
  have sp : 0 < P.weight a := by linarith
  have np : P.weight a ≠ 0 := (P.pos a (parent_mem c ht)).ne'
  obtain ⟨T, hT⟩ : ∃ T, T = P.weight a - Q.weight b := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = min ε (h a) - h a * (T / P.weight a) := ⟨_, rfl⟩
  have pt : ∀ i ∈ B, toll ε P Q k a b h i - plain P Q k h i =
      (if i = b then -d else 0) + (if i ≠ b ∧ k i = a then d / T * Q.weight i else 0) := by
    intro i _
    subst hd hT
    by_cases i0 : i = b
    · rw [i0]
      simp only [toll, plain, ht.2.1, ite_true, ne_eq, not_true_eq_false, false_and, ite_false, add_zero]
      field_simp
      ring
    · by_cases ki : k i = a
      · have : P.weight a - Q.weight b ≠ 0 := Tp.ne'
        simp only [toll, plain, ki, i0, ite_true, ite_false, ne_eq, not_false_eq_true, and_self, zero_add]
        field_simp
      · simp only [toll, i0, ki, ite_false, ne_eq, not_false_eq_true, and_false, sub_self, add_zero]
  rw [Finset.sum_congr rfl pt, Finset.sum_add_distrib, Finset.sum_ite_eq' B b (fun _ => -d), ← Finset.sum_filter, ← Finset.mul_sum]
  set u := ∑ i ∈ B with i ≠ b ∧ k i = a, Q.weight i with hu
  have u0 : 0 ≤ u := Finset.sum_nonneg fun _ _ => Q.weight_nonneg _
  have u1 : u ≤ T := by
    rw [hT, ← lost c ht]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun _ _ _ => Q.weight_nonneg _
    obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.1 hi)
    exact Finset.mem_erase.2 ⟨h2, Finset.mem_filter.2 ⟨hB h1, h3⟩⟩
  have dε : |d| ≤ ε := by
    have m1 := min_le_left ε (h a)
    have m2 := le_min hε h0
    have r1 : T / P.weight a ≤ ε := by
      rw [div_le_iff₀ sp, hT]; nlinarith
    have r0 : 0 ≤ T / P.weight a := by rw [hT]; positivity
    have := mul_le_mul h1 r1 r0 zero_le_one
    rw [abs_le, hd]; constructor <;> nlinarith
  rw [← hT] at Tp
  have y0 : 0 ≤ u / T := by positivity
  have y1 : u / T ≤ 1 := (div_le_one Tp).2 u1
  rw [show d / T * u = d * (u / T) by ring]
  split_ifs
  · rw [show -d + d * (u / T) = d * (u / T - 1) by ring, abs_mul]
    have : |u / T - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    nlinarith [abs_nonneg d, abs_nonneg (u / T - 1)]
  · rw [zero_add, abs_mul, abs_of_nonneg y0]
    nlinarith [abs_nonneg d]

theorem plain_after_toll {P Z Q : Page} {k₁ k₂ : ℕ → ℕ} {a z b : ℕ} (_c₁ : Refines k₁ P Z) (c₂ : Refines k₂ Z Q) (h : ℕ → ℝ)
    (q0 : b ∈ Q.lines) (k0 : k₂ b = z) (same : Q.weight b = Z.weight z) {i : ℕ} (hi : i ∈ Q.lines) :
    plain Z Q k₂ (toll ε P Z k₁ a z h) i = toll ε P Q (k₁ ∘ k₂) a b h i := by
  have zj := c₂.1 i hi
  have pz := (Z.pos _ zj).ne'
  by_cases i0 : i = b
  · rw [i0] at pz ⊢
    rw [k0] at pz
    simp only [plain, toll, k0, ite_true, same]
    field_simp
  · have j0 := unsplit c₂ q0 k0 same hi i0
    by_cases kj : k₁ (k₂ i) = a
    · simp only [plain, toll, i0, j0, kj, ite_false, ite_true, Function.comp_apply, same]
      field_simp
    · simp only [plain, toll, i0, j0, kj, ite_false, Function.comp_apply]
      field_simp

theorem toll_after_plain {P Z Q : Page} {k₁ k₂ : ℕ → ℕ} {a z b : ℕ} (c₁ : Refines k₁ P Z) (c₂ : Refines k₂ Z Q) (h : ℕ → ℝ)
    (z0 : z ∈ Z.lines) (k0 : k₁ z = a) (same : Z.weight z = P.weight a) (_t₂ : k₂ b = z) {i : ℕ} (hi : i ∈ Q.lines) :
    toll ε Z Q k₂ z b (plain P Z k₁ h) i = toll ε P Q (k₁ ∘ k₂) a b h i := by
  have g0 : plain P Z k₁ h z = h a := by
    have := (P.pos a (by rw [← k0]; exact c₁.1 z z0)).ne'
    simp only [plain, k0, same]; field_simp
  by_cases i0 : i = b
  · simp only [toll, i0, ite_true, g0]
  · by_cases ki : k₂ i = z
    · simp only [toll, i0, ki, ite_false, ite_true, Function.comp_apply, k0, g0, same]
    · have j0 := unsplit c₁ z0 k0 same (c₂.1 i hi) ki
      have pz := (Z.pos _ (c₂.1 i hi)).ne'
      simp only [toll, i0, ki, j0, ite_false, Function.comp_apply, plain]
      field_simp

/-- Compare two charges with one. The survivor loses the second charge. The two groups
of siblings gain amounts `m₁ * α` and `m₂ - m₁ * α`, where `α = T₂ / (T₁ + T₂)`.
Within each group the difference is proportional to weight. Splitting on the sign of
`m₂ - m₁ * α` bounds the error for every event by the larger of `m₂` and `m₁ * α`. -/
theorem toll_toll (hε : 0 ≤ ε) {P Z Q : Page} {k₁ k₂ : ℕ → ℕ} {a z b : ℕ} (c₁ : Refines k₁ P Z) (c₂ : Refines k₂ Z Q)
    (t₁ : Tolled η P Z k₁ a z) (t₂ : Tolled η Z Q k₂ z b) {h : ℕ → ℝ} (h0 : 0 ≤ h a) {A : Finset ℕ} (hA : A ⊆ Q.lines) :
    |∑ i ∈ A, (toll ε Z Q k₂ z b (toll ε P Z k₁ a z h) i - toll ε P Q (k₁ ∘ k₂) a b h i)| ≤ ε := by
  classical
  have p1 := t₁.2.2.2
  have p2 := t₂.2.2.2
  obtain ⟨m₁, hm₁⟩ : ∃ m, m = min ε (h a) := ⟨_, rfl⟩
  obtain ⟨m₂, hm₂⟩ : ∃ m, m = min ε (h a - m₁) := ⟨_, rfl⟩
  obtain ⟨T₁, hT₁⟩ : ∃ T, T = P.weight a - Z.weight z := ⟨_, rfl⟩
  obtain ⟨T₂, hT₂⟩ : ∃ T, T = Z.weight z - Q.weight b := ⟨_, rfl⟩
  have T₁p : 0 < T₁ := by rw [hT₁]; linarith
  have T₂p : 0 < T₂ := by rw [hT₂]; linarith
  have pt : ∀ i ∈ A, toll ε Z Q k₂ z b (toll ε P Z k₁ a z h) i - toll ε P Q (k₁ ∘ k₂) a b h i =
      (if i = b then -m₂ else 0) + (if i ≠ b ∧ k₂ i = z then (m₂ / T₂ - m₁ / (T₁ + T₂)) * Q.weight i else 0) +
      (if k₂ i ≠ z ∧ k₁ (k₂ i) = a then m₁ * (1 / T₁ - 1 / (T₁ + T₂)) * Q.weight i else 0) := by
    intro i hi
    have eT : P.weight a - Q.weight b = T₁ + T₂ := by rw [hT₁, hT₂]; ring
    have T₁₂ : T₁ + T₂ ≠ 0 := by linarith
    by_cases i0 : i = b
    · rw [i0]
      simp only [toll, ite_true, t₂.2.1, ne_eq, not_true_eq_false, false_and, ite_false, add_zero]
      rw [← hm₁, ← hm₂]; ring
    · by_cases ki : k₂ i = z
      · simp only [toll, i0, ki, ite_false, ite_true, Function.comp_apply, t₁.2.1, ne_eq, not_false_eq_true, and_self,
          not_true_eq_false, false_and, add_zero, eT]
        rw [← hm₁, ← hm₂, ← hT₂]
        field_simp
        ring
      · have pz := (Z.pos _ (c₂.1 i (hA hi))).ne'
        by_cases kj : k₁ (k₂ i) = a
        · simp only [toll, i0, ki, kj, ite_false, ite_true, Function.comp_apply, plain, ne_eq, not_false_eq_true, and_self,
            and_false, zero_add, eT]
          rw [← hm₁, ← hT₁]
          field_simp
        · simp only [toll, i0, ki, kj, ite_false, Function.comp_apply, plain, ne_eq, not_false_eq_true, and_false, add_zero]
          field_simp
          ring
  rw [Finset.sum_congr rfl pt, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' A b (fun _ => -m₂),
    ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.mul_sum, ← Finset.mul_sum]
  obtain ⟨U₂, hU₂⟩ : ∃ U, U = ∑ i ∈ A with i ≠ b ∧ k₂ i = z, Q.weight i := ⟨_, rfl⟩
  obtain ⟨U₁, hU₁⟩ : ∃ U, U = ∑ i ∈ A with k₂ i ≠ z ∧ k₁ (k₂ i) = a, Q.weight i := ⟨_, rfl⟩
  rw [← hU₂, ← hU₁]
  have U₂0 : 0 ≤ U₂ := by rw [hU₂]; exact Finset.sum_nonneg fun _ _ => Q.weight_nonneg _
  have U₁0 : 0 ≤ U₁ := by rw [hU₁]; exact Finset.sum_nonneg fun _ _ => Q.weight_nonneg _
  have er : (Q.lines.filter fun i => k₂ i = z).erase b = Q.lines.filter fun i => i ≠ b ∧ k₂ i = z := by
    ext i; simp only [Finset.mem_erase, Finset.mem_filter]; tauto
  have l2 := lost c₂ t₂
  rw [er] at l2
  have U₂1 : U₂ ≤ T₂ := by
    rw [hT₂, ← l2, hU₂]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hA) fun _ _ _ => Q.weight_nonneg _
  have U₁1 : U₁ ≤ T₁ := by
    have whole := (refines_comp c₁ c₂).2 a (parent_mem c₁ t₁)
    have split : ∑ i ∈ Q.lines with (k₁ ∘ k₂) i = a, Q.weight i = Q.weight b +
        ∑ i ∈ Q.lines with i ≠ b ∧ k₂ i = z, Q.weight i + ∑ i ∈ Q.lines with k₂ i ≠ z ∧ k₁ (k₂ i) = a, Q.weight i := by
      rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, show Q.weight b = ∑ i ∈ Q.lines, if i = b then Q.weight i else 0 by
        rw [Finset.sum_ite_eq' Q.lines b (fun i => Q.weight i), ite_eq_left t₂.1], ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases i0 : i = b
      · rw [i0]; simp [t₂.2.1, t₁.2.1]
      · by_cases ki : k₂ i = z
        · simp [i0, ki, t₁.2.1]
        · simp [i0, ki]
    have sub : U₁ ≤ ∑ i ∈ Q.lines with k₂ i ≠ z ∧ k₁ (k₂ i) = a, Q.weight i := by
      rw [hU₁]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hA) fun _ _ _ => Q.weight_nonneg _
    rw [hT₁]
    linarith
  have hc1 : 0 ≤ m₁ ∧ m₁ ≤ ε := by rw [hm₁]; exact ⟨le_min hε h0, min_le_left _ _⟩
  have hc2 : 0 ≤ m₂ ∧ m₂ ≤ ε := by
    rw [hm₂]; exact ⟨le_min hε (by rw [hm₁]; linarith [min_le_right ε (h a)]), min_le_left _ _⟩
  have x0 : 0 ≤ U₂ / T₂ := by positivity
  have x1 : U₂ / T₂ ≤ 1 := (div_le_one T₂p).2 U₂1
  have y0 : 0 ≤ U₁ / T₁ := by positivity
  have y1 : U₁ / T₁ ≤ 1 := (div_le_one T₁p).2 U₁1
  have α0 : 0 ≤ T₂ / (T₁ + T₂) := by positivity
  have α1 : T₂ / (T₁ + T₂) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have f1 : (m₂ / T₂ - m₁ / (T₁ + T₂)) * U₂ = (m₂ - m₁ * (T₂ / (T₁ + T₂))) * (U₂ / T₂) := by
    have : T₁ + T₂ ≠ 0 := by linarith
    field_simp
  have f2 : m₁ * (1 / T₁ - 1 / (T₁ + T₂)) * U₁ = m₁ * (T₂ / (T₁ + T₂)) * (U₁ / T₁) := by
    have : T₁ + T₂ ≠ 0 := by linarith
    field_simp; ring
  rw [f1, f2]
  generalize U₂ / T₂ = x at x0 x1 ⊢
  generalize U₁ / T₁ = y at y0 y1 ⊢
  generalize T₂ / (T₁ + T₂) = α at α0 α1 ⊢
  have ca : 0 ≤ m₁ * α ∧ m₁ * α ≤ ε := ⟨mul_nonneg hc1.1 α0, by nlinarith⟩
  rw [abs_le]
  have q0 := mul_nonneg ca.1 y0
  have q1 := mul_le_of_le_one_right ca.1 y1
  rcases le_total (m₁ * α) m₂ with hh | hh
  · have p0 := mul_nonneg (sub_nonneg.2 hh) x0
    have p1 := mul_le_of_le_one_right (sub_nonneg.2 hh) x1
    split_ifs <;> constructor <;> linarith
  · have p0 := mul_nonneg (sub_nonneg.2 hh) x0
    have p1 := mul_le_of_le_one_right (sub_nonneg.2 hh) x1
    have e : (m₂ - m₁ * α) * x = -((m₁ * α - m₂) * x) := by ring
    rw [e]
    split_ifs <;> constructor <;> linarith

theorem tolled_comp {P Z Q : Page} {k₁ k₂ : ℕ → ℕ} {a z b : ℕ} (t₁ : Tolled η P Z k₁ a z) (t₂ : Tolled η Z Q k₂ z b) :
    Tolled η P Q (k₁ ∘ k₂) a b :=
  ⟨t₂.1, by simp [t₂.2.1, t₁.2.1], t₂.2.2.1, t₂.2.2.2.trans t₁.2.2.2⟩

/-- **Two turns against one, for every turn.** -/
theorem short_kernel (hε : 0 ≤ ε) (hη : 2 * η ≤ ε) (hη1 : η ≤ 1 / 4) {P Z Q : Page} {k₁ k₂ : ℕ → ℕ} (c₁ : Refines k₁ P Z)
    (c₂ : Refines k₂ Z Q) {h : ℕ → ℝ} (h0 : ∀ j ∈ P.lines, 0 ≤ h j) (h1 : ∀ j ∈ P.lines, h j ≤ 1) {A : Finset ℕ} (hA : A ⊆ Q.lines) :
    |∑ i ∈ A, turnOdds ε η Z Q k₂ (turnOdds ε η P Z k₁ h) i - ∑ i ∈ A, turnOdds ε η P Q (k₁ ∘ k₂) h i| ≤ ε := by
  classical
  have hη2 : η < 1 / 2 := by linarith
  have c₁₂ := refines_comp c₁ c₂
  rw [← Finset.sum_sub_distrib]
  by_cases t₁ : ∃ z, Tolled η P Z k₁ (k₁ z) z
  · obtain ⟨z, t₁⟩ := t₁
    rw [odds_toll hη2 t₁]
    by_cases t₂ : ∃ b, Tolled η Z Q k₂ (k₂ b) b
    · obtain ⟨b, t₂⟩ := t₂
      have e : k₂ b = z := big_unique hη2 Z (c₂.1 b t₂.1) t₁.1 (t₂.2.2.1.trans (c₂.weight_le t₂.1)) t₁.2.2.1
      rw [e] at t₂
      have t₁₂ := tolled_comp t₁ t₂
      rw [odds_toll hη2 t₂, odds_toll hη2 t₁₂]
      exact toll_toll hε c₁ c₂ t₁ t₂ (h0 _ (parent_mem c₁ t₁)) hA
    · rw [odds_plain t₂]
      by_cases t₁₂ : ∃ b, Tolled η P Q (k₁ ∘ k₂) ((k₁ ∘ k₂) b) b
      · obtain ⟨b, t₁₂⟩ := t₁₂
        have e : k₂ b = z := big_unique hη2 Z (c₂.1 b t₁₂.1) t₁.1 (t₁₂.2.2.1.trans (c₂.weight_le t₁₂.1)) t₁.2.2.1
        have sz : Q.weight b ≤ Z.weight z := by rw [← e]; exact c₂.weight_le t₁₂.1
        have same : Q.weight b = Z.weight z := by
          refine le_antisymm sz (not_lt.1 fun hlt => t₂ ⟨b, t₁₂.1, rfl, t₁₂.2.2.1, ?_⟩)
          rw [e]; exact hlt
        have a12 : (k₁ ∘ k₂) b = k₁ z := by simp [e]
        rw [a12] at t₁₂
        rw [odds_toll hη2 t₁₂]
        rw [Finset.sum_congr rfl fun i hi => sub_eq_zero.2 (plain_after_toll c₁ c₂ h t₁₂.1 e same (hA hi))]
        simpa using hε
      · rw [odds_plain t₁₂]
        rw [Finset.sum_congr rfl fun i hi => show plain Z Q k₂ (toll ε P Z k₁ (k₁ z) z h) i - plain P Q (k₁ ∘ k₂) h i =
          plain Z Q k₂ (fun j => toll ε P Z k₁ (k₁ z) z h j - plain P Z k₁ h j) i by
            rw [← plain_plain P k₁ c₂ h (hA hi)]; simp only [plain]; ring]
        exact plain_contracts c₂ _ (fun B hB => toll_plain hε hη hη1 c₁ t₁ (h0 _ (parent_mem c₁ t₁))
          (h1 _ (parent_mem c₁ t₁)) hB) hA
  · rw [odds_plain t₁]
    by_cases t₂ : ∃ b, Tolled η Z Q k₂ (k₂ b) b
    · obtain ⟨b, t₂⟩ := t₂
      have z0 := c₂.1 b t₂.1
      by_cases t₁₂ : ∃ b, Tolled η P Q (k₁ ∘ k₂) ((k₁ ∘ k₂) b) b
      · obtain ⟨b', t₁₂⟩ := t₁₂
        have e : b' = b := big_unique hη2 Q t₁₂.1 t₂.1 t₁₂.2.2.1 t₂.2.2.1
        rw [e] at t₁₂
        have sz : Z.weight (k₂ b) ≤ P.weight ((k₁ ∘ k₂) b) := c₁.weight_le z0
        have same : Z.weight (k₂ b) = P.weight ((k₁ ∘ k₂) b) :=
          le_antisymm sz (not_lt.1 fun hlt => t₁ ⟨k₂ b, z0, rfl, by linarith [t₂.2.2.1, t₂.2.2.2], hlt⟩)
        rw [odds_toll hη2 t₂, odds_toll hη2 t₁₂]
        rw [Finset.sum_congr rfl fun i hi => sub_eq_zero.2
          (toll_after_plain (a := (k₁ ∘ k₂) b) c₁ c₂ h z0 rfl same rfl (hA hi))]
        simpa using hε
      · rw [odds_toll hη2 t₂, odds_plain t₁₂]
        rw [Finset.sum_congr rfl fun i hi => show toll ε Z Q k₂ (k₂ b) b (plain P Z k₁ h) i - plain P Q (k₁ ∘ k₂) h i =
          toll ε Z Q k₂ (k₂ b) b (plain P Z k₁ h) i - plain Z Q k₂ (plain P Z k₁ h) i by rw [plain_plain P k₁ c₂ h (hA hi)]]
        have m := c₁.1 _ z0
        have r := c₁.weight_le z0
        have q0 : 0 ≤ plain P Z k₁ h (k₂ b) := mul_nonneg (h0 _ m) (ratio_nonneg _ _ _ _)
        have q1 : plain P Z k₁ h (k₂ b) ≤ 1 := by
          have a : Z.weight (k₂ b) / P.weight (k₁ (k₂ b)) ≤ 1 := (div_le_one (P.pos _ m)).2 r
          have b' : 0 ≤ Z.weight (k₂ b) / P.weight (k₁ (k₂ b)) := ratio_nonneg _ _ _ _
          have := mul_le_mul (h1 _ m) a b' zero_le_one
          simp only [plain]; linarith
        exact toll_plain hε hη hη1 c₂ t₂ q0 q1 hA
    · rw [odds_plain t₂]
      by_cases t₁₂ : ∃ b, Tolled η P Q (k₁ ∘ k₂) ((k₁ ∘ k₂) b) b
      · obtain ⟨b, t₁₂⟩ := t₁₂
        rw [odds_toll hη2 t₁₂]
        rw [Finset.sum_congr rfl fun i hi => show plain Z Q k₂ (plain P Z k₁ h) i - toll ε P Q (k₁ ∘ k₂) ((k₁ ∘ k₂) b) b h i =
          -(toll ε P Q (k₁ ∘ k₂) ((k₁ ∘ k₂) b) b h i - plain P Q (k₁ ∘ k₂) h i) by rw [plain_plain P k₁ c₂ h (hA hi)]; ring,
          Finset.sum_neg_distrib, abs_neg]
        exact toll_plain hε hη hη1 c₁₂ t₁₂ (h0 _ (parent_mem c₁₂ t₁₂)) (h1 _ (parent_mem c₁₂ t₁₂)) hA
      · rw [odds_plain t₁₂]
        rw [Finset.sum_congr rfl fun i hi => sub_eq_zero.2 (plain_plain P k₁ c₂ h (hA hi))]
        simpa using hε

theorem toll_skip (hε : 0 ≤ ε) (hη : 2 * η ≤ ε) (hη1 : η ≤ 1 / 4) (τ : ℝ) :
    SkipBound τ ε (tollRule ε η) := by
  intro S n _ A hA
  have facts := rule_facts (η := η) hε S n
  have e2 : ∀ i ∈ A, tollRule ε η (S.skip n) (n + 1) i = turnOdds ε η (S.page n) (S.page (n + 2))
      (S.back n ∘ S.back (n + 1)) (tollRule ε η S n) i := by
    intro i hi
    change turnOdds ε η ((S.skip n).page n) ((S.skip n).page (n + 1)) ((S.skip n).back n)
      (tollRule ε η (S.skip n) n) i = _
    have s0 : (S.skip n).page n = S.page n := ite_eq_left le_rfl
    have s1 : (S.skip n).page (n + 1) = S.page (n + 2) := ite_eq_right (by omega)
    have s2 : (S.skip n).back n = S.back n ∘ S.back (n + 1) := by simp [History.skip]
    rw [s0, s1, s2]
    refine turn_congr (by linarith) (refines_comp (S.flows n) (S.flows (n + 1))) (fun _ _ => rfl)
      (fun j hj => ?_) (hA hi)
    refine toll_causal (by linarith) _ _ n (fun u hu => ite_eq_left hu) (fun u hu i _ => ?_)
      (fun u hu => ite_eq_left hu.le) j (by rwa [s0])
    rw [show (S.skip n).back u = S.back u from ite_eq_left hu]
  rw [Finset.sum_congr rfl e2]
  refine short_kernel hε hη hη1 (S.flows n) (S.flows (n + 1)) facts.1 (fun j hj => ?_) hA
  rw [← facts.2]
  exact Finset.single_le_sum (f := fun i => tollRule ε η S n i) facts.1 hj

end ForecastBound
