/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Forecast.Tolls

/-!
# `n * ε` can't be improved

A history that starts with the single outcome `0`. At each of the first `n` steps a sliver of weight
`s` splits off from it, and after that nothing changes. Under the toll rule the outcome `0` pays
`ε` at every one of the `n` steps, although it hardly loses weight.
-/

@[expose] public section

namespace ForecastBound

variable {ε η s : ℝ}

/-- The weights after `j` slivers: outcome `0` has `1 - j * s`, each sliver has `s`. -/
noncomputable def slv (s : ℝ) (j m : ℕ) : ℝ := if m = 0 then 1 - j * s else s

theorem slv_pos (h0 : 0 < s) {j : ℕ} (hj : (j : ℝ) * s < 1) (m : ℕ) : 0 < slv s j m := by
  unfold slv; split_ifs <;> linarith

noncomputable def sliverPage (h0 : 0 < s) (j : ℕ) (hj : (j : ℝ) * s < 1) : Page where
  lines := Finset.range (j + 1)
  weight m := if m ∈ Finset.range (j + 1) then slv s j m else 0
  pos m hm := by rw [ite_eq_left hm]; exact slv_pos h0 hj m
  zero_out m hm := ite_eq_right hm
  sum_one := by
    rw [Finset.sum_congr rfl fun m hm => ite_eq_left hm, Finset.sum_range_succ']
    simp [slv]

theorem sliver_weight (h0 : 0 < s) {j : ℕ} (hj : (j : ℝ) * s < 1) {m : ℕ} (hm : m < j + 1) :
    (sliverPage h0 j hj).weight m = slv s j m := ite_eq_left (Finset.mem_range.2 hm)

theorem min_bound (h0 : 0 < s) {n : ℕ} (hn : (n : ℝ) * s < 1) (t : ℕ) :
    ((min t n : ℕ) : ℝ) * s < 1 := by
  have : ((min t n : ℕ) : ℝ) ≤ n := by exact_mod_cast min_le_right t n
  nlinarith

theorem sliver_refines (h0 : 0 < s) {n : ℕ} (hn : (n : ℝ) * s < 1) (t : ℕ) :
    Refines (fun i => if i = t + 1 then 0 else i) (sliverPage h0 (min t n) (min_bound h0 hn t))
      (sliverPage h0 (min (t + 1) n) (min_bound h0 hn (t + 1))) := by
  rcases Nat.lt_or_ge t n with ht | ht
  · -- the outcome `t + 1` splits off from `0`
    have e0 : min t n = t := by omega
    have e1 : min (t + 1) n = t + 1 := by omega
    refine ⟨fun i hi => ?_, fun m hm => ?_⟩
    · simp only [sliverPage, Finset.mem_range] at hi ⊢
      split_ifs <;> omega
    · have hm' : m < min t n + 1 := Finset.mem_range.1 hm
      rw [sliver_weight h0 _ hm', Finset.sum_filter]
      change _ = ∑ i ∈ Finset.range (min (t + 1) n + 1), _
      rw [Finset.sum_congr rfl fun i hi => show
        (if (if i = t + 1 then 0 else i) = m then
          (sliverPage h0 (min (t + 1) n) (min_bound h0 hn (t + 1))).weight i else 0) =
        if (if i = t + 1 then 0 else i) = m then slv s (min (t + 1) n) i else 0 by
          rw [sliver_weight h0 _ (Finset.mem_range.1 hi)]]
      rw [e1, e0, Finset.sum_range_succ,
        Finset.sum_congr rfl fun i hi => show
          (if (if i = t + 1 then 0 else i) = m then slv s (t + 1) i else 0) =
          if i = m then slv s (t + 1) i else 0 by
            rw [ite_eq_right (show ¬ i = t + 1 by simp at hi; omega)],
        Finset.sum_ite_eq']
      rw [ite_eq_left (Finset.mem_range.2 (by omega : m < t + 1))]
      by_cases m0 : m = 0
      · subst m0
        simp [slv]
        ring
      · simp [slv, m0, Ne.symm m0]
  · -- nothing changes
    have e0 : min t n = n := by omega
    have e1 : min (t + 1) n = n := by omega
    have live : ∀ i ∈ Finset.range (n + 1), (if i = t + 1 then 0 else i) = i := fun i hi =>
      ite_eq_right (by simp at hi; omega)
    refine ⟨fun i hi => ?_, fun m hm => ?_⟩
    · simp only [sliverPage, Finset.mem_range] at hi ⊢
      split_ifs <;> omega
    · have hm' : m < min t n + 1 := Finset.mem_range.1 hm
      rw [sliver_weight h0 _ hm', Finset.sum_filter]
      change _ = ∑ i ∈ Finset.range (min (t + 1) n + 1), _
      rw [Finset.sum_congr rfl fun i hi => show
        (if (if i = t + 1 then 0 else i) = m then
          (sliverPage h0 (min (t + 1) n) (min_bound h0 hn (t + 1))).weight i else 0) =
        if i = m then slv s (min (t + 1) n) i else 0 by
          rw [sliver_weight h0 _ (Finset.mem_range.1 hi), live i (by rwa [e1] at hi)],
        Finset.sum_ite_eq', e1, e0, ite_eq_left (Finset.mem_range.2 (by omega))]

/-- The history that sheds `n` slivers, one at each step. -/
noncomputable def sliverHistory (h0 : 0 < s) (n : ℕ) (hn : (n : ℝ) * s < 1) : History where
  page t := sliverPage h0 (min t n) (min_bound h0 hn t)
  back t i := if i = t + 1 then 0 else i
  flows t := sliver_refines h0 hn t
  wait _ := 1
  wait_pos _ := one_pos

theorem sliver_zero (h0 : 0 < s) {n : ℕ} (hn : (n : ℝ) * s < 1) {t : ℕ} (ht : t ≤ n) :
    ((sliverHistory h0 n hn).page t).weight 0 = 1 - t * s := by
  change (sliverPage h0 (min t n) (min_bound h0 hn t)).weight 0 = _
  rw [sliver_weight h0 _ (by omega), min_eq_left ht]
  simp [slv]

theorem sliver_ancestor (h0 : 0 < s) (n : ℕ) (hn : (n : ℝ) * s < 1) :
    ∀ t, ancestor (sliverHistory h0 n hn) t 0 = 0
  | 0 => rfl
  | t + 1 => by
    change ancestor (sliverHistory h0 n hn) t (if 0 = t + 1 then 0 else 0) = 0
    simp only [ite_self]; exact sliver_ancestor h0 n hn t

theorem sliver_tolls (h0 : 0 < s) (n : ℕ) (hn : (n : ℝ) * s < 1) (hε : 0 ≤ ε) (hη : η < 1 / 2)
    (hnε : n * ε ≤ 1) (hηn : n * s ≤ η) :
    ∀ t ≤ n, tollRule ε η (sliverHistory h0 n hn) t 0 = 1 - t * ε
  | 0, h => by
    change ((sliverHistory h0 n hn).page 0).weight 0 = _
    rw [sliver_zero h0 hn h]; simp
  | t + 1, ht => by
    have ih := sliver_tolls h0 n hn hε hη hnε hηn t (by omega)
    have le : ((t + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast ht
    have tol : Tolled η ((sliverHistory h0 n hn).page t) ((sliverHistory h0 n hn).page (t + 1))
        ((sliverHistory h0 n hn).back t) 0 0 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · change 0 ∈ Finset.range (min (t + 1) n + 1); simp
      · change (if 0 = t + 1 then 0 else 0) = 0; simp
      · rw [sliver_zero h0 hn ht]; nlinarith
      · rw [sliver_zero h0 hn ht, sliver_zero h0 hn (by omega)]; push_cast; linarith
    change turnOdds ε η _ _ _ (tollRule ε η (sliverHistory h0 n hn) t) 0 = _
    rw [odds_toll hη tol]
    simp only [toll, ite_true, ih]
    have : ((t + 1 : ℕ) : ℝ) * ε ≤ 1 := by nlinarith
    push_cast at this ⊢
    rw [min_eq_left (by linarith)]
    ring

/-- **The bound is sharp.** For each `n` there is a rule that meets the conditions and errs by as
close to `n * ε` as you like after `n` steps. -/
theorem many_steps_sharp (n : ℕ) {ε δ : ℝ} (hε : 0 < ε) (hn : (n : ℝ) * ε ≤ 1) (hδ : 0 < δ) :
    ∃ r S G, Accounting r ∧ Causal r ∧ (∀ τ > 0, SkipBound τ ε r) ∧ G ⊆ (S.page n).lines ∧
      (n : ℝ) * ε - δ ≤ |∑ i ∈ G, r S n i - ∑ i ∈ G, propagated r S n i| := by
  set η := min (ε / 2) (1 / 4) with hη
  have η0 : 0 < η := lt_min (by linarith) (by norm_num)
  have η1 : 2 * η ≤ ε := by have := min_le_left (ε / 2) (1 / 4); linarith
  have η2 : η ≤ 1 / 4 := min_le_right _ _
  set s := min η δ / (n + 1) with hs
  have m0 : 0 < min η δ := lt_min η0 hδ
  have h0 : 0 < s := by positivity
  have small : (n : ℝ) * s ≤ min η δ := by
    rw [hs, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  have hn' : (n : ℝ) * s < 1 := by linarith [min_le_left η δ]
  have tolls := sliver_tolls h0 n hn' hε.le (by linarith) hn (small.trans (min_le_left _ _))
  refine ⟨tollRule ε η, sliverHistory h0 n hn', {0}, toll_accounting hε.le,
    toll_causal (by linarith), fun τ _ => toll_skip hε.le η1 η2 τ, ?_, ?_⟩
  · rw [Finset.singleton_subset_iff]
    change 0 ∈ Finset.range (min n n + 1); simp
  · rw [Finset.sum_singleton, Finset.sum_singleton]
    have g : propagated (tollRule ε η) (sliverHistory h0 n hn') n 0 = 1 - n * s := by
      unfold propagated
      rw [sliver_ancestor, tolls 0 (Nat.zero_le _), sliver_zero h0 hn' le_rfl,
        sliver_zero h0 hn' (Nat.zero_le _)]
      simp
    rw [tolls n le_rfl, g]
    have : (n : ℝ) * s ≤ δ := small.trans (min_le_right _ _)
    calc (n : ℝ) * ε - δ ≤ (1 - n * s) - (1 - n * ε) := by linarith
      _ ≤ |1 - n * ε - (1 - n * s)| := by rw [abs_sub_comm]; exact le_abs_self _

end ForecastBound
