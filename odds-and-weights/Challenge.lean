/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic

/-! # Sharp Forecast Bounds and the Effect of an Outcome Cap
A `Page` lists finitely many live outcomes with positive weights summing to `1`. A `History` is a
sequence of refining pages with positive waits. Unchanged pages and relabellings are allowed.
`Accounting`: nonnegative probabilities summing to `1` and back to each parent. `Causal`: arrival
forecasts use only pages `0..n`, live parent maps `< n`, and waits `< n`. `SkipBound τ ε`: skipping
any interior stage of duration `τ` moves no event on the next page by more than `ε`.
The second theorem restricts the histories used in all three conditions to a fixed width bound. -/

@[expose] public section
namespace ForecastBound
/-- A finite set of live outcomes with strictly positive weights summing to `1`. -/
@[ext] structure Page where
  lines : Finset ℕ
  weight : ℕ → ℝ
  pos : ∀ i ∈ lines, 0 < weight i
  zero_out : ∀ i ∉ lines, weight i = 0
  sum_one : ∑ i ∈ lines, weight i = 1
/-- Page `Q` refines `P` via `g`: children land in `P` and child weights add up to each parent. -/
def Refines (g : ℕ → ℕ) (P Q : Page) : Prop :=
  (∀ i ∈ Q.lines, g i ∈ P.lines) ∧
    ∀ j ∈ P.lines, P.weight j = ∑ i ∈ Q.lines with g i = j, Q.weight i
theorem refines_comp {g k : ℕ → ℕ} {P Q R : Page}
    (h1 : Refines g P Q) (h2 : Refines k Q R) : Refines (g ∘ k) P R := by
  classical
  refine ⟨fun i hi => h1.1 _ (h2.1 i hi), fun j hj => (h1.2 j hj).trans ?_⟩
  rw [Finset.sum_congr rfl fun q hq => h2.2 q (Finset.mem_filter.1 hq).1,
    ← Finset.sum_fiberwise_of_maps_to (g := k) (s := R.lines.filter fun i => (g ∘ k) i = j)
      (t := Q.lines.filter fun q => g q = j)
      (fun i hi => by rw [Finset.mem_filter] at hi ⊢; exact ⟨h2.1 i hi.1, hi.2⟩)]
  refine Finset.sum_congr rfl fun q hq => Finset.sum_congr (Finset.ext fun i => ?_) fun _ _ => rfl
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Function.comp_apply]
  exact ⟨fun h => ⟨⟨h.1, h.2.symm ▸ (Finset.mem_filter.1 hq).2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

/-- A sequence of refining pages with a positive wait at each stage. -/
structure History where
  page : ℕ → Page
  back : ℕ → ℕ → ℕ
  flows : ∀ t, Refines (back t) (page t) (page (t + 1))
  wait : ℕ → ℝ
  wait_pos : ∀ t, 0 < wait t
/-- Delete interior stage `n + 1`, dropping its wait and composing its parent maps. -/
def History.skip (S : History) (n : ℕ) : History where
  page u := if u ≤ n then S.page u else S.page (u + 1)
  back u := if u < n then S.back u else if u = n then S.back n ∘ S.back (n + 1) else S.back (u + 1)
  flows u := by
    rcases lt_trichotomy u n with h | rfl | h
    · simpa [h, h.le, Nat.succ_le_of_lt h] using S.flows u
    · simpa [Nat.not_succ_le_self u] using refines_comp (S.flows u) (S.flows (u + 1))
    · simpa [Nat.not_lt_of_ge h.le, h.ne', Nat.not_le_of_lt h, Nat.not_le_of_lt (Nat.lt_succ_of_lt h)] using S.flows (u + 1)
  wait u := if u ≤ n then S.wait u else S.wait (u + 1)
  wait_pos u := by split_ifs <;> exact S.wait_pos _

/-- Probabilities on every page are nonnegative, sum to `1`, and add back to each parent. -/
structure Accounting (r : History → ℕ → ℕ → ℝ) : Prop where
  nonneg : ∀ S t, ∀ i ∈ (S.page t).lines, 0 ≤ r S t i
  sum_one : ∀ S t, ∑ i ∈ (S.page t).lines, r S t i = 1
  parent_sum : ∀ S t, ∀ j ∈ (S.page t).lines,
    r S t j = ∑ i ∈ (S.page (t + 1)).lines with S.back t i = j, r S (t + 1) i

/-- Arrival-time causality: the forecast at `n` uses only pages `0..n`, live maps and waits `< n`. -/
def Causal (r : History → ℕ → ℕ → ℝ) : Prop :=
  ∀ S S' n, (∀ u ≤ n, S.page u = S'.page u) →
    (∀ u < n, ∀ i ∈ (S.page (u + 1)).lines, S.back u i = S'.back u i) →
    (∀ u < n, S.wait u = S'.wait u) → ∀ i ∈ (S.page n).lines, r S n i = r S' n i

/-- Skipping any interior stage of duration `τ` moves no next-page event by more than `ε`. -/
def SkipBound (τ ε : ℝ) (r : History → ℕ → ℕ → ℝ) : Prop :=
  ∀ S n, S.wait (n + 1) = τ → ∀ G ⊆ (S.page (n + 2)).lines,
    |∑ i ∈ G, r S (n + 2) i - ∑ i ∈ G, r (S.skip n) (n + 1) i| ≤ ε

/-- The current parent's forecast times the child's fraction of its weight. -/
noncomputable def proportional (r : History → ℕ → ℕ → ℝ) (S : History) (n i : ℕ) : ℝ :=
  r S n (S.back n i) * ((S.page (n + 1)).weight i / (S.page n).weight (S.back n i))
/-- Follow the parent maps from label `i` at time `n` to its label at time zero. -/
def ancestor (S : History) : ℕ → ℕ → ℕ
  | 0, i => i
  | n + 1, i => ancestor S n (S.back n i)
/-- The initial ancestor's forecast times the descendant's fraction of its weight. -/
noncomputable def propagated (r : History → ℕ → ℕ → ℝ) (S : History) (n i : ℕ) : ℝ :=
  r S 0 (ancestor S n i) * ((S.page n).weight i / (S.page 0).weight (ancestor S n i))

/-- **Sharp forecast bound:** one-step error `≤ ε`, `n`-step error `≤ n * ε`, and optimality. -/
theorem sharp_forecast_bound :
    (∀ r τ ε, 0 < τ → 0 ≤ ε → Accounting r → Causal r → SkipBound τ ε r →
      ∀ S n G, G ⊆ (S.page (n + 1)).lines → |∑ i ∈ G, r S (n + 1) i - ∑ i ∈ G, proportional r S n i| ≤ ε) ∧
    (∀ r τ ε, 0 < τ → 0 ≤ ε → Accounting r → Causal r → SkipBound τ ε r →
      ∀ S n G, G ⊆ (S.page n).lines → |∑ i ∈ G, r S n i - ∑ i ∈ G, propagated r S n i| ≤ n * ε) ∧
    (∀ (n : ℕ) (ε δ : ℝ), 1 ≤ n → 0 < ε → (n : ℝ) * ε ≤ 1 → 0 < δ →
      ∃ r S G, Accounting r ∧ Causal r ∧ (∀ τ > 0, SkipBound τ ε r) ∧ G ⊆ (S.page n).lines ∧
        (n : ℝ) * ε - δ ≤ |∑ i ∈ G, r S n i - ∑ i ∈ G, propagated r S n i|) := by
  sorry

/-- Every page has at most `D` live labels. The labels themselves can be arbitrarily large. -/
def Fits (D : ℕ) (S : History) : Prop := ∀ n, (S.page n).lines.card ≤ D

/-- Accounting and arrival causality on the domain of histories that fit. -/
structure Capped (D : ℕ) (r : History → ℕ → ℕ → ℝ) : Prop where
  nonneg : ∀ S, Fits D S → ∀ t, ∀ i ∈ (S.page t).lines, 0 ≤ r S t i
  sum_one : ∀ S, Fits D S → ∀ t, ∑ i ∈ (S.page t).lines, r S t i = 1
  parent_sum : ∀ S, Fits D S → ∀ t, ∀ j ∈ (S.page t).lines,
    r S t j = ∑ i ∈ (S.page (t + 1)).lines with S.back t i = j, r S (t + 1) i
  causal : ∀ S T, Fits D S → Fits D T → ∀ n, (∀ u ≤ n, S.page u = T.page u) →
    (∀ u < n, ∀ i ∈ (S.page (u + 1)).lines, S.back u i = T.back u i) →
    (∀ u < n, S.wait u = T.wait u) → ∀ i ∈ (S.page n).lines, r S n i = r T n i

/-- Deleting a stage with wait `d` preserves all next-page events on histories that fit. -/
def ExactAt (D : ℕ) (d : ℝ) (r : History → ℕ → ℕ → ℝ) : Prop :=
  ∀ S, Fits D S → ∀ n, S.wait (n + 1) = d → ∀ G ⊆ (S.page (n + 2)).lines,
    (∑ i ∈ G, r S (n + 2) i) = ∑ i ∈ G, r (S.skip n) (n + 1) i

/-- Change just the wait at stage `t`. -/
def History.retime (S : History) (t : ℕ) (d : ℝ) (hd : 0 < d) : History where
  page := S.page
  back := S.back
  flows := S.flows
  wait u := if u = t then d else S.wait u
  wait_pos u := by split_ifs <;> first | exact hd | exact S.wait_pos _

/-- As one interior wait decreases to zero, each next-page forecast tends to its skipped value. -/
def Vanishing (D : ℕ) (r : History → ℕ → ℕ → ℝ) : Prop :=
  ∀ S, Fits D S → ∀ n, ∀ i ∈ (S.page (n + 2)).lines, ∀ η : ℝ, 0 < η →
    ∃ b : ℝ, 0 < b ∧ ∀ d : ℝ, ∀ hd : 0 < d, d < b →
      |r (S.retime (n + 1) d hd) (n + 2) i - r (S.skip n) (n + 1) i| < η

/-- A singleton start, then a page one place short of capacity, then a full page.
After wait `d`, parent 0 of weight `M` has child 1 of weight `x`. -/
def Fork (D : ℕ) (M x d : ℝ) (S : History) : Prop :=
  Fits D S ∧ (S.page 0).lines = {0} ∧ (S.page 1).lines.card + 1 = D ∧
  (S.page 2).lines.card = D ∧ S.wait 1 = d ∧ 0 ∈ (S.page 1).lines ∧
  1 ∈ (S.page 2).lines ∧ S.back 1 1 = 0 ∧ (S.page 1).weight 0 = M ∧ (S.page 2).weight 1 = x

/-- Two spare places force proportional division. With one spare place ties are fixed,
but any share is possible at an unequal fork. From a singleton, testing all waits at
the last fork characterizes tracking weights. One exempt positive wait can break it. -/
theorem capped_forecast_bound (D : ℕ) (hD : 3 ≤ D) :
    (∀ r, Capped D r → (Vanishing D r ∨ ∃ τ > 0, ExactAt D τ r) →
      ∀ S, Fits D S → ∀ n, ∀ i ∈ (S.page (n + 1)).lines,
        ((S.page n).lines.card + 2 ≤ D ∨
         2 * (S.page (n + 1)).weight i = (S.page n).weight (S.back n i)) →
        r S (n + 1) i = proportional r S n i) ∧
    (∀ τ M x : ℝ, 0 < τ → 0 < M → M < 1 → 0 < x → x < M → 2 * x ≠ M →
      ∃ S, Fork D M x (τ / 2) S ∧ ∀ p : ℝ, 0 ≤ p → p ≤ M →
        ∃ r, Capped D r ∧ ExactAt D τ r ∧ Vanishing D r ∧ r S 1 0 = M ∧ r S 2 1 = p) ∧
    (∀ r, Capped D r → (Vanishing D r ∨ ∃ τ > 0, ExactAt D τ r) →
      ((∀ S, Fits D S → (S.page 0).lines.card = 1 → ∀ n,
        (S.page (n + 1)).lines.card + 1 = D → (S.page (n + 2)).lines.card = D →
        ∀ i ∈ (S.page (n + 2)).lines, r S (n + 2) i = r (S.skip n) (n + 1) i) ↔
       (∀ S, Fits D S → (S.page 0).lines.card = 1 → ∀ n, ∀ i ∈ (S.page n).lines,
        r S n i = (S.page n).weight i))) ∧
    (∀ a M x : ℝ, 0 < a → 0 < M → M < 1 → M / 2 < x → x < M →
      ∃ r S, Capped D r ∧ Vanishing D r ∧ (∀ d > 0, d ≠ a → ExactAt D d r) ∧
        Fork D M x a S ∧ r S 1 0 = M ∧ r S 2 1 = 0 ∧ r (S.skip 0) 1 1 = x) := by
  sorry

end ForecastBound
