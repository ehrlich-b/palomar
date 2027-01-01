/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Forecast.LastFork

/-!
# One exceptional wait

Choose a division at an unequal fork and mark exactly the duration of that fork.
Every other wait passes the exact deletion test. This single construction supplies both
the range of forecasts at half a tested duration and the failure at one exempt duration.
-/

@[expose] public section

namespace ForecastBound

variable {D : ℕ} {M x p a τ : ℝ} {S : History}

/-- The chosen child can receive any amount in the closed interval `[0,M]`. -/
theorem choose_division (hm : 0 < M) (hx : x < M) (ne : 2 * x ≠ M)
    (hp : 0 ≤ p) (hp' : p ≤ M) : ∃ F : Division, F.val M x = p := by
  have lo : 0 ≤ p / M := div_nonneg hp hm.le
  have up : p / M ≤ 1 := (div_le_one hm).mpr hp'
  let z := if 2 * x < M then p / M else 1 - p / M
  have hz : 0 ≤ z := by unfold z; split <;> linarith
  have hz' : z ≤ 1 := by unfold z; split <;> linarith
  refine ⟨pickDivision z hz hz', ?_⟩
  simp only [pickDivision, ite_eq_right hx.ne', ite_eq_right ne, z]
  split_ifs <;> field_simp
  ring

/-- A singleton start cannot mark the first wait when `D ≥ 3`. Thus bypassing the fork
restores the weight of the child, regardless of the division rule. -/
theorem fork_values (hd : 3 ≤ D) (f : Fork D M x a S) (F : Division) :
    play F D a S 1 0 = M ∧ play F D a S 2 1 = F.val M x ∧
    play F D a (S.skip 0) 1 1 = x := by
  obtain ⟨_, start, room, _, wait, live, _, link, parent, child⟩ := f
  have first : (S.page 0).lines.card + 1 ≠ D := by rw [start, Finset.card_singleton]; omega
  refine ⟨(early F a (by omega : (S.page 1).lines.card < D) live).trans parent, ?_, ?_⟩
  · simp [play, mark, room, wait, link, parent, child]
  · have old : (S.skip 0).page 0 = S.page 0 := skip_page_old S le_rfl
    have last : (S.skip 0).page 1 = S.page 2 := skip_page S 0
    simp [play, mark, old, first, last, child]

/-- The history is fixed before the choice of `p`. Only the binary division rule changes. -/
theorem all_odds_except (hd : 3 ≤ D) (ha : 0 < a) (hm : 0 < M) (hm' : M < 1)
    (hx : 0 < x) (hx' : x < M) (ne : 2 * x ≠ M) :
    ∃ S, Fork D M x a S ∧ ∀ p : ℝ, 0 ≤ p → p ≤ M →
      ∃ r, Capped D r ∧ Vanishing D r ∧ (∀ d > 0, d ≠ a → ExactAt D d r) ∧
        r S 1 0 = M ∧ r S 2 1 = p ∧ r (S.skip 0) 1 1 = x := by
  obtain ⟨S, f⟩ := example_at hd ha hm hm' hx hx'
  refine ⟨S, f, fun p hp hp' => ?_⟩
  obtain ⟨F, val⟩ := choose_division hm hx' ne hp hp'
  obtain ⟨parent, child, direct⟩ := fork_values hd f F
  exact ⟨play F D a, play_capped F D a, play_vanishing F D ha, fun _ _ h => play_exact F D h,
    parent, child.trans val, direct⟩

/-- At half the tested duration every share is possible on the same history. -/
theorem all_odds (hd : 3 ≤ D) (ht : 0 < τ) (hm : 0 < M) (hm' : M < 1)
    (hx : 0 < x) (hx' : x < M) (ne : 2 * x ≠ M) :
    ∃ S, Fork D M x (τ / 2) S ∧ ∀ p : ℝ, 0 ≤ p → p ≤ M →
      ∃ r, Capped D r ∧ ExactAt D τ r ∧ Vanishing D r ∧ r S 1 0 = M ∧ r S 2 1 = p := by
  obtain ⟨S, f, choose⟩ := all_odds_except hd (half_pos ht) hm hm' hx hx' ne
  refine ⟨S, f, fun p hp hp' => ?_⟩
  obtain ⟨r, c, v, tests, parent, child, _⟩ := choose p hp hp'
  exact ⟨r, c, tests τ ht (half_lt_self ht).ne', v, parent, child⟩

/-- At one exempt positive duration even the larger child can receive zero. -/
theorem omit_one (hd : 3 ≤ D) (ha : 0 < a) (hm : 0 < M) (hm' : M < 1)
    (hx : M / 2 < x) (hx' : x < M) :
    ∃ r S, Capped D r ∧ Vanishing D r ∧ (∀ d > 0, d ≠ a → ExactAt D d r) ∧
      Fork D M x a S ∧ r S 1 0 = M ∧ r S 2 1 = 0 ∧ r (S.skip 0) 1 1 = x := by
  obtain ⟨S, f, choose⟩ := all_odds_except hd ha hm hm' ((half_pos hm).trans hx) hx' (by linarith)
  obtain ⟨r, c, v, tests, values⟩ := choose 0 le_rfl hm.le
  exact ⟨r, S, c, v, tests, f, values⟩

end ForecastBound
