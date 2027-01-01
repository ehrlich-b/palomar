/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Forecast.Slivers
public import Forecast.SharpTime

/-!
# Sharp forecast bounds and the effect of an outcome cap

The two theorems of `Challenge.lean`. Their definitions are reproduced in
`Forecast/Statement.lean`. The proofs use weights throughout.
-/

@[expose] public section

namespace ForecastBound

/-- **Sharp forecast bound:** one-step error `≤ ε`, `n`-step error `≤ n * ε`, and optimality. -/
theorem sharp_forecast_bound :
    (∀ r τ ε, 0 < τ → 0 ≤ ε → Accounting r → Causal r → SkipBound τ ε r →
      ∀ S n G, G ⊆ (S.page (n + 1)).lines → |∑ i ∈ G, r S (n + 1) i - ∑ i ∈ G, proportional r S n i| ≤ ε) ∧
    (∀ r τ ε, 0 < τ → 0 ≤ ε → Accounting r → Causal r → SkipBound τ ε r →
      ∀ S n G, G ⊆ (S.page n).lines → |∑ i ∈ G, r S n i - ∑ i ∈ G, propagated r S n i| ≤ n * ε) ∧
    (∀ (n : ℕ) (ε δ : ℝ), 1 ≤ n → 0 < ε → (n : ℝ) * ε ≤ 1 → 0 < δ →
      ∃ r S G, Accounting r ∧ Causal r ∧ (∀ τ > 0, SkipBound τ ε r) ∧ G ⊆ (S.page n).lines ∧
        (n : ℝ) * ε - δ ≤ |∑ i ∈ G, r S n i - ∑ i ∈ G, propagated r S n i|) := by
  refine ⟨fun r τ ε ht _ h l b S n G hG => every_group h l ht b S n hG,
    fun r τ ε ht _ h l b S n G hG => ?_, fun n ε δ _ hε hn hδ => many_steps_sharp n hε hn hδ⟩
  rw [← Finset.sum_sub_distrib]
  exact through_time h l ht b S n G hG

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
  refine ⟨?_, fun _ _ _ ht hm hm' hx hx' ne => all_odds hD ht hm hm' hx hx' ne,
    fun _ h b => repair_iff hD h b, fun _ _ _ ha hm hm' hx hx' => omit_one hD ha hm hm' hx hx'⟩
  intro r h b S hs n i hi condition
  rcases condition with room | tie
  · exact two_spare h b hs room hi
  · exact half_child h b hs hi tie

end ForecastBound
