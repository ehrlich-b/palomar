/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Forecast.Pages

/-!
# Histories of bounded width

The conditions of the second theorem speak only of histories with at most `D` live outcomes on each
page, and so do the proofs: every history built here fits.

`insert_eq` is the bounded form of `next_near`. If the skip test is exact for one duration, or in
the limit of short waits, the forecast on a page is the sum of the direct forecasts on any finer
page that still fits.
-/

@[expose] public section

namespace ForecastBound

variable {D : ℕ} {r : History → ℕ → ℕ → ℝ} {S : History}

theorem Capped.agree (h : Capped D r) {S T : History} (hs : Fits D S) (ht : Fits D T) {n : ℕ}
    (a : Agree S T n) {i : ℕ} (hi : i ∈ (S.page n).lines) : r S n i = r T n i :=
  h.causal S T hs ht n a.page a.back a.wait i hi

theorem tail_fits (hs : Fits D S) (n : ℕ) {P : Page} {g : ℕ → ℕ} (c : Refines g (S.page n) P)
    (cp : P.lines.card ≤ D) : Fits D (tail S n P g c) := by
  intro t
  rcases le_or_gt t n with le | gt
  · rw [tail_old _ _ _ _ _ le]; exact hs t
  · rw [tail_new _ _ _ _ _ gt]; exact cp

theorem skip_fits (hs : Fits D S) (n : ℕ) : Fits D (S.skip n) := by
  intro u
  simp only [History.skip]
  split <;> exact hs _

/-! ## The forecast on a new page -/

theorem Capped.here (h : Capped D r) (hs : Fits D S) (n : ℕ) {i : ℕ}
    (hi : i ∈ (S.page (n + 1)).lines) :
    r S (n + 1) i = next r S n (S.page (n + 1)) (S.back n) (S.flows n) i :=
  h.agree hs (tail_fits hs n (S.flows n) (hs _)) (agree_here S n) hi

theorem Capped.next_nonneg (h : Capped D r) (hs : Fits D S) (n : ℕ) {P : Page} {g : ℕ → ℕ}
    (c : Refines g (S.page n) P) (cp : P.lines.card ≤ D) {i : ℕ} (hi : i ∈ P.lines) :
    0 ≤ next r S n P g c i :=
  h.nonneg _ (tail_fits hs n c cp) _ i (by rwa [tail_new _ _ _ _ _ n.lt_succ_self])

theorem Capped.next_sum (h : Capped D r) (hs : Fits D S) (n : ℕ) {P : Page} {g : ℕ → ℕ}
    (c : Refines g (S.page n) P) (cp : P.lines.card ≤ D) {j : ℕ} (hj : j ∈ (S.page n).lines) :
    r S n j = ∑ i ∈ P.lines with g i = j, next r S n P g c i := by
  have hc := tail_fits hs n c cp
  rw [h.agree hs hc (agree_tail S n P g c) hj,
    h.parent_sum _ hc n j (by rwa [tail_old _ _ _ _ _ le_rfl]),
    tail_new _ _ _ _ _ n.lt_succ_self, tail_back_self]
  rfl

theorem Capped.next_congr (h : Capped D r) (hs : Fits D S) (n : ℕ) {Q : Page} {f g : ℕ → ℕ}
    (cf : Refines f (S.page n) Q) (cg : Refines g (S.page n) Q) (cq : Q.lines.card ≤ D)
    (e : ∀ i ∈ Q.lines, f i = g i) {i : ℕ} (hi : i ∈ Q.lines) :
    next r S n Q f cf i = next r S n Q g cg i :=
  h.agree (tail_fits hs n cf cq) (tail_fits hs n cg cq) (agree_congr S n cf cg e)
    (by rwa [tail_new _ _ _ _ _ n.lt_succ_self])

/-! ## Both forms of the skip test -/

/-- The skip test passes exactly for one duration, or in the limit of short waits. -/
def Exact (D : ℕ) (r : History → ℕ → ℕ → ℝ) : Prop :=
  Vanishing D r ∨ ∃ τ > 0, ExactAt D τ r

theorem Vanishing.uniform (b : Vanishing D r) (hs : Fits D S) (n : ℕ) {η : ℝ} (hη : 0 < η)
    (A : Finset ℕ) (hA : A ⊆ (S.page (n + 2)).lines) :
    ∃ b : ℝ, 0 < b ∧ ∀ i ∈ A, ∀ d : ℝ, ∀ hd : 0 < d, d < b →
      |r (S.retime (n + 1) d hd) (n + 2) i - r (S.skip n) (n + 1) i| < η := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert i A _ ih =>
    obtain ⟨x, hx, p⟩ := ih fun j hj => hA (Finset.mem_insert_of_mem hj)
    obtain ⟨y, hy, q⟩ := b S hs n i (hA (Finset.mem_insert_self i A)) η hη
    refine ⟨min x y, lt_min hx hy, fun j hj d hd lt => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact q d hd (lt.trans_le (min_le_right x y))
    · exact p j hj d hd (lt.trans_le (min_le_left x y))

/-- Some wait makes the skipped page matter as little as you like. -/
theorem Exact.close (b : Exact D r) (hs : Fits D S) (n : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ (d : ℝ) (hd : 0 < d), ∀ i ∈ (S.page (n + 2)).lines,
      |r (S.retime (n + 1) d hd) (n + 2) i - r (S.skip n) (n + 1) i| ≤ η := by
  rcases b with b | ⟨τ, ht, b⟩
  · obtain ⟨x, hx, p⟩ := b.uniform hs n hη _ subset_rfl
    exact ⟨x / 2, half_pos hx, fun i hi => (p i hi _ _ (half_lt_self hx)).le⟩
  · refine ⟨τ, ht, fun i hi => ?_⟩
    have q := b (S.retime (n + 1) τ ht) hs n (ite_eq_left rfl) {i}
      (Finset.singleton_subset_iff.2 hi)
    rw [Finset.sum_singleton, Finset.sum_singleton, retime_skip] at q
    rw [q, sub_self, abs_zero]
    exact hη.le

/-- **Two routes.** The forecast on `P` is the sum of the direct forecasts on a finer page `Q`. -/
theorem Capped.insert_eq (h : Capped D r) (b : Exact D r) (hs : Fits D S) (n : ℕ) {P Q : Page}
    {g k : ℕ → ℕ} (cp : P.lines.card ≤ D) (cq : Q.lines.card ≤ D) (c : Refines g (S.page n) P)
    (c' : Refines k P Q) {j : ℕ} (hj : j ∈ P.lines) :
    next r S n P g c j =
      ∑ i ∈ Q.lines with k i = j, next r S n Q (g ∘ k) (refines_comp c c') i := by
  have hp := tail_fits hs n c cp
  have ha : Fits D (detour S n c c') := tail_fits hp (n + 1) _ cq
  set K := Q.lines.filter fun i => k i = j
  have near : ∀ η : ℝ, 0 < η → |next r S n P g c j -
      ∑ i ∈ K, next r S n Q (g ∘ k) (refines_comp c c') i| ≤ K.card * η := by
    intro η hη
    obtain ⟨d, hd, close⟩ := b.close ha n hη
    set A := (detour S n c c').retime (n + 1) d hd
    have a1 : A.page (n + 1) = P := detour_page S n c c'
    have a2 : A.page (n + 2) = Q := detour_last S n c c'
    have left : next r S n P g c j = ∑ i ∈ K, r A (n + 2) i := by
      rw [next, h.agree hp (show Fits D A from ha) (agree_detour S n c c' d hd)
          (by rwa [tail_new _ _ _ _ _ n.lt_succ_self]),
        h.parent_sum A ha (n + 1) j (by rwa [a1]), a2,
        show A.back (n + 1) = k from detour_back S n c c']
    rw [left, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ η fun i hi => ?_).trans_eq
      (nsmul_eq_mul _ _))
    have hi := (Finset.mem_filter.1 hi).1
    have e : r ((detour S n c c').skip n) (n + 1) i =
        next r S n Q (g ∘ k) (refines_comp c c') i :=
      h.agree (skip_fits ha n) (tail_fits hs n _ cq) (agree_straight S n c c')
        (by rwa [skip_page, detour_last])
    rw [← e]
    exact close i (by rwa [detour_last])
  by_contra ne
  have pos := abs_pos.2 (sub_ne_zero.2 ne)
  have q := near _ (div_pos pos (show (0 : ℝ) < K.card + 1 by positivity))
  rw [mul_div_assoc', le_div_iff₀ (by positivity)] at q
  linarith

end ForecastBound
