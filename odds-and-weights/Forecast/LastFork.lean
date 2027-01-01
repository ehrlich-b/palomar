/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Forecast.Probe
public import Forecast.Clock

/-!
# The last fork

One spare place still suffices for a binary probe. Complementary groups of the same weight
must receive the same forecast. An unequal pair leaves the division free.

For a singleton start, a test just before a jump from `D - 1` to `D` closes this gap.
Its use shortens the history by one step, so induction also covers arbitrarily many
relabellings before the jump.
-/

@[expose] public section

namespace ForecastBound

variable {D : ℕ} {r : History → ℕ → ℕ → ℝ} {S : History} {M x : ℝ}

/-- A half-weight child receives half the parent forecast. -/
theorem half_child (h : Capped D r) (b : Exact D r) (hs : Fits D S) {n i : ℕ}
    (hi : i ∈ (S.page (n+1)).lines)
    (tie : 2 * (S.page (n+1)).weight i = (S.page n).weight (S.back n i)) :
    r S (n+1) i = proportional r S n i := by
  have c := S.flows n
  have ha := c.1 i hi
  have hp := (S.page n).pos _ ha
  have hx := (S.page (n+1)).pos _ hi
  have lt : (S.page (n+1)).weight i < (S.page n).weight (S.back n i) := by linarith
  have room : (S.page n).lines.card + 1 ≤ D := by
    by_contra fail
    exact lt.ne (equal_width c (by have := hs (n+1); omega) hi)
  obtain ⟨q,read,_,flip⟩ := readout h b hs ha room
  have u := read _ _ c (hs _) {i} (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hi,rfl⟩))
    _ hx lt (Finset.sum_singleton _ _)
  rw [Finset.sum_singleton, ← h.here hs n hi] at u
  have v := flip _ hx lt
  rw [show (S.page n).weight (S.back n i) - (S.page (n+1)).weight i =
      (S.page (n+1)).weight i by linarith] at v
  have frac : (S.page (n+1)).weight i / (S.page n).weight (S.back n i) = 1/2 :=
    (div_eq_iff hp.ne').mpr (by linarith)
  rw [proportional, frac]
  linarith only [u, v]

/-! ## Testing the last jump -/

/-- Test only deletion immediately before a jump from D-1 to D.
    This condition uses no extra lines, but allows every duration there. -/
def LastTest (D : ℕ) (r : History → ℕ → ℕ → ℝ) :=
  ∀ S : History, Fits D S → (S.page 0).lines.card = 1 → ∀ n : ℕ,
    (S.page (n+1)).lines.card+1 = D → (S.page (n+2)).lines.card = D →
    ∀ i ∈ (S.page (n+2)).lines, r S (n+2) i = r (S.skip n) (n+1) i

def Tracks (D : ℕ) (r : History → ℕ → ℕ → ℝ) :=
  ∀ S : History, Fits D S → (S.page 0).lines.card = 1 → ∀ n : ℕ,
    ∀ i ∈ (S.page n).lines, r S n i = (S.page n).weight i

/-- Equal widths transport both the weight and the forecast. -/
theorem unchanged (h : Capped D r) (hs : Fits D S) {n : ℕ}
    (le : (S.page (n+1)).lines.card ≤ (S.page n).lines.card)
    {i : ℕ} (hi : i ∈ (S.page (n+1)).lines) : r S (n+1) i = r S n (S.back n i) := by
  have c := S.flows n
  have eq := equal_width c le hi
  rw [h.parent_sum S hs n _ (c.1 i hi), Finset.sum_eq_single_of_mem i
    (show i ∈ (S.page (n+1)).lines.filter (fun j => S.back n j = S.back n i) from
      Finset.mem_filter.mpr ⟨hi,rfl⟩)]
  intro j hj ne
  obtain ⟨hj,q⟩ := Finset.mem_filter.mp hj
  exact (unsplit c hi rfl eq hj ne q).elim

theorem repair_iff (hd : 3 ≤ D) (h : Capped D r) (b : Exact D r) :
    LastTest D r ↔ Tracks D r := by
  constructor
  · intro ht S hs h0 n
    induction n generalizing S with
    | zero =>
      intro i hi
      have only : (S.page 0).lines = {i} := by
        symm
        exact Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hi) (by simp [h0])
      have weight := (S.page 0).sum_one
      have prob := h.sum_one S hs 0
      rw [only, Finset.sum_singleton] at weight prob
      exact prob.trans weight.symm
    | succ n ih =>
      intro i hi
      have ha := (S.flows n).1 i hi
      have parent := ih S hs h0 _ ha
      by_cases room : (S.page n).lines.card + 2 ≤ D
      · rw [two_spare h b hs room hi, proportional, parent]
        exact mul_div_cancel₀ _ ((S.page n).pos _ ha).ne'
      by_cases le : (S.page (n+1)).lines.card ≤ (S.page n).lines.card
      · rw [unchanged h hs le hi, parent, equal_width (S.flows n) le hi]
      have cap := hs (n+1)
      cases n with
      | zero => omega
      | succ n =>
        rw [ht S hs h0 n (by omega) (by change (S.page (n+1+1)).lines.card = D; omega) i hi]
        have s0 : (S.skip n).page 0 = S.page 0 := skip_page_old _ (Nat.zero_le n)
        have p := ih (S.skip n) (skip_fits hs n) (by rwa [s0]) i (by rwa [skip_page])
        rwa [skip_page] at p
  · intro htrack S hs h0 n _ _ i hi
    have s0 : (S.skip n).page 0 = S.page 0 := skip_page_old _ (Nat.zero_le n)
    rw [htrack S hs h0 _ _ hi, htrack (S.skip n) (skip_fits hs n) (by rwa [s0])
      (n+1) i (by rwa [skip_page]), skip_page]

/-! ## A fixed history for every choice of forecast -/

/-- Show `P` once, then repeat `Q`. -/
noncomputable def once {P Q : Page} {k : ℕ → ℕ} (c : Refines k P Q) : History where
  page t := if t = 0 then P else Q
  back t := if t = 0 then k else id
  flows t := by
    by_cases h : t = 0
    · subst h; exact c
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right (Nat.succ_ne_zero t)]
      exact refines_id Q
  wait _ := 1
  wait_pos _ := one_pos

/-- Start from one outcome, give weight `M` to parent 0 and split it after waiting `a`.
The other `D - 2` outcomes divide the remaining weight equally. -/
theorem example_at (hd : 3 ≤ D) {a : ℝ} (ha : 0 < a)
    (hm : 0 < M) (hm' : M < 1) (hx : 0 < x) (hx' : x < M) :
    ∃ S, Fork D M x a S := by
  let R := pageOn {0} (fun _ => 1) (by simp) (by simp)
  have lR : R.lines = {0} := rfl
  have sR : R.weight 0 = 1 := pageOn_weight _ _ (by simp)
  let n := D-2
  have hn : 0 < n := by unfold n; omega
  have eq : n+2 = D := by unfold n; omega
  let m := fun i : ℕ => if i = 0 then M else (1-M)/n
  have pos : 0 < (1-M)/n := div_pos (sub_pos.mpr hm') (by exact_mod_cast hn)
  have sum : ∑ i ∈ Finset.range (n+1), m i = 1 := by
    rw [Finset.sum_range_succ']
    simp [m]
    field_simp
    ring

  have positive : ∀ i ∈ Finset.range (n+1), 0 < m i := by
    intro i _
    unfold m
    split <;> assumption
  let P := pageOn (Finset.range (n+1)) m positive sum
  have lP : P.lines = Finset.range (n+1) := rfl
  have live : 0 ∈ P.lines := by simp [lP]
  have zero : P.weight 0 = M := pageOn_weight positive sum live
  have p : P.lines.card+1 = D := by simpa [lP] using eq
  have c : Refines (fun _ => 0) R P := by
    refine ⟨fun _ _ => by simp [lR], fun j hj => ?_⟩
    obtain rfl : j = 0 := by simpa [lR] using hj
    simp only [Finset.filter_true,P.sum_one]; exact sR
  let u := fun j : ℕ => if j = 1 then x else M-x
  obtain ⟨Q,cq,cb,lQ,sQ,_⟩ := probe (D := D) live {1,3} u (by simp)
    (by simp; omega) (by simp [u,hx,hx']) (by simp [u,zero])
  have q : Q.lines.card = D := by
    have dis : Disjoint ((P.lines.erase 0).map ev) {1,3} := by
      rw [Finset.disjoint_left]
      intro i hi hi'
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
      simp only [ev_apply, Finset.mem_insert,Finset.mem_singleton] at hi'; omega
    rw [lQ, Finset.card_union_of_disjoint dis,Finset.card_map,Finset.card_erase_of_mem live]
    simp; omega
  have one : 1 ∈ Q.lines := by simp [lQ]
  have s : Q.weight 1 = x := sQ 1 (by simp)
  let T := once c
  have fit : Fits D T := by
    intro k
    change (if k = 0 then R else P).lines.card ≤ D
    split
    · simp [lR]; omega
    · omega
  let A := tail T 1 Q (home 0) cb

  let S := A.retime 1 a ha
  have fitS : Fits D S := tail_fits fit 1 cb cq
  have wait : S.wait 1 = a := by simp [S, History.retime]
  have link : S.back 1 1 = 0 := by simp [S, A, History.retime, tail, home]
  exact ⟨S, fitS, lR, p, q, wait, live, one, link, zero, s⟩

end ForecastBound
