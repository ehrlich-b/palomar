/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module
public import Forecast.Statement
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! A repeated page can be used as its own fine page.
These proofs do not invoke either of the two compared theorems. -/

@[expose] public section
namespace SwapCheck
open ForecastBound

variable {r : History → ℕ → ℕ → ℝ} {τ ε : ℝ}

/-- An involution preserving weights and parents moves every event by at most the
deletion tolerance. The history beyond the observed forecast can be arbitrary. -/
theorem repeat_page (ha : Accounting r) (hc : Causal r) (hs : SkipBound τ ε r)
    (ht : 0 < τ) (S : History) (n : ℕ) (k : ℕ → ℕ)
    (hk : ∀ i ∈ (S.page (n+1)).lines, k i ∈ (S.page (n+1)).lines ∧ k (k i) = i ∧
      (S.page (n+1)).weight (k i) = (S.page (n+1)).weight i ∧ S.back n (k i) = S.back n i)
    (A : Finset ℕ) (hA : A ⊆ (S.page (n+1)).lines) :
    |∑ i ∈ A, r S (n+1) (k i) - ∑ i ∈ A, r S (n+1) i| ≤ ε := by
  let P := S.page (n+1)
  have fiber : ∀ i ∈ P.lines, P.lines.filter (fun j => k j = i) = {k i} := by
    intro i hi
    ext j
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hj,rfl⟩
      exact (hk j hj).2.1.symm
    · rintro rfl
      exact ⟨(hk _ hi).1, (hk _ hi).2.1⟩
  have fk : Refines k P P := by
    refine ⟨fun i hi => (hk i hi).1, fun i hi => ?_⟩
    rw [fiber i hi, Finset.sum_singleton]
    exact (hk _ hi).2.2.1.symm
  have fi : Refines id P P := by
    refine ⟨fun _ h => h, fun j hj => ?_⟩
    simp [Finset.sum_filter, hj]
  let T : History :=
    { page := fun u => if u ≤ n then S.page u else P
      back := fun u => if u ≤ n then S.back u else if u = n+1 then k else id
      wait := fun u => if u ≤ n then S.wait u else τ
      wait_pos := fun u => by split <;> first | exact ht | exact S.wait_pos _
      flows := fun u => by
        rcases lt_trichotomy u n with lt | rfl | gt
        · simpa [lt.le, show u+1 ≤ n by omega] using S.flows u
        · simpa [P] using S.flows u
        · simp only [ite_eq_right (by omega : ¬u ≤ n), ite_eq_right (by omega : ¬u+1 ≤ n)]
          split <;> assumption }
  have same : ∀ u ≤ n+1, T.page u = S.page u := by
    intro u hu
    by_cases h : u ≤ n
    · exact ite_eq_left h
    · obtain rfl : u = n+1 := by omega
      simp [T,P]
  have at_mid := hc T S (n+1) same
    (fun u hu _ _ => by simp [T,show u ≤ n by omega])
    (fun u hu => by simp [T,show u ≤ n by omega])
  have direct : ∀ i ∈ P.lines, r (T.skip n) (n+1) i = r S (n+1) i := by
    intro i hi
    apply hc (T.skip n) S (n+1)
    · intro u hu
      by_cases h : u ≤ n
      · simp [History.skip,T,h]
      · obtain rfl : u = n+1 := by omega
        simp [History.skip,T,P,show ¬ n+1+1 ≤ n by omega]
    · intro u hu j hj
      by_cases h : u < n
      · simp [History.skip,T,h,h.le]
      · have hu0 : u = n := by omega
        subst u
        have hj' : j ∈ P.lines := by simpa [History.skip,T,show ¬ n+1+1 ≤ n by omega] using hj
        simpa [History.skip,T,show ¬ n+1+1 ≤ n by omega] using (hk j hj').2.2.2
    · intro u hu
      simp [History.skip,T,show u ≤ n by omega]
    · simpa [History.skip,T,show ¬ n+1+1 ≤ n by omega] using hi
  have trans : ∀ i ∈ P.lines, r T (n+2) i = r S (n+1) (k i) := by
    intro i hi
    have hki : k i ∈ (T.page (n+1)).lines := by simpa [T] using (hk i hi).1
    have h := ha.parent_sum T (n+1) (k i) hki
    rw [at_mid _ hki] at h
    have hf := fiber _ (hk i hi).1
    rw [(hk i hi).2.1] at hf
    have he : (T.page (n+2)).lines.filter (fun j => T.back (n+1) j = k i) = {i} := by
      simpa [T] using hf
    rw [he, Finset.sum_singleton] at h
    exact h.symm
  have b := hs T n (by simp [T]) A (by simpa [T,P] using hA)
  rw [Finset.sum_congr rfl (fun i hi => trans i (hA hi)),
      Finset.sum_congr rfl (fun i hi => direct i (hA hi))] at b
  exact b

/-- Exchange 0 with 1 and 2 with 3. -/
def pairs (i : ℕ) : ℕ := if i = 0 then 1 else if i = 1 then 0 else if i = 2 then 3 else 2

theorem halves (ha : Accounting r) (hc : Causal r) (hs : SkipBound τ ε r)
    (ht : 0 < τ) (S : History) (n : ℕ) (L : (S.page (n+1)).lines = {0,1})
    (w : (S.page (n+1)).weight 0 = (S.page (n+1)).weight 1)
    (g : S.back n 0 = S.back n 1) (p : r S (n+1) 0 = 56/100) : 12/100 ≤ ε := by
  have h := repeat_page ha hc hs ht S n pairs (by
    intro i hi
    rw [L] at hi ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp [pairs,w,g]) {0} (by simp [L])
  have t := ha.sum_one S (n+1)
  rw [L, Finset.sum_pair (by decide : (0:ℕ) ≠ 1)] at t
  simp only [Finset.sum_singleton, show pairs 0 = 1 by rfl, abs_le] at h
  linarith

theorem two_parents (ha : Accounting r) (hc : Causal r) (hs : SkipBound τ ε r)
    (ht : 0 < τ) (S : History) (n : ℕ) (L : (S.page (n+1)).lines = {0,1,2,3})
    (u : (S.page (n+1)).weight 0 = (S.page (n+1)).weight 1)
    (v : (S.page (n+1)).weight 2 = (S.page (n+1)).weight 3)
    (f : S.back n 0 = S.back n 1) (g : S.back n 2 = S.back n 3)
    (p : r S (n+1) 0 = 17/40) (q : r S (n+1) 1 = 13/40)
    (s : r S (n+1) 2 = 7/40) (t : r S (n+1) 3 = 3/40) : 1/5 ≤ ε := by
  have h := repeat_page ha hc hs ht S n pairs (by
    intro i hi
    rw [L] at hi ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> norm_num [pairs,u,v,f,g]) {0,2} (by rw [L]; decide)
  rw [Finset.sum_pair (by decide : (0:ℕ) ≠ 2), Finset.sum_pair (by decide : (0:ℕ) ≠ 2),
      show pairs 0 = 1 by rfl, show pairs 2 = 3 by rfl, p,q,s,t, abs_le] at h
  linarith

end SwapCheck
