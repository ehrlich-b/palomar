/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Forecast.Statement
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Function.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Changing the end of a history

`tail S n P g c` is the history that agrees with `S` up to page `n` and shows page `P` for good
afterwards. `next r S n P g c` is the forecast on `P`, if `P` comes right after page `n` of `S`.

`next_near` is where the three conditions meet. Two routes lead from page `n` to a fine page `Q`:
straight there, or by way of a page `P` that is shown for the time `τ` (`detour`). Accounting adds
up the forecasts on `Q` to those on `P`, causality says that they don't depend on what comes later,
and the skip bound compares the two routes.

`pageOn` and `pageOf` are pages with given weights, on a finite set of labels or with one label for
each element of a finite type.
-/

@[expose] public section

namespace ForecastBound

/-! ## Weights -/

theorem Page.weight_nonneg (P : Page) (i : ℕ) : 0 ≤ P.weight i := by
  by_cases h : i ∈ P.lines
  · exact (P.pos i h).le
  · exact (P.zero_out i h).ge

theorem Page.weight_le_one (P : Page) {i : ℕ} (hi : i ∈ P.lines) : P.weight i ≤ 1 := by
  rw [← P.sum_one]
  exact Finset.single_le_sum (fun j _ => P.weight_nonneg j) hi

theorem refines_id (P : Page) : Refines id P P := by
  refine ⟨fun i hi => hi, fun j hj => ?_⟩
  simp only [id_eq, Finset.sum_filter, Finset.sum_ite_eq', hj, ite_true]

/-- A child weighs at most as much as its parent. -/
theorem Refines.weight_le {g : ℕ → ℕ} {P Q : Page} (c : Refines g P Q) {i : ℕ}
    (hi : i ∈ Q.lines) : Q.weight i ≤ P.weight (g i) := by
  rw [c.2 _ (c.1 i hi)]
  exact Finset.single_le_sum (fun j _ => Q.weight_nonneg j) (Finset.mem_filter.2 ⟨hi, rfl⟩)

/-- A child as heavy as its parent has no siblings. -/
theorem unsplit {Z Q : Page} {k : ℕ → ℕ} {z b : ℕ} (c : Refines k Z Q) (h0 : b ∈ Q.lines) (k0 : k b = z)
    (same : Q.weight b = Z.weight z) {i : ℕ} (hi : i ∈ Q.lines) (i0 : i ≠ b) : k i ≠ z := by
  intro ki
  have m0 : b ∈ Q.lines.filter fun i => k i = z := Finset.mem_filter.2 ⟨h0, k0⟩
  have e := c.2 z (by rw [← k0]; exact c.1 b h0)
  rw [← Finset.add_sum_erase _ _ m0] at e
  have mem : i ∈ (Q.lines.filter fun j => k j = z).erase b := Finset.mem_erase.2 ⟨i0, Finset.mem_filter.2 ⟨hi, ki⟩⟩
  have := Finset.single_le_sum (f := fun j => Q.weight j) (fun _ _ => Q.weight_nonneg _) mem
  have := Q.pos _ hi
  linarith

/-- An event on the finer page, summed over the parents. -/
theorem sum_parents (Q : Page) (k : ℕ → ℕ) (B : Finset ℕ) (F : ℕ → ℝ) :
    ∑ i ∈ Q.lines with k i ∈ B, F i = ∑ j ∈ B, ∑ i ∈ Q.lines with k i = j, F i := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Q.lines.filter fun i => k i ∈ B) (t := B) (g := k)
    fun i hi => (Finset.mem_filter.1 hi).2]
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr (Finset.ext fun i => ?_) fun _ _ => rfl
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨⟨x, _⟩, y⟩ => ⟨x, y⟩, fun ⟨x, y⟩ => ⟨⟨x, y ▸ hj⟩, y⟩⟩

/-! ## Histories with the same past -/

/-- `S` and `T` look the same when page `n` arrives. -/
structure Agree (S T : History) (n : ℕ) : Prop where
  page : ∀ u ≤ n, S.page u = T.page u
  back : ∀ u < n, ∀ i ∈ (S.page (u + 1)).lines, S.back u i = T.back u i
  wait : ∀ u < n, S.wait u = T.wait u

theorem Causal.agree {r : History → ℕ → ℕ → ℝ} (l : Causal r) {S T : History} {n : ℕ}
    (a : Agree S T n) {i : ℕ} (hi : i ∈ (S.page n).lines) : r S n i = r T n i :=
  l S T n a.page a.back a.wait i hi

theorem skip_page (S : History) (n : ℕ) : (S.skip n).page (n + 1) = S.page (n + 2) :=
  ite_eq_right (by omega)

theorem skip_page_old (S : History) {n u : ℕ} (h : u ≤ n) : (S.skip n).page u = S.page u :=
  ite_eq_left h

theorem skip_back (S : History) (n : ℕ) :
    (S.skip n).back n = S.back n ∘ S.back (n + 1) := by simp [History.skip]

theorem agree_skip (S : History) (n : ℕ) : Agree (S.skip n) S n where
  page _ hu := ite_eq_left hu
  back u hu i _ := by rw [show (S.skip n).back u = S.back u from ite_eq_left hu]
  wait _ hu := ite_eq_left hu.le

/-- The wait at a skipped page doesn't matter. -/
theorem retime_skip (S : History) (n : ℕ) (d : ℝ) (hd : 0 < d) :
    (S.retime (n + 1) d hd).skip n = S.skip n := by
  unfold History.skip
  congr 1
  funext t
  simp only [History.retime]
  split_ifs <;> first | rfl | omega

/-- The history `S` up to page `n`, and then page `P` for good. -/
noncomputable def tail (S : History) (n : ℕ) (P : Page) (g : ℕ → ℕ)
    (c : Refines g (S.page n) P) : History where
  page t := if t ≤ n then S.page t else P
  back t := if t < n then S.back t else if t = n then g else id
  flows t := by
    rcases lt_trichotomy t n with h | rfl | h
    · simpa [h, h.le, show t + 1 ≤ n by omega] using S.flows t
    · simpa using c
    · simpa [show ¬ t < n by omega, h.ne', show ¬ t ≤ n by omega, show ¬ t + 1 ≤ n by omega]
        using refines_id P
  wait t := if t ≤ n then S.wait t else 1
  wait_pos t := by split_ifs <;> first | exact S.wait_pos t | exact one_pos

section Tail

variable (S : History) (n : ℕ) (P : Page) (g : ℕ → ℕ) (c : Refines g (S.page n) P)

theorem tail_old {t : ℕ} (h : t ≤ n) : (tail S n P g c).page t = S.page t := ite_eq_left h

theorem tail_new {t : ℕ} (h : n < t) : (tail S n P g c).page t = P := ite_eq_right (by omega)

theorem tail_back_old {t : ℕ} (h : t < n) : (tail S n P g c).back t = S.back t := ite_eq_left h

theorem tail_back_self : (tail S n P g c).back n = g := by simp [tail]

theorem tail_wait {t : ℕ} (h : t ≤ n) : (tail S n P g c).wait t = S.wait t := ite_eq_left h

theorem agree_tail : Agree S (tail S n P g c) n where
  page _ hu := (tail_old _ _ _ _ _ hu).symm
  back _ hu _ _ := by rw [tail_back_old _ _ _ _ _ hu]
  wait _ hu := (tail_wait _ _ _ _ _ hu.le).symm

end Tail

/-- What comes after page `n + 1` doesn't show when it arrives. -/
theorem agree_here (S : History) (n : ℕ) :
    Agree S (tail S n (S.page (n + 1)) (S.back n) (S.flows n)) (n + 1) where
  page u hu := by
    rcases Nat.lt_or_ge n u with h | h
    · obtain rfl : u = n + 1 := by omega
      exact (tail_new _ _ _ _ _ h).symm
    · exact (tail_old _ _ _ _ _ h).symm
  back u hu i _ := by
    rcases Nat.lt_or_ge u n with h | h
    · rw [tail_back_old _ _ _ _ _ h]
    · obtain rfl : u = n := by omega
      rw [tail_back_self]
  wait u hu := (tail_wait _ _ _ _ _ (by omega)).symm

/-- Only the parents of the live labels matter. -/
theorem agree_congr (S : History) (n : ℕ) {Q : Page} {f g : ℕ → ℕ}
    (cf : Refines f (S.page n) Q) (cg : Refines g (S.page n) Q) (e : ∀ i ∈ Q.lines, f i = g i) :
    Agree (tail S n Q f cf) (tail S n Q g cg) (n + 1) where
  page _ _ := rfl
  back u hu j hj := by
    rcases Nat.lt_or_ge u n with h | h
    · rw [tail_back_old _ _ _ _ _ h, tail_back_old _ _ _ _ _ h]
    · obtain rfl : u = n := by omega
      rw [tail_new _ _ _ _ _ u.lt_succ_self] at hj
      rw [tail_back_self, tail_back_self]
      exact e j hj
  wait _ _ := rfl

/-! ## Two routes to a fine page -/

section Detour

variable (S : History) (n : ℕ) {P Q : Page} {g k : ℕ → ℕ} (c : Refines g (S.page n) P)
  (c' : Refines k P Q)

/-- `S` up to page `n`, then `P`, and then `Q` for good. -/
noncomputable def detour : History :=
  tail (tail S n P g c) (n + 1) Q k (by rwa [tail_new _ _ _ _ _ n.lt_succ_self])

theorem detour_page : (detour S n c c').page (n + 1) = P :=
  (tail_old _ _ _ _ _ le_rfl).trans (tail_new _ _ _ _ _ n.lt_succ_self)

theorem detour_last : (detour S n c c').page (n + 2) = Q := tail_new _ _ _ _ _ (by omega)

theorem detour_back : (detour S n c c').back (n + 1) = k := tail_back_self _ _ _ _ _

/-- When `P` arrives, neither its wait nor `Q` show. -/
theorem agree_detour (d : ℝ) (hd : 0 < d) :
    Agree (tail S n P g c) ((detour S n c c').retime (n + 1) d hd) (n + 1) where
  page u hu := by
    change _ = (detour S n c c').page u
    rw [detour, tail_old _ _ _ _ _ hu]
  back u hu i _ := by
    change _ = (detour S n c c').back u i
    rw [detour, tail_back_old _ _ _ _ _ hu]
  wait u hu := by
    change _ = if u = n + 1 then d else (detour S n c c').wait u
    rw [ite_eq_right hu.ne, detour, tail_wait _ _ _ _ _ hu.le]

/-- Without `P`, the detour is the straight route. -/
theorem agree_straight :
    Agree ((detour S n c c').skip n) (tail S n Q (g ∘ k) (refines_comp c c')) (n + 1) where
  page u hu := by
    rcases Nat.lt_or_ge n u with e | e
    · obtain rfl : u = n + 1 := by omega
      rw [skip_page, detour_last, tail_new _ _ _ _ _ e]
    · rw [skip_page_old _ e, detour, tail_old _ _ _ _ _ (by omega), tail_old _ _ _ _ _ e,
        tail_old _ _ _ _ _ e]
  back u hu i _ := by
    rcases Nat.lt_or_ge u n with e | e
    · rw [tail_back_old _ _ _ _ _ e,
        show ((detour S n c c').skip n).back u = (detour S n c c').back u from ite_eq_left e, detour,
        tail_back_old _ _ _ _ _ (by omega), tail_back_old _ _ _ _ _ e]
    · obtain rfl : u = n := by omega
      rw [tail_back_self, skip_back, detour_back, detour,
        tail_back_old _ _ _ _ _ u.lt_succ_self, tail_back_self]
  wait u hu := by
    rw [tail_wait _ _ _ _ _ (by omega),
      show ((detour S n c c').skip n).wait u = (detour S n c c').wait u from ite_eq_left (by omega),
      detour, tail_wait _ _ _ _ _ (by omega), tail_wait _ _ _ _ _ (by omega)]

end Detour

/-! ## The forecast on a new page -/

/-- The forecast on `P`, if `P` comes right after page `n` of `S`. -/
noncomputable def next (r : History → ℕ → ℕ → ℝ) (S : History) (n : ℕ) (P : Page) (g : ℕ → ℕ)
    (c : Refines g (S.page n) P) (i : ℕ) : ℝ :=
  r (tail S n P g c) (n + 1) i

variable {r : History → ℕ → ℕ → ℝ} {τ ε : ℝ}

theorem next_nonneg (h : Accounting r) (S : History) (n : ℕ) {P : Page} {g : ℕ → ℕ}
    (c : Refines g (S.page n) P) {i : ℕ} (hi : i ∈ P.lines) : 0 ≤ next r S n P g c i :=
  h.nonneg _ _ i (by rwa [tail_new _ _ _ _ _ n.lt_succ_self])

theorem next_total (h : Accounting r) (S : History) (n : ℕ) {P : Page} {g : ℕ → ℕ}
    (c : Refines g (S.page n) P) : ∑ i ∈ P.lines, next r S n P g c i = 1 := by
  have q := h.sum_one (tail S n P g c) (n + 1)
  rwa [tail_new _ _ _ _ _ n.lt_succ_self] at q

theorem next_sum (h : Accounting r) (l : Causal r) (S : History) (n : ℕ) {P : Page} {g : ℕ → ℕ}
    (c : Refines g (S.page n) P) {j : ℕ} (hj : j ∈ (S.page n).lines) :
    r S n j = ∑ i ∈ P.lines with g i = j, next r S n P g c i := by
  rw [l.agree (agree_tail S n P g c) hj, h.parent_sum _ n j (by rwa [tail_old _ _ _ _ _ le_rfl]),
    tail_new _ _ _ _ _ n.lt_succ_self, tail_back_self]
  rfl

theorem here_next (l : Causal r) (S : History) (n : ℕ) {i : ℕ}
    (hi : i ∈ (S.page (n + 1)).lines) :
    r S (n + 1) i = next r S n (S.page (n + 1)) (S.back n) (S.flows n) i :=
  l.agree (agree_here S n) hi

theorem next_congr (l : Causal r) (S : History) (n : ℕ) {Q : Page} {f g : ℕ → ℕ}
    (cf : Refines f (S.page n) Q) (cg : Refines g (S.page n) Q)
    (e : ∀ i ∈ Q.lines, f i = g i) {i : ℕ} (hi : i ∈ Q.lines) :
    next r S n Q f cf i = next r S n Q g cg i :=
  l.agree (agree_congr S n cf cg e) (by rwa [tail_new _ _ _ _ _ n.lt_succ_self])

/-- **Two routes.** An event on `P` and the same event on a finer page `Q` that follows directly
have forecasts at most `ε` apart. -/
theorem next_near (h : Accounting r) (l : Causal r) (ht : 0 < τ) (b : SkipBound τ ε r)
    (S : History) (n : ℕ) {P Q : Page} {g k : ℕ → ℕ} (c : Refines g (S.page n) P)
    (c' : Refines k P Q) {B : Finset ℕ} (hB : B ⊆ P.lines) :
    |∑ j ∈ B, next r S n P g c j -
      ∑ i ∈ Q.lines with k i ∈ B, next r S n Q (g ∘ k) (refines_comp c c') i| ≤ ε := by
  -- `P` for the time `τ`, then `Q`
  set A := (detour S n c c').retime (n + 1) τ ht with hA
  have a1 : A.page (n + 1) = P := detour_page S n c c'
  have a2 : A.page (n + 2) = Q := detour_last S n c c'
  have left : ∀ j ∈ P.lines,
      next r S n P g c j = ∑ i ∈ Q.lines with k i = j, r A (n + 2) i := by
    intro j hj
    rw [next, l.agree (agree_detour S n c c' τ ht) (by rwa [tail_new _ _ _ _ _ n.lt_succ_self]),
      ← hA, h.parent_sum A (n + 1) j (by rwa [a1]), a2,
      show A.back (n + 1) = k from detour_back S n c c']
  have right : ∀ i ∈ Q.lines,
      r (A.skip n) (n + 1) i = next r S n Q (g ∘ k) (refines_comp c c') i := by
    intro i hi
    rw [hA, retime_skip]
    exact l.agree (agree_straight S n c c') (by rwa [skip_page, detour_last])
  have q := b A n (ite_eq_left rfl) (Q.lines.filter fun i => k i ∈ B)
    (by rw [a2]; exact Finset.filter_subset _ _)
  rwa [Finset.sum_congr rfl fun i hi => right i (Finset.mem_filter.1 hi).1, sum_parents,
    ← Finset.sum_congr rfl fun j hj => left j (hB hj)] at q

/-! ## Pages with given weights -/

/-- The page with the outcomes `L`, of weight `m i` each. -/
noncomputable def pageOn (L : Finset ℕ) (m : ℕ → ℝ) (pos : ∀ i ∈ L, 0 < m i)
    (one : ∑ i ∈ L, m i = 1) : Page where
  lines := L
  weight i := if i ∈ L then m i else 0
  pos i hi := by rw [ite_eq_left hi]; exact pos i hi
  zero_out _ hi := ite_eq_right hi
  sum_one := (Finset.sum_congr rfl fun _ hi => ite_eq_left hi).trans one

theorem pageOn_weight {L : Finset ℕ} {m : ℕ → ℝ} (pos : ∀ i ∈ L, 0 < m i)
    (one : ∑ i ∈ L, m i = 1) {i : ℕ} (hi : i ∈ L) : (pageOn L m pos one).weight i = m i :=
  ite_eq_left hi

/-- A label for each element of a finite type. -/
noncomputable def enc (ι : Type) [Fintype ι] : ι ↪ ℕ :=
  (Fintype.equivFin ι).toEmbedding.trans Fin.valEmbedding

/-- The page with an outcome of weight `m i` for each `i`. -/
noncomputable def pageOf {ι : Type} [Fintype ι] (m : ι → ℝ) (pos : ∀ i, 0 < m i)
    (one : ∑ i, m i = 1) : Page where
  lines := Finset.univ.map (enc ι)
  weight := Function.extend (enc ι) m 0
  pos l hl := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hl
    rw [(enc ι).injective.extend_apply]
    exact pos i
  zero_out l hl :=
    Function.extend_apply' _ _ _ fun ⟨i, hi⟩ =>
      hl (hi ▸ Finset.mem_map_of_mem _ (Finset.mem_univ i))
  sum_one := by
    rw [Finset.sum_map, ← one]
    exact Finset.sum_congr rfl fun i _ => (enc ι).injective.extend_apply _ _ i

theorem pageOf_weight {ι : Type} [Fintype ι] (m : ι → ℝ) (pos : ∀ i, 0 < m i)
    (one : ∑ i, m i = 1) (i : ι) : (pageOf m pos one).weight (enc ι i) = m i :=
  (enc ι).injective.extend_apply _ _ i

end ForecastBound
