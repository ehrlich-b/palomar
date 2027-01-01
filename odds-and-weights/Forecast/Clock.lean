/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Forecast.Scope

/-!
# A clock for the last split

A wait of exactly `a` on a page of width `D - 1` marks each live outcome with its weight.
Each child inherits the most recent mark on its line of descent. Before full width a marked
outcome still has that weight. At full width the mark records the size of the family to which
a binary division rule applies. No later split is possible.

Removing a wait different from `a` never changes a mark on the next page. For positive `a`,
this includes every sufficiently short wait.
-/

@[expose] public section

namespace ForecastBound

variable {D : ℕ} {P Q : Page} {g : ℕ → ℕ} {S T : History} {a : ℝ}

/-! ## Counting children -/

/-- Every family is nonempty. Each other family needs at least one place. -/
theorem width_gap (c : Refines g P Q) {a : ℕ} (ha : a ∈ P.lines) :
    1 ≤ (Q.lines.filter fun i => g i = a).card ∧
    (Q.lines.filter fun i => g i = a).card + (P.lines.card - 1) ≤ Q.lines.card := by
  have live : ∀ j ∈ P.lines, 1 ≤ (Q.lines.filter fun i => g i = j).card := by
    intro j hj
    have hp := P.pos _ hj
    rw [c.2 j hj] at hp
    obtain ⟨i, hi, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp.ne'
    exact Finset.card_pos.mpr ⟨i,hi⟩
  have sum := Finset.sum_card_fiberwise_eq_card_filter Q.lines P.lines g
  rw [Finset.filter_true_of_mem c.1, ← Finset.add_sum_erase _ _ ha] at sum
  refine ⟨live a ha,?_⟩
  rw [← sum]
  apply Nat.add_le_add_left
  have z := Finset.sum_le_sum (s:=P.lines.erase a) (f:=fun _ => 1)
    (g:=fun j => (Q.lines.filter fun i => g i = j).card) fun j hj => live j (Finset.mem_erase.mp hj).2
  simpa [Finset.card_erase_of_mem ha] using z

theorem width_mono (c : Refines g P Q) : P.lines.card ≤ Q.lines.card := by
  obtain ⟨a,ha,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ i ∈ P.lines, P.weight i ≠ 0 by rw [P.sum_one]; exact one_ne_zero)
  have := width_gap c ha
  omega

theorem equal_width (c : Refines g P Q) (le : Q.lines.card ≤ P.lines.card)
    {i : ℕ} (hi : i ∈ Q.lines) : Q.weight i = P.weight (g i) := by
  have ha := c.1 i hi
  have z := width_gap c ha
  have one : Q.lines.filter (fun j => g j = g i) = {i} := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · exact Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hi,rfl⟩)
    rw [Finset.card_singleton]
    omega
  rw [c.2 _ ha,one,Finset.sum_singleton]

/-! ## Dividing a family with one or two children -/

/-- A division rule preserves a singleton and splits a pair into nonnegative shares.
The first argument is the parent weight, the second the child weight. -/
structure Division where
  val : ℝ → ℝ → ℝ
  alone : ∀ x, val x x = x
  pair : ∀ x y, 0 < x → 0 < y → val (x+y) x + val (x+y) y = x+y
  pos : ∀ x y, 0 < x → 0 < y → 0 ≤ val (x+y) x

/-- z is the freely chosen share of the smaller sibling. -/
noncomputable def pickDivision (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) : Division where
  val M x := if M=x then x else if 2*x < M then z*M else if 2*x = M then x else (1-z)*M
  alone x := ite_eq_left rfl
  pair x y hx hy := by
    rw [ite_eq_right (show x+y ≠ x by linarith),ite_eq_right (show x+y ≠ y by linarith)]
    rcases lt_trichotomy x y with h|h|h
    · rw [ite_eq_left (show 2*x < x+y by linarith),ite_eq_right (show ¬ 2*y < x+y by linarith),
        ite_eq_right (show 2*y ≠ x+y by linarith)]
      ring
    · subst y
      rw [ite_eq_right (show ¬ 2*x < x+x by linarith),ite_eq_left (show 2*x = x+x by ring)]
    · rw [ite_eq_left (show 2*y < x+y by linarith),ite_eq_right (show ¬ 2*x < x+y by linarith),
        ite_eq_right (show 2*x ≠ x+y by linarith)]
      ring
  pos x y hx hy := by
    have p := sub_nonneg.mpr hz'
    split_ifs <;> positivity

theorem Division.distribute (F : Division) (c : Refines g P Q) (gap : Q.lines.card ≤ P.lines.card + 1)
    {j : ℕ} (hj : j ∈ P.lines) :
    (∀ i ∈ Q.lines.filter (fun i => g i = j), 0 ≤ F.val (P.weight j) (Q.weight i)) ∧
    (∑ i ∈ Q.lines with g i = j, F.val (P.weight j) (Q.weight i)) = P.weight j := by
  have w := width_gap c hj
  have eq := c.2 j hj
  rcases (show (Q.lines.filter fun i => g i = j).card = 1 ∨
      (Q.lines.filter fun i => g i = j).card = 2 by omega) with h | h
  · obtain ⟨x,hx⟩ := Finset.card_eq_one.mp h
    have px := Q.pos x (Finset.mem_filter.mp
      (show x ∈ Q.lines.filter (fun i => g i = j) by simp [hx])).1
    rw [hx, Finset.sum_singleton] at eq
    simp [hx, eq, F.alone, px.le]
  · obtain ⟨x,y,ne,hxy⟩ := Finset.card_eq_two.mp h
    have px := Q.pos x (Finset.mem_filter.mp
      (show x ∈ Q.lines.filter (fun i => g i = j) by simp [hxy])).1
    have py := Q.pos y (Finset.mem_filter.mp
      (show y ∈ Q.lines.filter (fun i => g i = j) by simp [hxy])).1
    rw [hxy, Finset.sum_pair ne] at eq
    rw [hxy, Finset.sum_pair ne, eq]
    refine ⟨?_, F.pair _ _ px py⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact F.pos _ _ px py
    · rw [Finset.mem_singleton.mp hi, add_comm]
      exact F.pos _ _ py px

/-! ## Remembering a completed wait -/

/-- A mark records the weight of the last ancestor who waited exactly `a` at width `D - 1`. -/
noncomputable def mark (D : ℕ) (a : ℝ) (S : History) : ℕ → ℕ → Option ℝ
  | 0, _ => none
  | n + 1, i =>
    if (S.page n).lines.card + 1 = D ∧ S.wait n = a then
      some ((S.page n).weight (S.back n i))
    else mark D a S n (S.back n i)

/-- An unmarked line reports its weight. A marked line uses the binary division rule. -/
noncomputable def play (F : Division) (D : ℕ) (a : ℝ) (S : History) (n i : ℕ) : ℝ :=
  match mark D a S n i with
  | none => (S.page n).weight i
  | some M => F.val M ((S.page n).weight i)

/-- Below capacity a mark can only have travelled along one-child families. -/
theorem mark_below {n i : ℕ} (small : (S.page n).lines.card < D) (hi : i ∈ (S.page n).lines)
    {M : ℝ} (hm : mark D a S n i = some M) :
    (S.page n).lines.card + 1 = D ∧ M = (S.page n).weight i := by
  induction n generalizing i with
  | zero => simp [mark] at hm
  | succ n ih =>
    have mono := width_mono (S.flows n)
    have prev : (S.page n).lines.card + 1 = D ∧ M = (S.page n).weight (S.back n i) := by
      rw [mark] at hm
      split at hm
      · rename_i h
        exact ⟨h.1, (Option.some.inj hm).symm⟩
      · exact ih (mono.trans_lt small) ((S.flows n).1 i hi) hm
    exact ⟨by omega, prev.2.trans (equal_width (S.flows n) (by omega) hi).symm⟩

theorem early (F : Division) (a : ℝ) {n i : ℕ} (small : (S.page n).lines.card < D)
    (hi : i ∈ (S.page n).lines) : play F D a S n i = (S.page n).weight i := by
  unfold play
  cases hm : mark D a S n i with
  | none => rfl
  | some M => rw [(mark_below small hi hm).2]; exact F.alone _

theorem mark_agree {n : ℕ} (e : Agree S T n) {i : ℕ} (hi : i ∈ (S.page n).lines) :
    mark D a S n i = mark D a T n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have prev : Agree S T n :=
      ⟨fun u hu => e.page u (by omega), fun u hu => e.back u (by omega),
        fun u hu => e.wait u (by omega)⟩
    have t := n.lt_succ_self
    rw [mark, mark, ← e.page n t.le, ← e.wait n t, ← e.back n t i hi,
      ih prev ((S.flows n).1 i hi)]

theorem play_causal (F : Division) (D : ℕ) (a : ℝ) : Causal (play F D a) := by
  intro S T n p b w i hi
  have e : Agree S T n := ⟨p, b, w⟩
  unfold play
  rw [mark_agree e hi, p n le_rfl]

/-! ## Accounting -/

/-- At full width every step just transports forecasts along a bijection. -/
theorem play_full (F : Division) (a : ℝ) (hs : Fits D S) (n : ℕ)
    (hn : (S.page n).lines.card = D) {i : ℕ} (hi : i ∈ (S.page (n+1)).lines) :
    play F D a S (n+1) i = play F D a S n (S.back n i) := by
  have sz := equal_width (S.flows n) ((hs _).trans_eq hn.symm) hi
  unfold play
  rw [mark, ite_eq_right (fun h => by have := h.1; omega), sz]

/-- Siblings inherit the same mark. Below capacity it is either absent or the weight
of their parent, and in the latter case there are at most two children. -/
theorem flow_play (F : Division) (a : ℝ) (hs : Fits D S) (n j : ℕ)
    (hj : j ∈ (S.page n).lines) :
    (∀ i ∈ (S.page (n+1)).lines.filter (fun i => S.back n i = j),
      0 ≤ play F D a S n j → 0 ≤ play F D a S (n+1) i) ∧
    (∑ i ∈ (S.page (n+1)).lines with S.back n i = j, play F D a S (n+1) i) =
      play F D a S n j := by
  have c := S.flows n
  have lim := hs (n+1)
  rcases (hs n).eq_or_lt with eq | lt
  · have z := width_gap c hj
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp (show
        ((S.page (n+1)).lines.filter fun i => S.back n i = j).card = 1 by omega)
    have t := Finset.mem_filter.mp (show i ∈ (S.page (n+1)).lines.filter
      (fun i => S.back n i = j) by rw [hi]; simp)
    simp [hi, play_full F a hs n eq t.1, t.2]
  rw [early F a lt hj]
  let out := if (S.page n).lines.card + 1 = D ∧ S.wait n = a then some ((S.page n).weight j)
    else mark D a S n j
  have same : ∀ i ∈ (S.page (n+1)).lines.filter (fun i => S.back n i = j),
      mark D a S (n+1) i = out := by
    intro i hi
    rw [mark, (Finset.mem_filter.mp hi).2]
  cases hm : out with
  | none =>
    have point : ∀ i ∈ (S.page (n+1)).lines.filter (fun i => S.back n i = j),
        play F D a S (n+1) i = (S.page (n+1)).weight i := by
      intro i hi
      rw [play, same i hi, hm]
    exact ⟨fun i hi _ => by rw [point i hi]; exact (S.page _).weight_nonneg _,
      (Finset.sum_congr rfl point).trans (c.2 j hj).symm⟩
  | some M =>
    have info : (S.page n).lines.card + 1 = D ∧ M = (S.page n).weight j := by
      unfold out at hm
      split at hm
      · rename_i h
        exact ⟨h.1, (Option.some.inj hm).symm⟩
      · exact mark_below lt hj hm
    have z := F.distribute c (by omega) hj
    have point : ∀ i ∈ (S.page (n+1)).lines.filter (fun i => S.back n i = j),
        play F D a S (n+1) i = F.val ((S.page n).weight j) ((S.page (n+1)).weight i) := by
      intro i hi
      rw [play, same i hi, hm, info.2]
    exact ⟨fun i hi _ => by rw [point i hi]; exact z.1 i hi,
      (Finset.sum_congr rfl point).trans z.2⟩

theorem play_totals (F : Division) (a : ℝ) (hs : Fits D S) (t : ℕ) :
    (∀ i ∈ (S.page t).lines, 0 ≤ play F D a S t i) ∧
      ∑ i ∈ (S.page t).lines, play F D a S t i = 1 := by
  induction t with
  | zero => exact ⟨fun _ _ => (S.page 0).weight_nonneg _, (S.page 0).sum_one⟩
  | succ t ih =>
    have c := S.flows t
    constructor
    · intro i hi
      exact (flow_play F a hs t _ (c.1 i hi)).1 i (Finset.mem_filter.mpr ⟨hi,rfl⟩)
        (ih.1 _ (c.1 i hi))
    · rw [← Finset.sum_fiberwise_of_maps_to (s := (S.page (t+1)).lines)
        (t := (S.page t).lines) (g := S.back t) c.1]
      exact (Finset.sum_congr rfl fun j hj => (flow_play F a hs t j hj).2).trans ih.2

theorem play_capped (F : Division) (D : ℕ) (a : ℝ) : Capped D (play F D a) where
  nonneg _ hs t := (play_totals F a hs t).1
  sum_one _ hs t := (play_totals F a hs t).2
  parent_sum _ hs t j hj := (flow_play F a hs t j hj).2.symm
  causal S T _ _ := play_causal F D a S T

/-! ## The two time tests -/

/-- The two parent maps compose at a deleted stage. If no new mark is created there,
the original mark travels along this composite. -/
theorem mark_skip (D : ℕ) (n : ℕ) (ne : S.wait (n+1) ≠ a)
    {i : ℕ} (hi : i ∈ (S.page (n+2)).lines) :
    mark D a S (n+2) i = mark D a (S.skip n) (n+1) i := by
  have live := (S.flows n).1 _ ((S.flows (n+1)).1 i hi)
  have e := mark_agree (D := D) (a := a) (agree_skip S n)
    (i := S.back n (S.back (n+1) i)) (by rw [skip_page_old S le_rfl]; exact live)
  rw [mark, ite_eq_right (fun h => ne h.2), mark, mark, skip_page_old S le_rfl, skip_back,
    Function.comp_apply, e, show (S.skip n).wait n = S.wait n from ite_eq_left le_rfl]

/-- For the marked clock, every duration except the chosen one passes the exact test. -/
theorem play_exact (F : Division) (D : ℕ) {d : ℝ} (ne : d ≠ a) :
    ExactAt D d (play F D a) := by
  intro S _ n dur G sub
  refine Finset.sum_congr rfl fun i hi => ?_
  unfold play
  rw [mark_skip D n (fun h => ne (dur.symm.trans h)) (sub hi), skip_page]

/-- All sufficiently short positive waits are unmarked. -/
theorem play_vanishing (F : Division) (D : ℕ) (ha : 0 < a) :
    Vanishing D (play F D a) := by
  intro S hs n i hi η hη
  refine ⟨a, ha, fun d hd lt => ?_⟩
  have q := play_exact F D lt.ne (S.retime (n+1) d hd) hs n (ite_eq_left rfl) {i}
    (Finset.singleton_subset_iff.mpr hi)
  rw [Finset.sum_singleton, Finset.sum_singleton, retime_skip] at q
  rwa [q, sub_self, abs_zero]

end ForecastBound
