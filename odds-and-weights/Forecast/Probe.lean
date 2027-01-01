/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Forecast.Scope
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Probing a single family

Keep every other parent intact. A binary split of the selected parent reads off the forecast
of any group of children with the same total weight, even on a full page. A third place lets
us compare two equal children with their union. Doubling would make any nonzero deviation
from proportional division unbounded.
-/

@[expose] public section

namespace ForecastBound

variable {D : ℕ} {r : History → ℕ → ℕ → ℝ} {S : History} {n a : ℕ}

/-- Reserve the even labels for parents that do not split. -/
def ev : ℕ ↪ ℕ := ⟨fun m => 2 * m, fun _ _ h => by simpa using h⟩

theorem ev_apply (m : ℕ) : ev m = 2 * m := rfl

/-- Odd labels all belong to the chosen parent. -/
def home (a l : ℕ) : ℕ := if l % 2 = 0 then l / 2 else a

theorem home_even (a m : ℕ) : home a (2 * m) = m := by simp [home]

/-- Unsplit parents retain even labels. Odd labels are the probe outcomes. -/
theorem probe {R : Page} {a : ℕ} (ha : a ∈ R.lines)
    (L : Finset ℕ) (m : ℕ → ℝ) (odd : ∀ i ∈ L, i % 2 = 1)
    (room : R.lines.card + L.card ≤ D+1) (hp : ∀ i ∈ L, 0 < m i)
    (ht : ∑ i ∈ L, m i = R.weight a) :
    ∃ P : Page, P.lines.card ≤ D ∧ Refines (home a) R P ∧
      P.lines = (R.lines.erase a).map ev ∪ L ∧
      (∀ i ∈ L, P.weight i = m i) ∧
      (P.lines.filter fun i => home a i = a) = L := by
  classical
  let X := (R.lines.erase a).map ev
  let w := fun i : ℕ => if i%2 = 0 then R.weight (i/2) else m i
  have we : ∀ j, w (ev j) = R.weight j := by intro j; simp [w,ev_apply]
  have wo : ∀ i ∈ L, w i = m i := fun i hi => by simp [w, odd i hi]
  have go : ∀ i ∈ L, home a i = a := fun i hi => by simp [home,odd i hi]
  have dis : Disjoint X L := by
    rw [Finset.disjoint_left]
    intro i hi h
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    have := odd _ h
    simp [ev_apply] at this
  have card : (X ∪ L).card ≤ D := by
    rw [Finset.card_union_of_disjoint dis, Finset.card_map, Finset.card_erase_of_mem ha]
    have := Finset.card_pos.mpr (show R.lines.Nonempty from ⟨a,ha⟩)
    omega
  have sum : ∑ i ∈ X ∪ L, w i = 1 := by
    rw [Finset.sum_union dis, Finset.sum_map, Finset.sum_congr rfl (fun j _ => we j),
      Finset.sum_congr rfl wo, ht, Finset.sum_erase_add _ _ ha]
    exact R.sum_one
  have wp : ∀ i ∈ X ∪ L, 0 < w i := by
    intro i hi
    rcases Finset.mem_union.mp hi with hm|hm
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hm
      rw [we]; exact R.pos _ (Finset.mem_erase.mp hj).2
    · rw [wo i hm]; exact hp i hm
  let P := pageOn (X ∪ L) w wp sum
  have hP : P.lines = X ∪ L := rfl
  have sz : ∀ i ∈ X ∪ L, P.weight i = w i := fun _ hi => pageOn_weight wp sum hi
  have so : ∀ i ∈ L, P.weight i = m i := fun i hi =>
    (sz i (Finset.mem_union_right X hi)).trans (wo i hi)
  have fibers : ∀ j, (P.lines.filter fun i => home a i = j) =
      if j = a then L else if j ∈ R.lines then {ev j} else ∅ := by
    intro j
    rw [hP, Finset.filter_union]
    have ex : (X.filter fun i => home a i = j) =
        if j ≠ a ∧ j ∈ R.lines then {ev j} else ∅ := by
      ext i; simp only [X,Finset.mem_filter,Finset.mem_map,Finset.mem_erase,ev_apply]
      constructor
      · rintro ⟨⟨k,hk,rfl⟩,q⟩
        rw [home_even] at q; subst j; simp [hk]
      · split_ifs with h
        · intro hi; rw [Finset.mem_singleton.mp hi]
          exact ⟨⟨j,h,rfl⟩,home_even _ _⟩
        · simp
    rw [ex]
    by_cases h : j = a
    · subst j; simp [Finset.filter_true_of_mem go]
    · have empty : (L.filter fun i => home a i = j) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro i hi
        obtain ⟨hi,e'⟩ := Finset.mem_filter.mp hi
        exact h (e'.symm.trans (go i hi))
      simp [h,empty]
  refine ⟨P,hP ▸ card,⟨?_,?_⟩,hP,so,by rw [fibers,ite_eq_left rfl]⟩
  · intro i hi
    rw [hP] at hi
    rcases Finset.mem_union.mp hi with hv|hv
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hv
      rw [ev_apply,home_even]
      exact (Finset.mem_erase.mp hj).2
    · rw [go i hv]; exact ha
  · intro j hj
    rw [fibers]
    by_cases h : j = a
    · subst j; rw [ite_eq_left rfl,Finset.sum_congr rfl so,ht]
    · rw [ite_eq_right h,ite_eq_left hj,Finset.sum_singleton,
        sz (ev j) (Finset.mem_union_left L (Finset.mem_map_of_mem ev (Finset.mem_erase.mpr ⟨h,hj⟩))),we]

/-- The live children of a given parent. -/
def kidsOf (Q : Page) (g : ℕ → ℕ) (a : ℕ) := Q.lines.filter fun i => g i = a

/-- Pull an arbitrary subset of the children through the same binary probe.
    The map equality holds on every natural number. -/
theorem binary_map {R B Q : Page} {g : ℕ → ℕ} {a : ℕ}
    (cb : Refines (home a) R B) (c : Refines g R Q)
    (lines : B.lines = (R.lines.erase a).map ev ∪ {1,3})
    (fib : kidsOf B (home a) a = {1,3})
    (A : Finset ℕ) (sub : A ⊆ kidsOf Q g a) (sz : B.weight 1 = ∑ i ∈ A, Q.weight i) :
    ∃ k, Refines k B Q ∧ home a ∘ k = g ∧ (Q.lines.filter fun i => k i = 1) = A := by
  let k := fun i => if g i = a then (if i ∈ A then 1 else 3) else 2*g i
  have comp : home a ∘ k = g := by
    funext i
    simp only [k, Function.comp_apply]
    split_ifs with z <;> simp [home,z]
  have yes : (Q.lines.filter fun i => k i = 1) = A := by
    ext i; rw [Finset.mem_filter]
    constructor
    · intro z; have e' := z.2
      unfold k at e'; split_ifs at e' <;> first | assumption | omega
    · intro hi
      obtain ⟨hq,eq⟩ := Finset.mem_filter.mp (sub hi)
      exact ⟨hq,by simp [k,hi,eq]⟩
  have one : 1 ∈ B.lines := by simp [lines]
  have odd : ∀ i ∈ Q.lines, g i = a → k i = 1 ∨ k i = 3 := by
    intro i _ hi; simp only [k,ite_eq_left hi]; split <;> simp
  refine ⟨k,⟨?_,?_⟩,comp,yes⟩
  · intro i hi
    rw [lines]
    by_cases e' : g i = a
    · exact Finset.mem_union_right _ (by simpa using odd i hi e')
    · rw [show k i = ev (g i) by simp [k,e',ev_apply]]
      exact Finset.mem_union_left _ (Finset.mem_map_of_mem _ (Finset.mem_erase.mpr ⟨e',c.1 i hi⟩))
  · intro j hj
    rw [lines] at hj
    rcases Finset.mem_union.mp hj with he|ho
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp he
      obtain ⟨ne,hz⟩ := Finset.mem_erase.mp hz
      have eB : (B.lines.filter fun i => home a i = z) = {ev z} := by
        ext i; rw [Finset.mem_filter,Finset.mem_singleton,lines]
        constructor
        · rintro ⟨hi,eq⟩
          rcases Finset.mem_union.mp hi with hi|hi
          · obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hi
            rw [ev_apply,home_even] at eq; rw [eq]
          · simp only [Finset.mem_insert,Finset.mem_singleton] at hi
            rcases hi with rfl|rfl <;> simp [home] at eq <;> exact (ne eq.symm).elim
        · rintro rfl
          exact ⟨Finset.mem_union_left _ (Finset.mem_map_of_mem _ (Finset.mem_erase.mpr ⟨ne,hz⟩)),home_even _ _⟩
      have eq : (Q.lines.filter fun i => k i = ev z) = (Q.lines.filter fun i => g i = z) := by
        ext i; rw [Finset.mem_filter, Finset.mem_filter, ev_apply]
        refine and_congr_right fun _ => ?_
        by_cases h : g i = a
        · rw [show k i = (if i ∈ A then 1 else 3) by simp [k,h],h]
          split <;> omega
        · rw [show k i = 2*g i by simp [k,h]]; omega
      have p := cb.2 z hz
      rw [eB,Finset.sum_singleton] at p
      rw [eq]
      exact p.symm.trans (c.2 z hz)
    · simp only [Finset.mem_insert,Finset.mem_singleton] at ho
      rcases ho with rfl|rfl
      · rw [yes]; exact sz
      · have ha : a ∈ R.lines := by simpa [home] using cb.1 1 one
        have pair : R.weight a = B.weight 1 + B.weight 3 := by
          change (B.lines.filter fun i => home a i = a) = _ at fib
          rw [cb.2 a ha,fib,Finset.sum_pair (by decide : (1:ℕ) ≠ 3)]
        have both : R.weight a = (∑ i ∈ Q.lines with k i = 1, Q.weight i) +
            ∑ i ∈ Q.lines with k i = 3, Q.weight i := by
          have e : R.weight a = ∑ i ∈ Q.lines with g i = a, Q.weight i := c.2 a ha
          rw [e,Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [k]; split_ifs <;> first | omega | simp_all
        rw [yes] at both
        linarith only [sz,both,pair]

/-! ## Doubling and complements -/

/-- Only doubling and taking the complement are used. The bound can be
    imposed just on any nonempty set closed under those two operations. -/
theorem bounded_orbit (E : ℝ → ℝ) (U : ℝ → Prop) (B : ℝ)
    (bound : ∀ x, U x → |E x| ≤ B)
    (step : ∀ x, U x → ∃ y, U y ∧ 2*|E x| ≤ |E y|) {x : ℝ} (hx : U x) :
    E x = 0 := by
  have grow : ∀ n : ℕ, ∃ y, U y ∧ (n+1 : ℝ)*|E x| ≤ |E y| := by
    intro n
    induction n with
    | zero => exact ⟨x,hx,by simp⟩
    | succ n ih =>
      obtain ⟨y,hy,q⟩ := ih
      obtain ⟨z,hz,t⟩ := step y hy
      refine ⟨z,hz,?_⟩
      push_cast
      nlinarith [abs_nonneg (E x)]
  by_contra ne
  have pos := abs_pos.mpr ne
  obtain ⟨n,hn⟩ := exists_nat_gt (B / |E x|)
  rw [div_lt_iff₀ pos] at hn
  obtain ⟨y,hy,gt⟩ := grow n
  linarith [bound y hy]

/-- Complementation reverses the error. Doubling, after taking a complement if necessary,
doubles its absolute value. At the midpoint the error is already zero. -/
theorem twin_law {M w : ℝ} (hm : 0 < M) (q : ℝ → ℝ)
    (pos : ∀ x, 0 < x → x < M → 0 ≤ q x)
    (flip : ∀ x, 0 < x → x < M → q x + q (M-x) = w)
    (twice : ∀ x, 0 < x → 2*x < M → q (x+x) = q x + q x)
    (x : ℝ) (h0 : 0 < x) (h1 : x < M) : q x = w*(x/M) := by
  let E := fun x => q x - w*(x/M)
  have f : ∀ z, 0 < z → z < M → E (M-z) = -E z := by
    intro z hz h
    have p : w*((M-z)/M) = w - w*(z/M) := by field_simp
    unfold E
    rw [p]; linarith [flip z hz h]
  have d : ∀ z, 0 < z → 2*z < M → |E (z+z)| = 2*|E z| := by
    intro z hz h
    rw [show E (z+z) = 2*E z by unfold E; rw [twice z hz h]; ring, abs_mul]
    norm_num
  apply sub_eq_zero.mp
  refine bounded_orbit E (fun y => 0 < y ∧ y < M) w ?_ ?_ (x:=x) ⟨h0,h1⟩
  · rintro z ⟨hz,ht⟩
    have a := pos z hz ht
    have b := pos (M-z) (by linarith) (by linarith)
    have c := flip z hz ht
    have e : 0 ≤ w := by linarith
    have p : 0 ≤ z/M := by positivity
    have h : z/M ≤ 1 := (div_le_one hm).mpr ht.le
    unfold E
    rw [abs_le]
    constructor <;> nlinarith
  · rintro z ⟨hz,ht⟩
    rcases lt_trichotomy (2*z) M with lt|eq|gt
    · exact ⟨z+z,⟨by linarith,by linarith⟩,(d z hz lt).ge⟩
    · have p := f z hz ht
      rw [show M-z=z by linarith] at p
      exact ⟨z,⟨hz,ht⟩,by rw [show E z = 0 by linarith]; simp⟩
    · refine ⟨(M-z)+(M-z),⟨by linarith,by linarith⟩,?_⟩
      rw [d _ (by linarith) (by linarith),f z hz ht,abs_neg]

/-- One canonical binary probe per weight, working even for an arbitrary
    fine page that uses every available place simultaneously. -/
def Reads (D : ℕ) (r : History → ℕ → ℕ → ℝ) (S : History) (n a : ℕ) (q : ℝ → ℝ) : Prop :=
  ∀ (Q : Page) (g : ℕ → ℕ) (c : Refines g (S.page n) Q), Q.lines.card ≤ D →
    ∀ A ⊆ kidsOf Q g a, ∀ x, 0 < x → x < (S.page n).weight a →
      (∑ i ∈ A, Q.weight i) = x → (∑ i ∈ A, next r S n Q g c i) = q x

theorem readout (h : Capped D r) (b : Exact D r)
    (hs : Fits D S) (ha : a ∈ (S.page n).lines) (room : (S.page n).lines.card + 1 ≤ D) :
    ∃ q, Reads D r S n a q ∧ (∀ x, 0 < x → x < (S.page n).weight a → 0 ≤ q x) ∧
      (∀ x, 0 < x → x < (S.page n).weight a → q x + q ((S.page n).weight a - x) = r S n a) := by
  classical
  let R := S.page n
  let M := R.weight a
  have pair : ∀ x : ℝ, 0 < x → x < M →
      ∃ B : Page, B.lines.card ≤ D ∧ Refines (home a) R B ∧
        B.lines = (R.lines.erase a).map ev ∪ {1,3} ∧ B.weight 1 = x ∧ B.weight 3 = M-x ∧
        kidsOf B (home a) a = {1,3} := by
    intro x hx hm
    let m := fun i : ℕ => if i = 1 then x else M-x
    obtain ⟨B,cp,cb,lines,sz,fib⟩ := probe ha {1,3} m (by simp)
      (by simp; omega) (by simp [m,hx,hm]) (by simp [m,M,R])
    exact ⟨B,cp,cb,lines,sz 1 (by simp),sz 3 (by simp),fib⟩
  let q := fun x : ℝ => if hp : 0 < x ∧ x < M then
    next r S n (pair x hp.1 hp.2).choose (home a) (pair x hp.1 hp.2).choose_spec.2.1 1 else 0
  have read : Reads D r S n a q := by
    intro Q g c cq A sub x hx hm eq
    let B := (pair x hx hm).choose
    have cp : B.lines.card ≤ D := (pair x hx hm).choose_spec.1
    have cb : Refines (home a) R B := (pair x hx hm).choose_spec.2.1
    obtain ⟨lines,s1,_,fib⟩ := (pair x hx hm).choose_spec.2.2
    obtain ⟨k,ck,back,yes⟩ := binary_map cb c lines fib A sub (s1.trans eq.symm)
    have z := h.insert_eq b hs n cp cq cb ck (j:=1) (by rw [lines]; simp)
    rw [yes] at z
    rw [Finset.sum_congr rfl fun i hi => h.next_congr hs n (refines_comp cb ck) c cq
      (fun j _ => congrFun back j) (Finset.mem_filter.mp (sub hi)).1] at z
    rw [show q x = next r S n B (home a) cb 1 by unfold q; rw [dite_eq_left (And.intro hx hm)]]
    exact z.symm
  refine ⟨q,read,?_,?_⟩
  · intro x hx hm
    obtain ⟨B,cp,cb,lines,s1,s3,fib⟩ := pair x hx hm
    have u := read B _ cb cp {1} (by rw [fib]; simp) x hx hm (by simpa)
    rw [Finset.sum_singleton] at u
    rw [← u]
    exact h.next_nonneg hs n cb cp (i := 1) (by rw [lines]; simp)
  · intro x hx hm
    obtain ⟨B,cp,cb,_,s1,s3,fib⟩ := pair x hx hm
    have u := read B _ cb cp {1} (by rw [fib]; simp) x hx hm (by simpa)
    have v := read B _ cb cp {3} (by rw [fib]; simp) (M-x) (by exact sub_pos.mpr hm)
      (sub_lt_self M hx) (by simpa)
    unfold kidsOf at fib
    rw [← u,← v,Finset.sum_singleton,Finset.sum_singleton,h.next_sum hs n cb cp ha,
      fib,Finset.sum_pair (by decide : (1:ℕ) ≠ 3)]

theorem twins (ha : a ∈ (S.page n).lines)
    (room : (S.page n).lines.card + 2 ≤ D) {q : ℝ → ℝ} (read : Reads D r S n a q)
    (x : ℝ) (hx : 0 < x) (hm : 2*x < (S.page n).weight a) : q (x+x) = q x + q x := by
  let m := fun i : ℕ => if i = 5 then (S.page n).weight a - 2*x else x
  obtain ⟨P,cp,c,_,sz,fib⟩ := probe ha {1,3,5} m (by simp)
    (by simp; omega) (by simp [m,hx,hm]) (by simp [m]; ring)
  change kidsOf P (home a) a = _ at fib
  have u := read P _ c cp {1} (by rw [fib]; simp) x hx (by linarith) (by
    rw [Finset.sum_singleton]; exact sz 1 (by simp))
  have v := read P _ c cp {3} (by rw [fib]; simp) x hx (by linarith) (by
    rw [Finset.sum_singleton]; exact sz 3 (by simp))
  have z := read P _ c cp {1,3} (by rw [fib]; simp) (x+x) (by linarith) (by linarith) (by
    rw [Finset.sum_pair (by decide : (1:ℕ) ≠ 3),sz 1 (by simp),sz 3 (by simp)]; rfl)
  rw [Finset.sum_singleton] at u v
  rw [← z, Finset.sum_pair (by decide : (1:ℕ) ≠ 3),u,v]

/-- Two free places force a proportional forecast for every child. -/
theorem two_spare (h : Capped D r) (b : Exact D r)
    (hs : Fits D S) (room : (S.page n).lines.card + 2 ≤ D)
    {i : ℕ} (hi : i ∈ (S.page (n+1)).lines) :
    r S (n+1) i = proportional r S n i := by
  have c := S.flows n
  have ha := c.1 i hi
  obtain ⟨q,read,pos,flip⟩ := readout h b hs ha (by omega)
  have hp := (S.page n).pos _ ha
  have hm := (S.page (n+1)).pos _ hi
  rcases (c.weight_le hi).eq_or_lt with eq|lt
  · have only : kidsOf (S.page (n+1)) (S.back n) (S.back n i) = {i} := by
      ext j
      rw [kidsOf,Finset.mem_filter,Finset.mem_singleton]
      exact ⟨fun u => by_contra fun ne => unsplit c hi rfl eq u.1 ne u.2,
        by rintro rfl; exact ⟨hi,rfl⟩⟩
    have add := h.parent_sum S hs n _ ha
    unfold kidsOf at only
    rw [only,Finset.sum_singleton] at add
    rw [proportional,eq,div_self hp.ne',mul_one,add]
  · have z := read _ _ c (hs _) {i} (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hi,rfl⟩))
      _ hm lt (Finset.sum_singleton _ _)
    rw [Finset.sum_singleton] at z
    rw [h.here hs n hi,z]
    exact twin_law hp q pos flip (twins ha room read) _ hm lt

end ForecastBound
