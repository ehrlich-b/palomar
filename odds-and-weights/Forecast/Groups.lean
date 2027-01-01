/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Forecast.Pages
public import Forecast.Wheels
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.BigOperators

/-!
# One step costs at most `ε`, and `n` steps cost at most `n * ε`

`every_group`: put one fine page `Q` behind the current page. The wheels of `Forecast/Wheels.lean`
deal out its pieces to the real next page in `N + 1` ways, all with the same parents. By `next_near`
each way costs at most `ε`, and in the average over the ways the event gets its fair share of every
parent, up to `1 / (N + 1)`.

`through_time`: dividing in proportion to the weights never makes the largest error over all events
bigger (`plain_contracts`), so each step adds at most `ε`.
-/

@[expose] public section

namespace ForecastBound

variable {r : History → ℕ → ℕ → ℝ} {τ ε : ℝ}

/-! ## Dividing in proportion to the weights -/

/-- The amount `h` of the parent, divided in proportion to the weights. -/
noncomputable def plain (P Q : Page) (k : ℕ → ℕ) (h : ℕ → ℝ) (i : ℕ) : ℝ :=
  h (k i) * (Q.weight i / P.weight (k i))

theorem sum_plain {P Q : Page} {k : ℕ → ℕ} (c : Refines k P Q) (v : ℕ → ℝ) {A : Finset ℕ}
    (hA : A ⊆ Q.lines) : ∑ i ∈ A, plain P Q k v i =
      ∑ j ∈ P.lines, v j * ((∑ i ∈ A with k i = j, Q.weight i) / P.weight j) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := A) (t := P.lines) (g := k)
    fun i hi => c.1 i (hA hi)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [plain, (Finset.mem_filter.1 hi).2]; ring

/-- **Proportional division never makes an error bigger.** If every event has a sum of size at most
`ε` before, every event has one after. -/
theorem plain_contracts {P Q : Page} {k : ℕ → ℕ} (c : Refines k P Q) (v : ℕ → ℝ)
    (hv : ∀ B ⊆ P.lines, |∑ j ∈ B, v j| ≤ ε) {A : Finset ℕ} (hA : A ⊆ Q.lines) :
    |∑ i ∈ A, plain P Q k v i| ≤ ε := by
  rw [sum_plain c v hA]
  have w0 : ∀ j ∈ P.lines, 0 ≤ (∑ i ∈ A with k i = j, Q.weight i) / P.weight j := fun j _ =>
    div_nonneg (Finset.sum_nonneg fun _ _ => Q.weight_nonneg _) (P.weight_nonneg _)
  have w1 : ∀ j ∈ P.lines, (∑ i ∈ A with k i = j, Q.weight i) / P.weight j ≤ 1 := fun j hj => by
    rw [div_le_one (P.pos j hj), c.2 j hj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hA)
      fun _ _ _ => Q.weight_nonneg _
  set w := fun j => (∑ i ∈ A with k i = j, Q.weight i) / P.weight j
  have up : ∑ j ∈ P.lines, v j * w j ≤ ∑ j ∈ P.lines with 0 ≤ v j, v j := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun j hj => ?_
    split_ifs with h
    · nlinarith [w1 j hj, w0 j hj]
    · nlinarith [w0 j hj]
  have down : ∑ j ∈ P.lines with v j < 0, v j ≤ ∑ j ∈ P.lines, v j * w j := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun j hj => ?_
    split_ifs with h
    · nlinarith [w1 j hj, w0 j hj]
    · push Not at h; nlinarith [w0 j hj]
  have a := (abs_le.1 (hv _ (Finset.filter_subset (fun j => 0 ≤ v j) P.lines))).2
  have b := (abs_le.1 (hv _ (Finset.filter_subset (fun j => v j < 0) P.lines))).1
  rw [abs_le]; constructor <;> linarith

/-! ## One step -/

/-- One wheel for each parent, all with the same number of turns. -/
theorem combined {R P : Page} {g : ℕ → ℕ} (c : Refines g R P) (G : Finset ℕ) (N : ℕ) :
    ∃ (I : Type) (_ft : Fintype I) (w : I → ℝ) (k : Fin (N+1) → I → ℕ),
      (∀ p, 0 < w p) ∧ (∀ t p, k t p ∈ P.lines) ∧
      (∀ t y, y ∈ P.lines → ∑ p, (if k t p = y then w p else 0) = P.weight y) ∧
      (∀ t p, g (k t p) = g (k 0 p)) ∧
      (∀ p, |∑ t, (if k t p ∈ G then (1:ℝ) else 0) - (N+1)*
        part (P.lines.filter fun i => g i = g (k 0 p)) G P.weight| ≤ 1) := by
  classical
  let F := fun a : ℕ => P.lines.filter fun i => g i = a
  let W : ∀ a : R.lines, Wheel (F a) G P.weight N := fun a =>
    Classical.choice (existsWheel (fun i hi => P.pos i (Finset.mem_filter.mp hi).1) N)
  let I := Σ a : R.lines, (W a).I
  let k : Fin (N+1) → I → ℕ := fun t p => (W p.1).give t p.2
  let w : I → ℝ := fun p => (W p.1).wt p.2
  have mem : ∀ t p, k t p ∈ P.lines ∧ g (k t p) = p.1.val :=
    fun t p => Finset.mem_filter.mp ((W p.1).inside t p.2)
  refine ⟨I,inferInstance,w,k,fun p => (W p.1).pos p.2,fun t p => (mem t p).1,?_,
    fun t p => (mem t p).2.trans (mem 0 p).2.symm,?_⟩
  · intro t y hy
    rw [Fintype.sum_sigma]
    change ∑ a : R.lines, ∑ i, (if (W a).give t i = y then (W a).wt i else 0) = _
    simp only [Wheel.recover]
    rw [Finset.sum_coe_sort R.lines (fun a => if y ∈ F a then P.weight y else 0)]
    simp only [F, Finset.mem_filter, hy, true_and, Finset.sum_ite_eq, c.1 y hy, ite_true]
  · intro p
    rw [(mem 0 p).2]
    exact (W p.1).visits p.2

theorem finite_turns (h : Accounting r) (l : Causal r) (ht : 0 < τ) (b : SkipBound τ ε r)
    (S : History) (n : ℕ) {G : Finset ℕ} (hG : G ⊆ (S.page (n+1)).lines) (N : ℕ) :
    (N+1:ℝ)*|∑ i ∈ G, r S (n+1) i - ∑ i ∈ G, proportional r S n i| ≤ (N+1)*ε + 1 := by
  classical
  let R := S.page n
  let P := S.page (n+1)
  let g := S.back n
  have c : Refines g R P := S.flows n
  obtain ⟨I,ft,w,k,hw,mem,fiber,up,vis⟩ := combined c G N
  have one : ∑ p, w p = 1 := by
    rw [← P.sum_one, ← Finset.sum_fiberwise_of_maps_to (s:=Finset.univ) (t:=P.lines)
      (g:=k 0) (fun i _ => mem 0 i)]
    exact Finset.sum_congr rfl fun i hi => by rw [Finset.sum_filter]; exact fiber 0 i hi
  -- the fine page, and the `N + 1` ways to deal it out
  let Q := pageOf w hw one
  let d : Fin (N+1) → ℕ → ℕ := fun t => Function.extend (enc I) (k t) 0
  have de : ∀ t p, d t (enc I p) = k t p := fun t p => (enc I).injective.extend_apply _ _ p
  have cd : ∀ t, Refines (d t) P Q := by
    intro t
    constructor
    · intro i hi
      obtain ⟨p,-,rfl⟩ := Finset.mem_map.mp hi
      rw [de]; exact mem t p
    · intro y hy
      change _ = ∑ i ∈ (Finset.univ.map (enc I)).filter _, _
      rw [Finset.sum_filter, Finset.sum_map]
      simp only [de, Q, pageOf_weight]
      exact (fiber t y hy).symm
  have same : ∀ t, ∀ i ∈ Q.lines, (g ∘ d t) i = (g ∘ d 0) i := by
    intro t i hi
    obtain ⟨p,-,rfl⟩ := Finset.mem_map.mp hi
    simp only [Function.comp_apply, de, up t]
  let f := g ∘ d 0
  have cf : Refines f R Q := refines_comp c (cd 0)
  let v := next r S n Q f cf
  let s : I → ℝ := fun p => v (enc I p)
  have pos : ∀ p, 0 ≤ s p := fun p =>
    next_nonneg h S n cf (Finset.mem_map_of_mem _ (Finset.mem_univ p))
  have tot : ∑ p, s p = 1 := by
    have q := next_total h S n cf
    change ∑ p ∈ Finset.univ.map (enc I), v p = 1 at q
    rwa [Finset.sum_map] at q
  let V := ∑ i ∈ G, r S (n+1) i
  have near : ∀ t, |V - ∑ p, (if k t p ∈ G then s p else 0)| ≤ ε := by
    intro t
    have q := next_near h l ht b S n c (cd t) hG
    rw [Finset.sum_congr rfl (fun i hi =>
        next_congr l S n (refines_comp c (cd t)) cf (same t) (Finset.mem_filter.mp hi).1),
      Finset.sum_congr rfl (fun i hi => (here_next l S n (hG hi)).symm)] at q
    change |V - ∑ i ∈ (Finset.univ.map (enc I)).filter (fun i => d t i ∈ G), v i| ≤ ε at q
    rw [Finset.sum_filter, Finset.sum_map] at q
    simp only [de] at q
    exact q
  let x := fun a => part (P.lines.filter fun i => g i = a) G P.weight
  have target : ∑ i ∈ G, proportional r S n i = ∑ p, s p * x (g (k 0 p)) := by
    change ∑ i ∈ G, plain R P g (r S n) i = _
    rw [sum_plain c _ hG, ← Finset.sum_fiberwise_of_maps_to (s:=Finset.univ)
      (t:=R.lines) (g:=fun p => g (k 0 p)) (fun p _ => c.1 _ (mem 0 p))]
    refine Finset.sum_congr rfl fun a ha => ?_
    have frac : (∑ i ∈ G with g i = a, P.weight i) / R.weight a = x a := by
      unfold x part
      rw [c.2 a ha]
      congr 2
      ext i
      simp only [Finset.mem_filter]
      exact ⟨fun u => ⟨⟨hG u.1,u.2⟩,u.1⟩,fun u => ⟨u.2,u.1.2⟩⟩
    have share : r S n a = ∑ p with g (k 0 p) = a, s p := by
      rw [next_sum h l S n cf ha]
      change ∑ i ∈ (Finset.univ.map (enc I)).filter _, v i = _
      rw [Finset.sum_filter,Finset.sum_map,Finset.sum_filter]
      simp only [s, f, Function.comp_apply, de]
    rw [share,frac,Finset.sum_mul]
    exact Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
  have av := average_once s (fun t p => k t p ∈ G) near
  push_cast at av
  let C := fun p => ∑ t, (if k t p ∈ G then (1:ℝ) else 0)
  have sp : |∑ p, s p * C p - (N+1) * ∑ p, s p * x (g (k 0 p))| ≤ 1 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact (Finset.sum_le_sum (g:=s) fun p _ => by
      rw [show s p * C p - (N+1) * (s p * x (g (k 0 p))) =
        s p * (C p - (N+1) * x (g (k 0 p))) by ring, abs_mul, abs_of_nonneg (pos p)]
      exact mul_le_of_le_one_right (pos p) (vis p)).trans_eq tot
  rw [target, show (N+1:ℝ)*|V - ∑ p, s p * x (g (k 0 p))| =
    |(N+1)*V - (N+1)*∑ p, s p * x (g (k 0 p))| by
      rw [← mul_sub, abs_mul, abs_of_pos (show 0 < (N:ℝ)+1 by positivity)]]
  exact (abs_sub_le _ (∑ p, s p * C p) _).trans (add_le_add av sp)

/-- **One step.** The forecast of an event on the next page is within `ε` of the proportional
division of the current forecast. -/
theorem every_group (h : Accounting r) (l : Causal r) (ht : 0 < τ) (b : SkipBound τ ε r)
    (S : History) (n : ℕ) {G : Finset ℕ} (hG : G ⊆ (S.page (n+1)).lines) :
    |∑ i ∈ G, r S (n+1) i - ∑ i ∈ G, proportional r S n i| ≤ ε := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨N,hN⟩ := exists_nat_gt (1/δ)
  rw [div_lt_iff₀ hδ] at hN
  apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ)+1 by positivity)
  linarith only [finite_turns h l ht b S n hG N,hN,hδ]

/-! ## Many steps -/

theorem ancestor_mem (S : History) :
    ∀ (n : ℕ) {i : ℕ}, i ∈ (S.page n).lines → ancestor S n i ∈ (S.page 0).lines
  | 0, _, hi => hi
  | n + 1, i, hi => ancestor_mem S n ((S.flows n).1 i hi)

theorem propagated_zero (r : History → ℕ → ℕ → ℝ) (S : History) {i : ℕ}
    (hi : i ∈ (S.page 0).lines) : propagated r S 0 i = r S 0 i := by
  simp only [propagated, ancestor]
  rw [div_self ((S.page 0).pos i hi).ne', mul_one]

theorem propagated_succ (r : History → ℕ → ℕ → ℝ) (S : History) (n : ℕ) {i : ℕ}
    (hi : i ∈ (S.page (n + 1)).lines) : propagated r S (n + 1) i =
      plain (S.page n) (S.page (n + 1)) (S.back n) (propagated r S n) i := by
  have ha := (S.flows n).1 i hi
  have p1 := ((S.page n).pos _ ha).ne'
  have p0 := ((S.page 0).pos _ (ancestor_mem S n ha)).ne'
  simp only [propagated, ancestor, plain]
  field_simp

/-- **Many steps.** After `n` steps the forecast of an event is within `n * ε` of what the initial
forecasts and the weights say. -/
theorem through_time (h : Accounting r) (l : Causal r) (ht : 0 < τ) (b : SkipBound τ ε r)
    (S : History) (n : ℕ) :
    ∀ G ⊆ (S.page n).lines, |∑ i ∈ G, (r S n i - propagated r S n i)| ≤ n*ε := by
  induction n with
  | zero =>
    intro G hG
    rw [Finset.sum_eq_zero fun i hi => sub_eq_zero.mpr (propagated_zero r S (hG hi)).symm]
    simp
  | succ n ih =>
    intro G hG
    have first := every_group h l ht b S n hG
    have rest := plain_contracts (S.flows n) (fun i => r S n i - propagated r S n i) ih hG
    have eq : ∑ i ∈ G, plain (S.page n) (S.page (n+1)) (S.back n)
        (fun i => r S n i - propagated r S n i) i =
        ∑ i ∈ G, (proportional r S n i - propagated r S (n+1) i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [propagated_succ r S n (hG hi)]
      unfold proportional plain; ring
    rw [eq,Finset.sum_sub_distrib] at rest
    rw [Finset.sum_sub_distrib]
    push_cast
    refine (abs_sub_le _ (∑ i ∈ G, proportional r S n i) _).trans ?_
    linarith only [first,rest]

end ForecastBound
