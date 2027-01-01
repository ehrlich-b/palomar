/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Wheels

Given positive weights `m` on a finite set `F` and an event `G`, `existsWheel` cuts the weights into
finitely many pieces that can be dealt out to `F` in `N + 1` ways. Every way gives each element of
`F` exactly its weight, and every piece lands in `G` in the fair number of the ways, up to one.

If both the event and its complement carry weight, each pair of elements on opposite sides of the
event gets two circular rows of `N + 1` slots. Turning all the rows by the same amount preserves
every weight, and the two row thicknesses interpolate the slot at the boundary.
-/

@[expose] public section

namespace ForecastBound

/-! ## Counting -/

theorem count_lt (M c : ℕ) (hc : c ≤ M) (A B : ℝ) :
    ∑ j : Fin M, (if (j : ℕ) < c then A else B) = c * A + ((M : ℝ) - c) * B := by
  classical
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, Fin.card_filter_val_lt, min_eq_right hc]
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M))) (fun j : Fin M => (j : ℕ) < c)
  rw [Finset.card_univ, Fintype.card_fin, Fin.card_filter_val_lt, min_eq_right hc] at this
  have h3 : (Finset.univ.filter fun j : Fin M => ¬ (j : ℕ) < c).card = M - c := by omega
  rw [h3, Nat.cast_sub hc]

/-- Slot `j`, turned by every `t`, lands below `c` exactly `c` times. -/
theorem count_turns (N c : ℕ) (hc : c ≤ N + 1) (j : Fin (N + 1)) :
    ∑ t : Fin (N + 1), (if ((j + t : Fin (N + 1)) : ℕ) < c then (1 : ℝ) else 0) = c := by
  have := Equiv.sum_comp (Equiv.addLeft j) (fun s : Fin (N + 1) => if (s : ℕ) < c then (1 : ℝ) else 0)
  simp only [Equiv.coe_addLeft] at this
  exact this.trans (by rw [count_lt _ _ hc]; ring)

/-- If a number is within `ε` of a sum for each of `M` ways, it is so on average. -/
theorem average_once {ι : Type} [Fintype ι] {M : ℕ} {V ε : ℝ} (s : ι → ℝ) (hit : Fin M → ι → Prop) [∀ t p, Decidable (hit t p)]
    (near : ∀ t, |V - ∑ p, (if hit t p then s p else 0)| ≤ ε) :
    |M * V - ∑ p, s p * ∑ t, (if hit t p then (1 : ℝ) else 0)| ≤ M * ε := by
  have e : ∑ p, s p * ∑ t, (if hit t p then (1 : ℝ) else 0) = ∑ t, ∑ p, (if hit t p then s p else 0) := by
    simp only [Finset.mul_sum, mul_ite, mul_one, mul_zero]
    exact Finset.sum_comm
  have f : (M : ℝ) * V - ∑ t, ∑ p, (if hit t p then s p else 0) = ∑ t : Fin M, (V - ∑ p, (if hit t p then s p else 0)) := by
    rw [Finset.sum_sub_distrib]; simp
  rw [e, f]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun t _ => near t).trans ?_)
  simp

/-! ## Wheels -/

/-- Interpolate between the two adjacent visit counts. If the target count is integral,
use two positive rows of half thickness with the same count. -/
theorem layers {U V : ℝ} (hu : 0 < U) (hv : 0 < V) (N : ℕ) :
    ∃ (c : Bool → ℕ) (ρ : Bool → ℝ), (∀ b, c b ≤ N+1) ∧ (∀ b, 0 < ρ b) ∧
      ((c true : ℝ)*ρ true + c false*ρ false)*V = 1 ∧
      (((N+1 : ℝ)-c true)*ρ true + ((N+1 : ℝ)-c false)*ρ false)*U = 1 ∧
      ∀ b, |(c b : ℝ) - (N+1)*(U/(U+V))| ≤ 1 := by
  let M : ℝ := N+1
  have hp : 0 < M := by unfold M; positivity
  have hp' : 0 < U+V := by linarith
  let x := M*(U/(U+V))
  have hx : x*(U+V) = M*U := by unfold x; field_simp
  have hx0 : 0 ≤ x := by unfold x; positivity
  have hx1 : x < M := by
    apply lt_of_mul_lt_mul_right _ hp'.le
    nlinarith
  let j := ⌊x⌋₊
  have lo : (j : ℝ) ≤ x := Nat.floor_le hx0
  have hi : x < (j : ℝ)+1 := Nat.lt_floor_add_one _
  have hj : j < N+1 := by
    have : (j : ℝ) < (N:ℝ)+1 := lo.trans_lt hx1
    exact_mod_cast this
  let a := (U+V)/(M*U*V)
  have ha : 0 < a := by unfold a; positivity
  have e : x*a*V = 1 := by unfold a x; field_simp
  have f : (M-x)*a*U = 1 := by unfold a x; field_simp; ring
  change ∃ (c : Bool → ℕ) (ρ : Bool → ℝ), (∀ b, c b ≤ N+1) ∧ (∀ b, 0 < ρ b) ∧
    ((c true : ℝ)*ρ true + c false*ρ false)*V = 1 ∧
    ((M-c true)*ρ true + (M-c false)*ρ false)*U = 1 ∧ ∀ b, |(c b : ℝ)-x| ≤ 1
  rcases lo.eq_or_lt with hjx|hjx
  · refine ⟨fun _ => j, fun _ => a/2, fun _ => hj.le, fun _ => by positivity, ?_, ?_, ?_⟩
    · rw [hjx]; linarith
    · rw [hjx]; linarith
    · intro b; rw [hjx]; norm_num
  · refine ⟨fun b => cond b (j+1) j, fun b => cond b ((x-j)*a) (((j:ℝ)+1-x)*a),
      ?_, ?_, ?_, ?_, ?_⟩
    · rintro (_|_) <;> simp <;> omega
    · rintro (_|_) <;> simp only [Bool.cond_false, Bool.cond_true] <;>
        exact mul_pos (sub_pos.mpr (by linarith)) ha
    · simp only [Bool.cond_false, Bool.cond_true]; push_cast; linarith
    · simp only [Bool.cond_false, Bool.cond_true]; push_cast; linarith
    · rintro (_|_) <;> simp only [Bool.cond_false, Bool.cond_true] <;>
        push_cast <;> rw [abs_le] <;> constructor <;> linarith

noncomputable def part (F G : Finset ℕ) (m : ℕ → ℝ) :=
  (∑ i ∈ F with i ∈ G, m i) / ∑ i ∈ F, m i

structure Wheel (F G : Finset ℕ) (m : ℕ → ℝ) (N : ℕ) where
  I : Type
  [ft : Fintype I]
  wt : I → ℝ
  pos : ∀ i, 0 < wt i
  give : Fin (N+1) → I → ℕ
  inside : ∀ t i, give t i ∈ F
  recover : ∀ t y, ∑ i, (if give t i = y then wt i else 0) = if y ∈ F then m y else 0
  visits : ∀ i, |∑ t, (if give t i ∈ G then (1:ℝ) else 0) - (N+1)*part F G m| ≤ 1

attribute [instance] Wheel.ft

theorem pureRow {F G : Finset ℕ} {m : ℕ → ℝ} (hm : ∀ i ∈ F, 0 < m i)
    (N : ℕ) (h : ∀ i ∈ F, (if i ∈ G then (1:ℝ) else 0) = part F G m) :
    Nonempty (Wheel F G m N) := by
  refine ⟨⟨↥F, fun i => m i, fun i => hm i i.2, fun _ i => i, fun _ i => i.2, ?_, ?_⟩⟩
  · intro t y
    rw [Finset.sum_coe_sort F (fun i => if i = y then m i else 0), Finset.sum_ite_eq']
  · intro i
    simp only [h i i.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; simp

theorem slots (N : ℕ) (t : Fin (N+1)) (c : ℕ) (hc : c ≤ N+1)
    (A B y : ℕ) (w : ℝ) :
    ∑ j : Fin (N+1), (if (if ((j+t : Fin (N+1)) : ℕ) < c then A else B) = y then w else 0) =
    c * (if A = y then w else 0) + ((N+1:ℝ)-c) * (if B = y then w else 0) := by
  rw [← Equiv.sum_comp (Equiv.addRight (-t)) (fun j : Fin (N+1) =>
    if (if ((j+t : Fin (N+1)) : ℕ) < c then A else B) = y then w else 0)]
  simp only [Equiv.coe_addRight, add_assoc, neg_add_cancel, add_zero]
  have z := count_lt (N+1) c hc (if A = y then w else 0) (if B = y then w else 0)
  push_cast at z
  rw [← z]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : (j : ℕ) < c <;> simp only [h,ite_true,ite_false]

theorem mixed {F G : Finset ℕ} {m : ℕ → ℝ} (hm : ∀ i ∈ F, 0 < m i)
    (N : ℕ) (hU : 0 < ∑ i ∈ F with i ∈ G, m i)
    (hV : 0 < ∑ i ∈ F with i ∉ G, m i) : Nonempty (Wheel F G m N) := by
  let A := F.filter fun i => i ∈ G
  let B := F.filter fun i => i ∉ G
  let U := ∑ i ∈ A, m i
  let V := ∑ i ∈ B, m i
  have hsum : (∑ i ∈ F, m i) = U+V := (Finset.sum_filter_add_sum_filter_not F (fun i => i ∈ G) m).symm
  obtain ⟨c,ρ,hc,hρ,ha,hb,hx⟩ := layers (U:=U) (V:=V) hU hV N
  let I := ↥A × ↥B × Bool × Fin (N+1)
  let w : I → ℝ := fun (i,j,b,_) => ρ b * m i * m j
  let g : Fin (N+1) → I → ℕ := fun t (i,j,b,k) =>
    if ((k+t : Fin (N+1)) : ℕ) < c b then i else j
  refine ⟨⟨I,w,?_,g,?_,?_,?_⟩⟩
  · rintro ⟨i,j,b,k⟩
    exact mul_pos (mul_pos (hρ b) (hm i (Finset.mem_filter.mp i.2).1)) (hm j (Finset.mem_filter.mp j.2).1)
  · rintro t ⟨i,j,b,k⟩
    simp only [g]; split
    · exact (Finset.mem_filter.mp i.2).1
    · exact (Finset.mem_filter.mp j.2).1
  · intro t y
    let α := ↑(c true)*ρ true + ↑(c false)*ρ false
    let β := ((N+1:ℝ)-c true)*ρ true + ((N+1:ℝ)-c false)*ρ false
    have rows : ∀ (i : ↥A) (j : ↥B),
        ∑ b, ∑ k, (if g t (i,j,b,k) = y then w (i,j,b,k) else 0) =
        α * (if i.val = y then m i else 0) * m j +
        m i * (β * (if j.val = y then m j else 0)) := by
      intro i j
      simp only [Fintype.sum_bool, g, w, slots N t _ (hc _)]
      unfold α β
      split_ifs <;> ring
    simp only [I, Fintype.sum_prod_type, rows, Finset.sum_add_distrib]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    rw [Finset.sum_coe_sort A (fun i => if i = y then m i else 0),
        Finset.sum_coe_sort B (fun i => if i = y then m i else 0),
        Finset.sum_coe_sort A m, Finset.sum_coe_sort B m, Finset.sum_ite_eq', Finset.sum_ite_eq']
    change α * (if y ∈ A then m y else 0) * V + U * (β * (if y ∈ B then m y else 0)) = _
    have ea : α * V = 1 := ha
    have eb : β * U = 1 := hb
    simp only [A, B, Finset.mem_filter]
    by_cases yf : y ∈ F <;> by_cases yg : y ∈ G <;> simp [yf, yg]
    all_goals nlinarith [congrArg (fun z : ℝ => z * m y) ea, congrArg (fun z : ℝ => z * m y) eb]
  · rintro ⟨i,j,b,k⟩
    have e : ∀ t, (if g t (i,j,b,k) ∈ G then (1:ℝ) else 0) =
        if ((k+t : Fin (N+1)) : ℕ) < c b then (1:ℝ) else 0 := by
      intro t
      simp only [g]; split <;> simp [(Finset.mem_filter.mp i.2).2, (Finset.mem_filter.mp j.2).2]
    rw [Finset.sum_congr rfl (fun t _ => e t), count_turns _ _ (hc b), part, hsum]
    exact hx b

theorem existsWheel {F G : Finset ℕ} {m : ℕ → ℝ} (hm : ∀ i ∈ F, 0 < m i)
    (N : ℕ) : Nonempty (Wheel F G m N) := by
  by_cases a : (F.filter fun i => i ∈ G).Nonempty
  · have hU := Finset.sum_pos (f:=m) (fun i hi => hm i (Finset.mem_filter.mp hi).1) a
    by_cases b : (F.filter fun i => i ∉ G).Nonempty
    · exact mixed hm N hU (Finset.sum_pos (fun i hi => hm i (Finset.mem_filter.mp hi).1) b)
    · have e : ∀ i ∈ F, i ∈ G := fun i hi => by
        by_contra ng; exact b ⟨i,Finset.mem_filter.mpr ⟨hi,ng⟩⟩
      apply pureRow hm N
      intro i hi
      rw [ite_eq_left (e i hi), part, Finset.filter_true_of_mem e, div_self]
      exact (Finset.sum_pos hm ⟨i,hi⟩).ne'
  · apply pureRow hm N
    intro i hi
    have ng : i ∉ G := fun h => a ⟨i,Finset.mem_filter.mpr ⟨hi,h⟩⟩
    rw [ite_eq_right ng, part, Finset.not_nonempty_iff_eq_empty.mp a, Finset.sum_empty, zero_div]

end ForecastBound
