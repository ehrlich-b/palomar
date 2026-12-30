module

/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache License, Version 2.0, as described in the file LICENSE.
Authors: Bryan Ehrlich
-/

public import Mathlib.Data.Rat.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Constructive rational Farkas lemma and integer cut-matrix alternative

Proves Farkas's theorem of alternatives directly over `ℚ` by Fourier-Motzkin induction on
the number of variables, and derives the exact nonnegative-integer contraction certificate
for any finite family of oriented cuts `S : Fin m → Finset (Fin n)`.
-/

@[expose] public section

namespace AmbientCutClassification.Internal

open Finset
open scoped BigOperators

private lemma sum_dite_eq_sum_subtype {R : Type*} [Fintype R] [DecidableEq R]
    (Q : R → Prop) [DecidablePred Q] (g : { r : R // Q r } → ℚ) :
    ∑ r : R, (if h : Q r then g ⟨r, h⟩ else 0) = ∑ x : { r : R // Q r }, g x := by
  rw [← sum_filter_add_sum_filter_not univ Q]
  have hzero : ∑ r ∈ univ.filter (fun r => ¬ Q r), (if h : Q r then g ⟨r, h⟩ else 0) = 0 := by
    refine sum_eq_zero fun r hr => ?_
    exact dite_eq_right_iff.mpr fun h => absurd h (mem_filter.mp hr).2
  rw [hzero, add_zero]
  symm
  refine sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
  · intro x _; exact mem_filter.mpr ⟨mem_univ _, x.2⟩
  · intro x _ y _ hxy; exact Subtype.ext hxy
  · intro r hr; exact ⟨⟨r, (mem_filter.mp hr).2⟩, mem_univ _, rfl⟩
  · intro x _; simp [x.2]

/-- **Rational Farkas lemma (Fourier-Motzkin elimination over `ℚ`):**
For any finite system of linear inequalities `∑ k, A r k * x k ≤ b r`, either there exists
a rational solution `x : Fin p → ℚ`, or there exists a nonnegative rational combination `lam`
canceling every column of `A` with strictly negative right-hand side `∑ r, lam r * b r < 0`. -/
theorem farkas_rat :
    ∀ (p : ℕ) {R : Type} [Fintype R] [DecidableEq R]
      (A : R → Fin p → ℚ) (b : R → ℚ),
      (∃ x : Fin p → ℚ, ∀ r, ∑ k, A r k * x k ≤ b r) ∨
      (∃ lam : R → ℚ, (∀ r, 0 ≤ lam r) ∧ (∀ k, ∑ r, lam r * A r k = 0) ∧
        ∑ r, lam r * b r < 0)
  | 0, R, _, _, A, b => by
      by_cases hall : ∀ r : R, 0 ≤ b r
      · left
        refine ⟨Fin.elim0, fun r => ?_⟩
        simpa using hall r
      · right
        push Not at hall
        obtain ⟨r0, hr0⟩ := hall
        refine ⟨fun r => if r = r0 then 1 else 0, ?_, ?_, ?_⟩
        · intro r; dsimp only; split_ifs <;> norm_num
        · intro k; exact Fin.elim0 k
        · simp [hr0]
  | p + 1, R, _, _, A, b => by
      let Z := { r : R // A r 0 = 0 }
      let P := { r : R // 0 < A r 0 }
      let N := { r : R // A r 0 < 0 }
      let R' := Z ⊕ (P × N)
      let A' : R' → Fin p → ℚ
        | Sum.inl z, k => A z.1 k.succ
        | Sum.inr (pos, neg), k => (-A neg.1 0) * A pos.1 k.succ + A pos.1 0 * A neg.1 k.succ
      let b' : R' → ℚ
        | Sum.inl z => b z.1
        | Sum.inr (pos, neg) => (-A neg.1 0) * b pos.1 + A pos.1 0 * b neg.1
      rcases farkas_rat p A' b' with ⟨x', hx'⟩ | ⟨lam', hlam'_nn, hlam'_col, hlam'_neg⟩
      · -- Case 1: Extend `x' : Fin p → ℚ` to `Fin.cons x0 x'`
        left
        let U (pos : P) : ℚ := (b pos.1 - ∑ k : Fin p, A pos.1 k.succ * x' k) / A pos.1 0
        let L (neg : N) : ℚ := (∑ k : Fin p, A neg.1 k.succ * x' k - b neg.1) / (-A neg.1 0)
        have hLU (pos : P) (neg : N) : L neg ≤ U pos := by
          have hineq := hx' (Sum.inr (pos, neg))
          dsimp only [A', b'] at hineq
          have hsum_split :
              ∑ k : Fin p, ((-A neg.1 0) * A pos.1 k.succ + A pos.1 0 * A neg.1 k.succ) * x' k =
                (-A neg.1 0) * (∑ k : Fin p, A pos.1 k.succ * x' k) +
                A pos.1 0 * (∑ k : Fin p, A neg.1 k.succ * x' k) := by
            simp_rw [add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
          rw [hsum_split] at hineq
          have hp0 : 0 < A pos.1 0 := pos.2
          have hnq0 : 0 < -A neg.1 0 := neg_pos.mpr neg.2
          dsimp only [L, U]
          rw [div_le_div_iff₀ hnq0 hp0]
          linarith
        have hx0_exists : ∃ x0 : ℚ, (∀ pos : P, x0 ≤ U pos) ∧ (∀ neg : N, L neg ≤ x0) := by
          by_cases hP : (univ : Finset P).Nonempty
          · refine ⟨univ.inf' hP U, ?_, ?_⟩
            · intro pos; exact inf'_le U (mem_univ pos)
            · intro neg; exact le_inf' hP _ fun pos _ => hLU pos neg
          · rw [not_nonempty_iff_eq_empty] at hP
            by_cases hN : (univ : Finset N).Nonempty
            · refine ⟨univ.sup' hN L, ?_, ?_⟩
              · intro pos
                exfalso
                have : pos ∈ (∅ : Finset P) := hP ▸ mem_univ pos
                exact notMem_empty pos this
              · intro neg; exact le_sup' L (mem_univ neg)
            · rw [not_nonempty_iff_eq_empty] at hN
              refine ⟨0, ?_, ?_⟩
              · intro pos
                exfalso
                have : pos ∈ (∅ : Finset P) := hP ▸ mem_univ pos
                exact notMem_empty pos this
              · intro neg
                exfalso
                have : neg ∈ (∅ : Finset N) := hN ▸ mem_univ neg
                exact notMem_empty neg this
        obtain ⟨x0, hx0U, hx0L⟩ := hx0_exists
        refine ⟨Fin.cons x0 x', fun r => ?_⟩
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rcases lt_trichotomy (A r 0) 0 with hr_neg | hr_zero | hr_pos
        · have hle := hx0L ⟨r, hr_neg⟩
          dsimp only [L] at hle
          have hnq0 : 0 < -A r 0 := neg_pos.mpr hr_neg
          rw [div_le_iff₀ hnq0] at hle
          linarith
        · have hle := hx' (Sum.inl ⟨r, hr_zero⟩)
          dsimp only [A', b'] at hle
          rw [hr_zero, zero_mul, zero_add]
          exact hle
        · have hle := hx0U ⟨r, hr_pos⟩
          dsimp only [U] at hle
          rw [le_div_iff₀ hr_pos] at hle
          linarith
      · -- Case 2: Pull back the Farkas certificate `lam'` from `R'` to `R`
        right
        let lam (r : R) : ℚ :=
          (if h : A r 0 = 0 then lam' (Sum.inl ⟨r, h⟩) else 0) +
          (if h : 0 < A r 0 then ∑ neg : N, lam' (Sum.inr (⟨r, h⟩, neg)) * (-A neg.1 0) else 0) +
          (if h : A r 0 < 0 then ∑ pos : P, lam' (Sum.inr (pos, ⟨r, h⟩)) * A pos.1 0 else 0)
        have hpull (f : R → ℚ) :
            ∑ r : R, lam r * f r =
              ∑ r' : R', lam' r' *
                (match r' with
                 | Sum.inl z => f z.1
                 | Sum.inr (pos, neg) => (-A neg.1 0) * f pos.1 + A pos.1 0 * f neg.1) := by
          have h1 : ∑ r : R, (if h : A r 0 = 0 then lam' (Sum.inl ⟨r, h⟩) else 0) * f r =
              ∑ z : Z, lam' (Sum.inl z) * f z.1 := by
            have hrew : ∀ r : R, (if h : A r 0 = 0 then lam' (Sum.inl ⟨r, h⟩) else 0) * f r =
                if h : A r 0 = 0 then lam' (Sum.inl ⟨r, h⟩) * f r else 0 := by
              intro r; split_ifs <;> ring
            simp_rw [hrew]
            exact sum_dite_eq_sum_subtype (fun r => A r 0 = 0) (fun z => lam' (Sum.inl z) * f z.1)
          have h2 : ∑ r : R,
                (if h : 0 < A r 0 then ∑ neg : N, lam' (Sum.inr (⟨r, h⟩, neg)) * (-A neg.1 0) else 0) * f r =
              ∑ pos : P, ∑ neg : N, lam' (Sum.inr (pos, neg)) * ((-A neg.1 0) * f pos.1) := by
            have hrew : ∀ r : R,
                (if h : 0 < A r 0 then ∑ neg : N, lam' (Sum.inr (⟨r, h⟩, neg)) * (-A neg.1 0) else 0) * f r =
                if h : 0 < A r 0 then (∑ neg : N, lam' (Sum.inr (⟨r, h⟩, neg)) * (-A neg.1 0)) * f r else 0 := by
              intro r; split_ifs <;> ring
            simp_rw [hrew]
            rw [sum_dite_eq_sum_subtype (fun r => 0 < A r 0)
              (fun pos => (∑ neg : N, lam' (Sum.inr (pos, neg)) * (-A neg.1 0)) * f pos.1)]
            refine sum_congr rfl fun pos _ => ?_
            rw [sum_mul]
            exact sum_congr rfl fun neg _ => by ring
          have h3 : ∑ r : R,
                (if h : A r 0 < 0 then ∑ pos : P, lam' (Sum.inr (pos, ⟨r, h⟩)) * A pos.1 0 else 0) * f r =
              ∑ pos : P, ∑ neg : N, lam' (Sum.inr (pos, neg)) * (A pos.1 0 * f neg.1) := by
            have hrew : ∀ r : R,
                (if h : A r 0 < 0 then ∑ pos : P, lam' (Sum.inr (pos, ⟨r, h⟩)) * A pos.1 0 else 0) * f r =
                if h : A r 0 < 0 then (∑ pos : P, lam' (Sum.inr (pos, ⟨r, h⟩)) * A pos.1 0) * f r else 0 := by
              intro r; split_ifs <;> ring
            simp_rw [hrew]
            rw [sum_dite_eq_sum_subtype (fun r => A r 0 < 0)
              (fun neg => (∑ pos : P, lam' (Sum.inr (pos, neg)) * A pos.1 0) * f neg.1)]
            calc
              ∑ neg : N, (∑ pos : P, lam' (Sum.inr (pos, neg)) * A pos.1 0) * f neg.1
                  = ∑ neg : N, ∑ pos : P, lam' (Sum.inr (pos, neg)) * (A pos.1 0 * f neg.1) := by
                    refine sum_congr rfl fun neg _ => ?_
                    rw [sum_mul]
                    exact sum_congr rfl fun pos _ => by ring
              _ = ∑ pos : P, ∑ neg : N, lam' (Sum.inr (pos, neg)) * (A pos.1 0 * f neg.1) :=
                    sum_comm
          have hlhs : ∑ r : R, lam r * f r =
              (∑ r : R, (if h : A r 0 = 0 then lam' (Sum.inl ⟨r, h⟩) else 0) * f r) +
              (∑ r : R, (if h : 0 < A r 0 then ∑ neg : N, lam' (Sum.inr (⟨r, h⟩, neg)) * (-A neg.1 0) else 0) * f r) +
              (∑ r : R, (if h : A r 0 < 0 then ∑ pos : P, lam' (Sum.inr (pos, ⟨r, h⟩)) * A pos.1 0 else 0) * f r) := by
            dsimp only [lam]
            simp_rw [add_mul, sum_add_distrib]
          rw [hlhs, h1, h2, h3, Fintype.sum_sum_type, Fintype.sum_prod_type]
          rw [add_assoc]
          congr 1
          rw [← sum_add_distrib]
          refine sum_congr rfl fun pos _ => ?_
          rw [← sum_add_distrib]
          refine sum_congr rfl fun neg _ => ?_
          ring
        refine ⟨lam, ?_, ?_, ?_⟩
        · intro r
          dsimp only [lam]
          have t1 : 0 ≤ (if h : A r 0 = 0 then lam' (Sum.inl ⟨r, h⟩) else 0) := by
            split_ifs
            · exact hlam'_nn _
            · norm_num
          have t2 : 0 ≤ (if h : 0 < A r 0 then ∑ neg : N, lam' (Sum.inr (⟨r, h⟩, neg)) * (-A neg.1 0) else 0) := by
            split_ifs
            · exact sum_nonneg fun neg _ => mul_nonneg (hlam'_nn _) (neg_pos.mpr neg.2).le
            · norm_num
          have t3 : 0 ≤ (if h : A r 0 < 0 then ∑ pos : P, lam' (Sum.inr (pos, ⟨r, h⟩)) * A pos.1 0 else 0) := by
            split_ifs
            · exact sum_nonneg fun pos _ => mul_nonneg (hlam'_nn _) pos.2.le
            · norm_num
          linarith
        · intro k
          refine Fin.cases ?_ (fun k' => ?_) k
          · rw [hpull (fun r => A r 0)]
            refine sum_eq_zero fun r' _ => ?_
            rcases r' with z | ⟨pos, neg⟩
            · simp [z.2]
            · ring
          · rw [hpull (fun r => A r k'.succ)]
            have heq : ∑ r' : R', lam' r' *
                  (match r' with
                   | Sum.inl z => A z.1 k'.succ
                   | Sum.inr (pos, neg) => (-A neg.1 0) * A pos.1 k'.succ + A pos.1 0 * A neg.1 k'.succ) =
                ∑ r' : R', lam' r' * A' r' k' :=
              sum_congr rfl fun r' _ => by rcases r' with z | ⟨pos, neg⟩ <;> rfl
            rw [heq]; exact hlam'_col k'
        · rw [hpull b]
          have heq : ∑ r' : R', lam' r' *
                (match r' with
                 | Sum.inl z => b z.1
                 | Sum.inr (pos, neg) => (-A neg.1 0) * b pos.1 + A pos.1 0 * b neg.1) =
              ∑ r' : R', lam' r' * b' r' :=
            sum_congr rfl fun r' _ => by rcases r' with z | ⟨pos, neg⟩ <;> rfl
          rw [heq]; exact hlam'_neg

/-- **Integer contraction-certificate alternative for `{±1}` cut-sign matrices:**
For any `n ≥ 1` and finite family of cuts `S : Fin m → Finset (Fin n)`, either there exist
strictly positive weights `w : Fin n → ℝ` summing to `1` with `∑_{i ∈ S j} w i ≥ 1 / 2` for
every `j`, OR there exist nonnegative integers `c : Fin m → ℕ` whose combined signed cut
vector `e i = ∑ j, (c j : ℤ) * (if i ∈ S j then 1 else -1)` is everywhere `≤ 0` and strictly
negative at some coordinate `i0`. -/
theorem cut_matrix_alternative {n m : ℕ} (hn : 1 ≤ n) (S : Fin m → Finset (Fin n)) :
    (∃ w : Fin n → ℝ, (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
      ∀ j : Fin m, (1 / 2 : ℝ) ≤ ∑ i ∈ S j, w i) ∨
    (∃ c : Fin m → ℕ,
      (∀ i : Fin n, ∑ j : Fin m, (c j : ℤ) * (if i ∈ S j then (1 : ℤ) else -1) ≤ 0) ∧
      (∃ i0 : Fin n, ∑ j : Fin m, (c j : ℤ) * (if i0 ∈ S j then (1 : ℤ) else -1) < 0)) := by
  let V : Fin n → Fin m → ℚ := fun i j => if i ∈ S j then 1 else -1
  let A : Fin n ⊕ Fin m → Fin n → ℚ
    | Sum.inl i, k => if k = i then -1 else 0
    | Sum.inr j, k => -V k j
  let b : Fin n ⊕ Fin m → ℚ
    | Sum.inl _ => -1
    | Sum.inr _ => 0
  rcases farkas_rat n A b with ⟨x, hx⟩ | ⟨lam, hlam_nn, hlam_col, hlam_neg⟩
  · -- Rational solution `x ≥ 1` with `V^T x ≥ 0` -> normalize to positive real weights summing to 1!
    left
    have hx1 (i : Fin n) : (1 : ℚ) ≤ x i := by
      have h := hx (Sum.inl i)
      simp only [A, b, ite_mul, neg_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true] at h
      linarith
    have hx_pos (i : Fin n) : (0 : ℝ) < (x i : ℝ) := by
      have : (0 : ℚ) < x i := lt_of_lt_of_le (by norm_num) (hx1 i)
      exact_mod_cast this
    have hsum_pos : (0 : ℝ) < ∑ i : Fin n, (x i : ℝ) := by
      have i0 : Fin n := ⟨0, hn⟩
      exact Finset.sum_pos (fun i _ => hx_pos i) ⟨i0, mem_univ i0⟩
    let Sx : ℝ := ∑ i : Fin n, (x i : ℝ)
    refine ⟨fun i => (x i : ℝ) / Sx, ?_, ?_, ?_⟩
    · intro i; exact div_pos (hx_pos i) hsum_pos
    · rw [← sum_div, div_self hsum_pos.ne']
    · intro j
      have hj := hx (Sum.inr j)
      simp only [A, b, neg_mul, sum_neg_distrib, neg_nonpos] at hj
      have hjR : (0 : ℝ) ≤ ∑ i : Fin n, (V i j : ℝ) * (x i : ℝ) := by
        have hR : (0 : ℝ) ≤ ((∑ i : Fin n, V i j * x i : ℚ) : ℝ) := by exact_mod_cast hj
        have hcast : ((∑ i : Fin n, V i j * x i : ℚ) : ℝ) = ∑ i : Fin n, (V i j : ℝ) * (x i : ℝ) :=
          (map_sum (Rat.castHom ℝ) (fun i => V i j * x i) univ).trans
            (sum_congr rfl fun i _ => Rat.cast_mul (V i j) (x i))
        rwa [hcast] at hR
      have hsplit : ∑ i : Fin n, (V i j : ℝ) * (x i : ℝ) =
          (∑ i ∈ S j, (x i : ℝ)) - (∑ i ∈ (S j)ᶜ, (x i : ℝ)) := by
        rw [← sum_add_sum_compl (S j)]
        have h1 : ∑ i ∈ S j, (V i j : ℝ) * (x i : ℝ) = ∑ i ∈ S j, (x i : ℝ) :=
          sum_congr rfl fun i hi => by simp [V, hi]
        have h2 : ∑ i ∈ (S j)ᶜ, (V i j : ℝ) * (x i : ℝ) = -∑ i ∈ (S j)ᶜ, (x i : ℝ) := by
          rw [← sum_neg_distrib]
          exact sum_congr rfl fun i hi => by simp [V, mem_compl.mp hi]
        rw [h1, h2]; ring
      have htot : (∑ i ∈ S j, (x i : ℝ)) + (∑ i ∈ (S j)ᶜ, (x i : ℝ)) = Sx := by
        dsimp only [Sx]; exact sum_add_sum_compl (S j) _
      rw [← sum_div, le_div_iff₀ hsum_pos]
      linarith
  · -- Rational Farkas certificate -> clear denominators to nonnegative integer vector `c : Fin m → ℕ`!
    right
    let μ (i : Fin n) : ℚ := lam (Sum.inl i)
    let a (j : Fin m) : ℚ := lam (Sum.inr j)
    have hμ_nn (i : Fin n) : 0 ≤ μ i := hlam_nn (Sum.inl i)
    have ha_nn (j : Fin m) : 0 ≤ a j := hlam_nn (Sum.inr j)
    have hcol_eq (i : Fin n) : ∑ j : Fin m, a j * V i j = -μ i := by
      have h := hlam_col i
      rw [Fintype.sum_sum_type] at h
      have hleft : ∑ k : Fin n, lam (Sum.inl k) * A (Sum.inl k) i = -μ i := by
        simp only [A, μ, mul_ite, mul_neg, mul_one, mul_zero]
        rw [sum_ite_eq univ i (fun k => -lam (Sum.inl k))]
        simp
      have hright : ∑ j : Fin m, lam (Sum.inr j) * A (Sum.inr j) i = -∑ j : Fin m, a j * V i j := by
        simp only [A, a, mul_neg, sum_neg_distrib]
      linarith
    have hsum_neg : ∑ i : Fin n, ∑ j : Fin m, a j * V i j < 0 := by
      have h := hlam_neg
      rw [Fintype.sum_sum_type] at h
      have hleft : ∑ i : Fin n, lam (Sum.inl i) * b (Sum.inl i) = ∑ i : Fin n, (-μ i) :=
        sum_congr rfl fun i _ => by simp [b, μ]
      have hright : ∑ j : Fin m, lam (Sum.inr j) * b (Sum.inr j) = 0 :=
        sum_eq_zero fun j _ => by simp [b]
      simp_rw [hcol_eq]
      linarith
    let D : ℕ := ∏ j : Fin m, (a j).den
    have hD_pos : 0 < D := prod_pos fun j _ => (a j).pos
    let c (j : Fin m) : ℕ := (a j).num.toNat * (D / (a j).den)
    have hc_cast (j : Fin m) : ((c j : ℕ) : ℚ) = (D : ℚ) * a j := by
      have hdvd : (a j).den ∣ D := dvd_prod_of_mem (fun k => (a k).den) (mem_univ j)
      have hnum_nn : 0 ≤ (a j).num := Rat.num_nonneg.mpr (ha_nn j)
      have hD_eq : ((D / (a j).den : ℕ) : ℚ) * ((a j).den : ℚ) = (D : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hmul : a j * ((a j).den : ℚ) = ((a j).num : ℚ) := Rat.mul_den_eq_num (a j)
      have htoNat : (((a j).num.toNat : ℕ) : ℚ) = ((a j).num : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg hnum_nn
      dsimp only [c]
      push_cast
      rw [htoNat, ← hmul, ← hD_eq]
      ring
    have he_cast (i : Fin n) :
        ((∑ j : Fin m, (c j : ℤ) * (if i ∈ S j then (1 : ℤ) else -1) : ℤ) : ℚ) =
          (D : ℚ) * ∑ j : Fin m, a j * V i j := by
      push_cast
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      have hV : (if i ∈ S j then (1 : ℚ) else -1) = V i j := rfl
      rw [hV, hc_cast j]
      ring
    have he_le (i : Fin n) :
        ∑ j : Fin m, (c j : ℤ) * (if i ∈ S j then (1 : ℤ) else -1) ≤ 0 := by
      have hq : ((∑ j : Fin m, (c j : ℤ) * (if i ∈ S j then (1 : ℤ) else -1) : ℤ) : ℚ) ≤ 0 := by
        rw [he_cast i, hcol_eq i]
        exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg D) (neg_nonpos.mpr (hμ_nn i))
      exact_mod_cast hq
    have hex_neg : ∃ i0 : Fin n, ∑ j : Fin m, (c j : ℤ) * (if i0 ∈ S j then (1 : ℤ) else -1) < 0 := by
      by_contra! hall
      have hsum_nn : (0 : ℚ) ≤ ∑ i : Fin n, ((∑ j : Fin m, (c j : ℤ) * (if i ∈ S j then (1 : ℤ) else -1) : ℤ) : ℚ) := by
        refine sum_nonneg fun i _ => ?_
        exact_mod_cast hall i
      simp_rw [he_cast] at hsum_nn
      rw [← mul_sum] at hsum_nn
      have hD_posQ : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hD_pos
      have hneg : (D : ℚ) * ∑ i : Fin n, ∑ j : Fin m, a j * V i j < 0 :=
        mul_neg_of_pos_of_neg hD_posQ hsum_neg
      linarith
    exact ⟨c, he_le, hex_neg⟩

end AmbientCutClassification.Internal
