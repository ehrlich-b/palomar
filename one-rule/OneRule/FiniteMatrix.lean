/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under the Apache License, Version 2.0, as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import OneRule.Basic

/-!
# In finite dimension every twisted rule obeys the five laws

For matrices, a trace identity shows that `a ∘ b = b ∘ a` forces `a b = b a` for every twisted rule.
The five laws follow, and from dimension 2 up the twisted rules with `t ≠ 0` differ from the
textbook rule (`Twist.finite_laws`, `Twist.distinct`).
-/

@[expose] public section

universe u v w

noncomputable section
namespace Twist
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder
open Matrix
variable {n : ℕ} {a b : Mat n}

lemma trace_swap (t : ℝ) (hb : 0 ≤ b) :
    trace (b * act t b a) = trace (b * (b * a)) := by
  rw [act, ← mul_assoc, trace_mul_comm _ (star (power t b))]
  rw [← mul_assoc, ← (comm_star_power t hb (.refl b)).eq.symm]
  rw [mul_assoc b (star _), ← mul_assoc (star _), abs_power t hb]

/-- `tr(D⋆ D) = 2 tr(b (b ∘ a - a ∘ b))` with `D = b X - X b` and `X = a^(1/2 + i t)`. So if the
order of `a` and `b` doesn't matter, then `D = 0`, and `b` commutes with `X` and with `a = X X⋆`. -/
lemma trace_identity (t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let d := b * power t a - power t a * b
    trace (star d * d) = 2 * trace (b * (act t b a - act t a b)) := by
  let X := power t a
  have ex : X * star X = a := power_abs t ha
  have ey : star X * X = a := abs_power t ha
  have e₁ : trace (star X * b * (b * X)) = trace (b * (b * a)) := by
    rw [mul_assoc, trace_mul_comm (star X), mul_assoc, mul_assoc, ex]
  have e₂ : trace (star X * b * (X * b)) = trace (b * act t a b) := by
    rw [mul_assoc, trace_mul_comm (star X), mul_assoc, act]
  have e₃ : trace (b * star X * (b * X)) = trace (b * act t a b) := by
    rw [trace_mul_comm, mul_assoc, act]; simp only [X, mul_assoc]
  have e₄ : trace (b * star X * (X * b)) = trace (b * (b * a)) := by
    rw [← mul_assoc, mul_assoc b (star X), ey, trace_mul_comm _ b]
  change trace (star (b * X - X * b) * _) = _
  rw [star_sub, star_mul, star_mul, hb.isSelfAdjoint.star_eq, sub_mul, mul_sub, mul_sub,
    trace_sub, trace_sub, trace_sub, e₁, e₂, e₃, e₄, mul_sub, trace_sub, trace_swap t hb]
  ring

lemma finite_comm (t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : act t a b = act t b a) : Commute a b := by
  have e := trace_identity t ha hb
  rw [h, sub_self, mul_zero, trace_zero, mul_zero] at e
  have k : Commute b (power t a) :=
    sub_eq_zero.mp (trace_conjTranspose_mul_self_eq_zero_iff.mp e)
  have k' : Commute b (star (power t a)) := Commute.star_right (by
    rw [hb.isSelfAdjoint.star_eq]; exact k)
  simpa only [power_abs t ha] using (k.mul_right k').symm

lemma finite_iff (t : ℝ) (x y : Eff (Mat n)) :
    Compatible (twist t) x y ↔ Commute x.val y.val := by
  refine ⟨fun h => finite_comm t x.property.1 y.property.1 (congrArg Subtype.val h), fun h => ?_⟩
  exact Subtype.ext ((act_comm t x.property.1 h).trans
    (h.eq.trans (act_comm t y.property.1 h.symm).symm))

/-- Every twisted rule obeys the five laws on matrices. -/
theorem finite_laws (n : ℕ) (t : ℝ) : Laws (A := Mat n) (twist t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y z w h
    rw [sum_eq] at h ⊢
    change act t _ _ + act t _ _ = act t _ w.val
    rw [← h, act, act, act, mul_add, add_mul]
  · intro x
    apply Subtype.ext
    change act t 1 x.val = _
    rw [act_comm t zero_le_one (.one_left _), one_mul]
  · intro x y h
    have k := mixed_abs (a := x.val) t y.property.1
    have e := mul_star_self_eq_zero.mp (k.trans (congrArg Subtype.val h))
    apply Subtype.ext
    change act t y.val x.val = 0
    rw [← mixed_abs t x.property.1, ← mixed_star, e, star_zero, zero_mul]
  · intro x y h
    have k := (finite_iff t _ _).mp h
    refine ⟨(finite_iff t _ _).mpr ((Commute.one_right _).sub_right k), fun c => ?_⟩
    apply Subtype.ext
    change act t x.val (act t y.val c.val) = act t (act t x.val y.val) c.val
    rw [act_comm t x.property.1 k, act, act, act, power_mul t x.property.1 y.property.1 k,
      star_mul]
    simp only [mul_assoc]
  · intro z x y hx hy
    have k := (finite_iff t _ _).mp hx
    have l := (finite_iff t _ _).mp hy
    refine ⟨(finite_iff t _ _).mpr ?_, fun w hw => (finite_iff t _ _).mpr ?_⟩
    · exact (((comm_power t x.property.1 k.symm).symm).mul_right l).mul_right
        (comm_star_power t x.property.1 k.symm).symm
    · rw [← sum_eq.mp hw]; exact k.add_right l

def site (n : ℕ) : Mat n := diagonal (fun i => if i.val = 0 then (1 : ℂ) else 0)

lemma site_proj (n : ℕ) : IsStarProjection (site n) := by
  constructor
  · unfold IsIdempotentElem site
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    split <;> simp
  · apply IsSelfAdjoint.of_nonneg
    rw [nonneg_iff_posSemidef, site, posSemidef_diagonal_iff]
    intro i; split <;> simp

lemma site_block (n : ℕ) (s : ℝ) :
    block (site n) s = diagonal (fun i => if i.val = 0 then 1 else (s : ℂ)) := by
  apply Matrix.ext
  intro i j
  by_cases h : i = j
  · subst j
    by_cases k : i.val = 0 <;> simp [block, site, k, Complex.real_smul]
  · simp [block, site, diagonal_apply_ne _ h, Matrix.one_apply_ne h]

lemma second_proj (hn : 2 ≤ n) : IsStarProjection (second n) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  constructor
  · apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ ({i₀,i₁} : Finset (Fin n)))]
    · rw [Finset.sum_pair (show i₀ ≠ i₁ by simp [i₀, i₁])]
      by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2 <;>
        norm_num [second, i₀, i₁, hi, hj]
    · intro k _ hk
      have e : ¬ k.val < 2 := by
        simp [i₀, i₁, Fin.ext_iff] at hk
        omega
      simp [second, e]
  · apply Matrix.ext
    intro i j
    rw [Matrix.star_apply]
    simp [second, and_comm]

/-- From size 2 up the twisted rule with `t ≠ 0` differs from the textbook rule. -/
theorem distinct (n : ℕ) (hn : 2 ≤ n) (t : ℝ) (ht : t ≠ 0) :
    ∃ a b : Eff (Mat n), a.val = first t ∧ b.val = second n ∧ twist t a b ≠ textbook a b := by
  have hp := site_proj n
  have hs := second_proj hn
  have hq : q t ≤ 1 := by
    rw [← rsq]
    exact (mul_le_of_le_one_left (rpos t).le (rlt ht).le).trans (rlt ht).le
  let a : Eff (Mat n) := ⟨block (site n) (q t), block_pos hp (Real.exp_pos _).le, block_le hp hq⟩
  let b : Eff (Mat n) := ⟨second n, hs.nonneg, hs.le_one⟩
  refine ⟨a, b, site_block n _, rfl, fun e => ?_⟩
  have E : act t (block (site n) (q t)) (second n) = plain (block (site n) (q t)) (second n) :=
    congrArg (fun x : Eff (Mat n) => x.val) e
  have sq : CFC.sqrt (block (site n) (q t)) = block (site n) (r t) :=
    CFC.sqrt_unique (by rw [block_mul hp, rsq]) (block_pos hp (rpos t).le)
  have sa : IsSelfAdjoint (block (site n) (-r t)) := by
    simp [IsSelfAdjoint, block, star_smul, hp.isSelfAdjoint.star_eq]
  rw [act, block_power ht hp, sa.star_eq, plain, sq, site_block, site_block] at E
  have f := congrArg (fun M : Mat n => M ⟨0,by omega⟩ ⟨1,by omega⟩) E
  norm_num [mul_diagonal, diagonal_mul, second] at f
  have g := congrArg Complex.re f
  simp at g
  linarith [rpos t]

end Twist
end
