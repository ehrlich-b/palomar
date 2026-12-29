/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under the Apache License, Version 2.0, as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import OneRule.Split

/-!
# Every rule is a twisted rule

On a separable infinite-dimensional space a rule that obeys the laws is `Twist.twist t` for some
real `t` (`Twist.BH.phase`).
-/

@[expose] public section

universe u v w
noncomputable section
namespace Twist.BH
open NormedSpace ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {s : Eff (Op H) → Eff (Op H) → Eff (Op H)}
variable {x y u v p q : Op H}
set_option maxHeartbeats 800000
local instance ratPhase : NormedAlgebra ℚ (Op H) := .restrictScalars ℚ ℂ (Op H)

lemma twist_op_shape (t : ℝ) : Shape (A := Op H) (twist t) :=
  fun a => ⟨power t a.val,power_normal t _,power_abs t a.property.1,
    fun _ c => (comm_power t a.property.1 c.symm).symm,fun _ => rfl⟩

def AssocOn (s : Eff (Op H) → Eff (Op H) → Eff (Op H)) : Prop :=
  ∀ a b : Eff (Op H), Commute a.val b.val → ∀ c, s a (s b c) = s (s a b) c

lemma twist_assoc (t : ℝ) : AssocOn (H := H) (twist t) := by
  intro a b k c
  apply Subtype.ext
  change act t a.val (act t b.val c.val) = act t (act t a.val b.val) c.val
  rw [act_comm t a.property.1 k,act,act,act,power_mul t a.property.1 b.property.1 k,star_mul]
  simp only [mul_assoc]

lemma cut_eq (hs : Shape s) (u : AssocOn s) {a b : Eff (Op H)} (hp : IsStarProjection p)
    (ca : Commute p a.val) (cb : Commute p b.val) (e : p*a.val = p*b.val)
    (c : Eff (Op H)) : p*(s a c).val*p = p*(s b c).val*p := by
  let d := proj hp
  have k : s d a = s d b := Subtype.ext ((hs.comm_compat (a := d) (b := a) ca).trans
    (e.trans (hs.comm_compat (a := d) (b := b) cb).symm))
  have f := u d a ca c
  rw [k,← u d b cb] at f
  exact (hs.compress (p := d) hp _).symm.trans ((congrArg Subtype.val f).trans
    (hs.compress (p := d) hp _))

lemma sh_le (hs : Shape s) (a b : Eff (Op H)) : (s a b).val ≤ a.val := by
  obtain ⟨w,_,k,_,d⟩ := hs a
  rw [d,← k]
  exact (star_right_conjugate_le_conjugate b.property.2 w).trans_eq (by rw [mul_one])

/-- Two rules of the shape in `Shape.lean` that agree for every invertible first effect agree
everywhere. -/
lemma extend_rows {g : Eff (Op H) → Eff (Op H) → Eff (Op H)}
    (hs : Shape s) (u : AssocOn s) (hg : Shape g) (v : AssocOn g)
    (all : ∀ a, IsStrictlyPositive a.val → ∀ b, s a b = g a b) : s = g := by
  funext a c
  apply Subtype.ext
  by_contra ne
  let D := ‖(s a c).val - (g a c).val‖
  have hd : 0 < D := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  let z := min 1 (D/8)
  have hz : 0 < z := lt_min zero_lt_one (by positivity)
  have hz' : z ≤ 1 := min_le_left _ _
  let r := z^2
  have hr : 0 < r := sq_pos_of_pos hz
  have hr' : r ≤ 1 := by
    unfold r
    rw [sq]; exact (mul_le_of_le_one_right hz.le hz').trans hz'
  obtain ⟨p,hp,k,lo,hi⟩ := cut a r
  have m := k _ (.refl _)
  have l := part_le hp a.property.2 m
  let b : Eff (Op H) := ⟨a.val*p+(1-p),add_nonneg (m.mul_nonneg a.property.1 hp.nonneg)
    hp.one_sub.nonneg,(add_le_add_left l _).trans_eq (add_sub_cancel _ _)⟩
  have hb : IsStrictlyPositive b.val := by
    apply (IsStrictlyPositive.smul hr (isStrictlyPositive_one (A := Op H))).of_le
    have d := smul_le_smul_of_nonneg_right hr' hp.one_sub.nonneg
    rw [one_smul] at d
    exact (show r • (1 : Op H) = r • p + r • (1-p) by module).trans_le (add_le_add lo d)
  have pb : Commute p b.val := (m.symm.mul_right (.refl _)).add_right
    ((Commute.one_right _).sub_right (.refl _))
  have e : p*a.val = p*b.val := by
    change p*a.val = p*(a.val*p+(1-p))
    rw [mul_add,← mul_assoc,← m.eq,mul_assoc,hp.isIdempotentElem.eq,hp.mul_one_sub_self,add_zero]
  have w := cut_eq hs u hp m.symm pb e c
  rw [all b hb,← cut_eq hg v hp m.symm pb e c] at w
  have j := small_corner hr hp m (s a c).property.1 (s a c).property.2 (sh_le hs a c) hi
  have i := small_corner hr hp m (g a c).property.1 (g a c).property.2 (sh_le hg a c) hi
  rw [w] at j
  have t : D ≤ 2 * Real.sqrt r + 2 * Real.sqrt r :=
    (norm_sub_le_norm_sub_add_norm_sub _ (p*(g a c).val*p) _).trans (add_le_add j
      (by rw [norm_sub_rev];exact i))
  rw [show Real.sqrt r = z from Real.sqrt_sq hz.le] at t
  have a' : z ≤ D/8 := min_le_right _ _
  linarith

lemma root_phase (x : Op H) (t : ℝ) : rootExp x * E t x = exp (z t • x) := by
  rw [rootExp,E,← exp_add_of_commute (((Commute.refl x).smul_left _).smul_right _),
    ← Complex.coe_smul,← add_smul,z,one_div,Complex.ofReal_inv,Complex.ofReal_ofNat]

variable [Nontrivial H] [Fact (¬ FiniteDimensional ℂ H)] [TopologicalSpace.SeparableSpace H]

lemma global_rep (h : Rule s) (b : Blocks H) {t : ℝ} (dt : ∀ a, h.psi a = cis t a)
    (hx : IsSelfAdjoint x) : Rep s x (E t x) := by
  obtain ⟨y,z,hy,hz,c,rfl,⟨i,hi,e⟩,⟨j,hj,f⟩⟩ := split_infinite b hx
  rw [Eadd _ c,← fourier b h dt hy hi e,← fourier b h dt hz hj f]
  exact h.prod hy (h.rep hy) (h.rep hz) c

lemma twist_of_time (h : Rule s) (b : Blocks H) {t : ℝ} (dt : ∀ a, h.psi a = cis t a) :
    s = twist t := by
  apply extend_rows h.sh (fun _ _ e => h.assoc e) (twist_op_shape t) (twist_assoc t)
  intro a ha c
  let x := CFC.log a.val
  have hx : IsSelfAdjoint x := IsSelfAdjoint.log
  have g : exp x = a.val := CFC.exp_log _ ha
  apply Subtype.ext
  change _ = power t a.val * c.val * star (power t a.val)
  rw [h.eval (global_rep h b dt hx) (a := a) zero_lt_one (by rw [one_smul,g]),
    one_smul,root_phase,← power_exp t hx,g]

omit [Nontrivial H] in
lemma nontriv_inf (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fact (¬ FiniteDimensional ℂ H)] : Nontrivial H := by
  cases subsingleton_or_nontrivial H with
  | inl => exact False.elim ((Fact.out : ¬ FiniteDimensional ℂ H) (by infer_instance))
  | inr k => exact k

omit [Nontrivial H] in
/-- On a separable infinite-dimensional space every rule that obeys the five laws is a twisted rule.
-/
theorem phase : Laws s → Shape s → ∃ t : ℝ, s = twist t := by
  intro hs sh
  have := nontriv_inf H
  let h : Rule s := ⟨hs,sh⟩
  obtain ⟨b⟩ := blocks H
  obtain ⟨t,k⟩ := rotation b h
  exact ⟨t,twist_of_time h b k⟩
end Twist.BH
