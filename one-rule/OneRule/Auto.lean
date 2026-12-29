/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under the Apache License, Version 2.0, as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
public import OneRule.Commuting

/-!
# Invertible effects: the row is a sandwich

For an invertible effect `a`, the map `b ↦ a^(-1/2) · (a ∘ b) · a^(-1/2)` preserves the order both
ways, so it is conjugation by a unitary that commutes with everything `a` commutes with
(`Twist.BH.Three.auto`).
-/

@[expose] public section

universe u v w
noncomputable section
namespace Twist.BH
open CFC CStarConverse ComplexStarModule
open scoped InnerProductSpace
open ContinuousLinearMap InnerProductSpace
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {seq : Eff A → Eff A → Eff A}

/-- An order isomorphism fixing the identity. -/
structure OrderIsoData (J : A →L[ℂ] A) : Prop where
  unit : J 1 = 1
  onto : Function.Surjective J
  positive : ∀ x, 0 ≤ J x ↔ 0 ≤ x

lemma star_pos_map (F : A →L[ℂ] A) (h : ∀ {x}, 0 ≤ x → 0 ≤ F x) (x : A) :
    F (star x) = star (F x) := by
  obtain ⟨y, hy, _, ey⟩ := CStarAlgebra.exists_sum_four_nonneg x
  conv_lhs => rw [ey]
  conv_rhs => rw [ey]
  simp only [star_sum, star_smul, map_sum, map_smul,
    (hy _).isSelfAdjoint.star_eq, (h (hy _)).isSelfAdjoint.star_eq]

namespace OrderIsoData
variable {J : A →L[ℂ] A} (h : OrderIsoData J)
include h

omit [StarOrderedRing A] in
lemma pos {x : A} (hx : 0 ≤ x) : 0 ≤ J x := (h.positive x).mpr hx

lemma le {x y : A} : J x ≤ J y ↔ x ≤ y := by
  rw [← sub_nonneg, ← map_sub, h.positive, sub_nonneg]

lemma inj : Function.Injective J := fun _ _ e =>
  le_antisymm (h.le.mp e.le) (h.le.mp e.ge)

lemma mapStar (x : A) : J (star x) = star (J x) := star_pos_map J h.pos x

/-- Pull the defect y-y² below both p and its complement. -/
lemma proj_map {p : A} (hp : IsStarProjection p) : IsStarProjection (J p) := by
  have u := h.pos hp.nonneg
  have v : 0 ≤ 1 - J p := by rw [← h.unit, ← map_sub]; exact h.pos hp.one_sub.nonneg
  let y := J p
  obtain ⟨x,e⟩ := h.onto (y-y*y)
  have h0 : 0 ≤ x := by
    rw [← h.positive, e, show y-y*y = y*(1-y) by noncomm_ring]
    exact ((Commute.one_right y).sub_right (.refl _)).mul_nonneg u v
  have a : x ≤ p := by
    rw [← h.le, e]
    exact sub_le_self _ ((Commute.refl _).mul_nonneg u u)
  have b : x ≤ 1-p := by
    rw [← h.le, map_sub, h.unit, e]
    have k := (Commute.refl _).mul_nonneg v v
    exact (show y-y*y = 1-J p - (1-J p)*(1-J p) by unfold y; noncomm_ring).trans_le (sub_le_self _ k)
  have f := support_mul hp h0 (r := 1) (by rwa [one_smul])
  have g := support_mul hp.one_sub h0 (r := 1) (by rwa [one_smul])
  rw [mul_sub, mul_one, f, sub_self] at g
  rw [← g, map_zero] at e
  exact ⟨(sub_eq_zero.mp e.symm).symm, u.isSelfAdjoint⟩

lemma proj_sandwich {p : A} (hp : IsStarProjection p) (x : A) :
    J (p*x*p) = J p * J x * J p := by
  have hj := h.proj_map hp
  let F := (mulLeftRight ℂ A (J p) (J p)).comp J
  have u {y} (hy : 0 ≤ y) : 0 ≤ F y := IsSelfAdjoint.conjugate_nonneg (h.pos hy) hj.isSelfAdjoint
  have v : F (1-p) = 0 := by
    simp only [F, comp_apply, mulLeftRight_apply, map_sub, h.unit,
      mul_one, hj.isIdempotentElem.eq, sub_self]
  refine Three.extE (F := J.comp (mulLeftRight ℂ A p p)) (G := F) ?_ x
  intro b
  have e := discard u hp v b
  have m := IsSelfAdjoint.conjugate_le_conjugate b.property.2 hp.isSelfAdjoint
  rw [mul_one, hp.isIdempotentElem.eq] at m
  have n := h.pos (IsSelfAdjoint.conjugate_nonneg b.property.1 hp.isSelfAdjoint)
  have r := support_mul hj n (r := 1) (by rw [one_smul]; exact h.le.mpr m)
  have l := congrArg star r
  rw [star_mul, hj.isSelfAdjoint.star_eq, n.isSelfAdjoint.star_eq] at l
  rw [e]
  simp only [F, comp_apply, mulLeftRight_apply, l, r]

end OrderIsoData

def jordan (y : A) := mulLeftRight ℂ A y 1 + mulLeftRight ℂ A 1 y

omit [PartialOrder A] [StarOrderedRing A] in
lemma jordan_apply (x y : A) : jordan y x = y*x+x*y := by
  simp [jordan]

namespace OrderIsoData
variable {J : Op H →L[ℂ] Op H} (h : OrderIsoData J)
include h

lemma jordan_map (x y : Op H) : J (y*x+x*y) = J y * J x + J x * J y := by
  have k := by_projs (IsSelfAdjoint.one (Op H)) (Commute.one_left x)
    (J.comp (jordan y)) ((jordan (J y)).comp J) (by
      intro p hp _
      rw [comp_apply, comp_apply, jordan_apply, jordan_apply,
        show y*p+p*y = p*y*p + y - (1-p)*y*(1-p) by noncomm_ring,
        map_sub, map_add, h.proj_sandwich hp, h.proj_sandwich hp.one_sub, map_sub, h.unit]
      noncomm_ring)
  simpa only [comp_apply, jordan_apply] using k

end OrderIsoData

lemma double_inj {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a b : E} (e : a+a = b+b) : a = b :=
  smul_right_injective E (show (2 : ℂ) ≠ 0 by norm_num)
    (by simpa only [two_smul] using e)

omit [CompleteSpace H] in
lemma prime_op {a b : Op H} (e : ∀ r, a*r*b = 0) (ha : a ≠ 0) : b = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  by_contra h
  have hx : ⟪b x,b x⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr h
  apply ha
  apply ContinuousLinearMap.ext
  intro y
  have u := DFunLike.congr_fun (e (rankOne ℂ y (b x))) x
  simpa only [mul_apply_eq_comp, rankOne_apply, map_smul, zero_apply, smul_eq_zero, hx,
    false_or] using u

omit [CompleteSpace H] in
lemma skew_prime {a b : Op H} (e : ∀ r, a*r*b + b*r*a = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  right
  by_contra hb
  apply ha
  apply prime_op _ hb
  intro v
  apply prime_op _ ha
  intro u
  have m : a*u*b*v*a = -(b*u*a*v*a) := by
    rw [eq_neg_of_add_eq_zero_left (e u), neg_mul, neg_mul]
  have n : a*u*b*v*a = b*u*a*v*a := by
    calc
      _ = a*u*(b*v*a) := by simp [mul_assoc]
      _ = -(a*(u*a*v)*b) := by rw [eq_neg_of_add_eq_zero_right (e v), mul_neg]; simp [mul_assoc]
      _ = b*u*a*v*a := by rw [neg_eq_of_add_eq_zero_right (e (u*a*v))]; simp [mul_assoc]
  rw [← n] at m
  rw [← mul_assoc, ← mul_assoc]
  apply double_inj
  rw [add_zero]
  exact eq_neg_iff_add_eq_zero.mp m

/-- Two additive subgroups cannot cover a group unless one is the whole group. -/
lemma either_all {E : Type u} [AddCommGroup E] (f g : E → Prop)
    (hf : ∀ x y, f (x+y) → f y → f x) (hg : ∀ x y, g (x+y) → g x → g y)
    (h : ∀ x, f x ∨ g x) : (∀ x, f x) ∨ ∀ x, g x := by
  by_cases a : ∀ x, f x
  · exact Or.inl a
  obtain ⟨x,hx⟩ := not_forall.mp a
  refine Or.inr fun y => ?_
  rcases h y with k|k
  · exact hg x y ((h (x+y)).resolve_left fun h' => hx (hf x y h' k)) ((h x).resolve_left hx)
  · exact k

namespace OrderIsoData
variable {J : Op H →L[ℂ] Op H} (h : OrderIsoData J)
include h

lemma sq (x : Op H) : J (x*x) = J x * J x :=
  double_inj ((map_add J _ _).symm.trans (h.jordan_map x x))

lemma sandwich (x y : Op H) : J (x*y*x) = J x*J y*J x := by
  apply double_inj
  rw [← map_add, show x*y*x + x*y*x =
      x*(x*y+y*x)+(x*y+y*x)*x - (x*x*y+y*(x*x)) by noncomm_ring,
    map_sub, h.jordan_map, h.jordan_map, h.jordan_map, h.sq]
  noncomm_ring

lemma polarized (x y z : Op H) :
    J (x*z*y + y*z*x) = J x*J z*J y + J y*J z*J x := by
  rw [show x*z*y + y*z*x = (x+y)*z*(x+y) - x*z*x - y*z*y by noncomm_ring,
    map_sub, map_sub, h.sandwich, h.sandwich, h.sandwich, map_add]
  noncomm_ring

set_option maxHeartbeats 800000 in
lemma alternative (x y : Op H) : J (x*y) = J x * J y ∨ J (x*y) = J y * J x := by
  refine Or.imp sub_eq_zero.mp sub_eq_zero.mp ?_
  apply skew_prime
  intro r
  obtain ⟨z, rfl⟩ := h.onto r
  have t := h.polarized (x*y) (y*x) z
  rw [show x*y*z*(y*x) = x*(y*z*y)*x by simp [mul_assoc],
    show y*x*z*(x*y) = y*(x*z*x)*y by simp [mul_assoc],
    map_add, h.sandwich, h.sandwich, h.sandwich, h.sandwich] at t
  have u : J (y*x) = J x*J y + J y*J x - J (x*y) := by
    rw [← h.jordan_map, map_add, add_sub_cancel_left]
  rw [u] at t
  exact (show _ = _ - _ by
    show _ = (J x*(J y*J z*J y)*J x + J y*(J x*J z*J x)*J y) -
      (J (x*y)*J z*(J x*J y + J y*J x - J (x*y)) +
        (J x*J y + J y*J x - J (x*y))*J z*J (x*y))
    noncomm_ring).trans (sub_eq_zero.mpr t)

/-- A map that preserves the order both ways and fixes 1 either preserves all products or reverses
them all. -/
lemma orientation : (∀ x y, J (x*y) = J x * J y) ∨ (∀ x y, J (x*y) = J y * J x) := by
  apply either_all
  · intro x y e f t
    specialize e t
    rwa [add_mul, map_add, map_add, add_mul, f, add_left_inj] at e
  · intro x y e f t
    specialize e t
    rwa [add_mul, map_add, map_add, mul_add, f, add_right_inj] at e
  intro x
  apply either_all _ _ _ _ (h.alternative x)
  · intro y z e f
    rwa [mul_add, map_add, map_add, mul_add, f, add_left_inj] at e
  · intro y z e f
    rwa [mul_add, map_add, map_add, add_mul, f, add_right_inj] at e

lemma square_mul (x y : Op H) : J (J (x*y)) = J (J x) * J (J y) := by
  rcases h.orientation with t|t <;> rw [t,t]
end OrderIsoData

/-- Evaluate a map on rank-one operators with the second vector fixed. -/
def column (J : Op H →L[ℂ] Op H) (e f : H) : Op H :=
  (ContinuousLinearMap.apply ℂ H f).comp
    (J.comp ((rankOne ℂ : H →L[ℂ] H →L⋆[ℂ] Op H).flip e))

omit [CompleteSpace H] in
lemma column_apply (J : Op H →L[ℂ] Op H) (e f x : H) :
    column J e f x = J (rankOne ℂ x e) f := rfl

omit [CompleteSpace H] in
lemma unit_range {p : Op H} (e : p*p = p) (ne : p ≠ 0) :
    ∃ v : H, ‖v‖ = 1 ∧ p v = v := by
  obtain ⟨x,hx⟩ : ∃ x, p x ≠ 0 := by
    by_contra! k
    exact ne (ContinuousLinearMap.ext k)
  refine ⟨(‖p x‖ : ℂ)⁻¹ • p x, norm_smul_inv_norm hx, ?_⟩
  rw [map_smul, ← mul_apply_eq_comp, e]

lemma spatial (J : Op H →L[ℂ] Op H) (inj : Function.Injective J)
    (onto : Function.Surjective J) (mul : ∀ x y, J (x*y) = J x * J y)
    (adj : ∀ x, J (star x) = star (J x)) :
    ∃ U : Op H, U ∈ unitary (Op H) ∧ ∀ x, J x = U*x*star U := by
  cases subsingleton_or_nontrivial (Op H) with
  | inl => exact ⟨1, (unitary _).one_mem, fun _ => Subsingleton.elim _ _⟩
  | inr =>
    obtain ⟨e,he,_⟩ := unit_range (one_mul (1 : Op H)) one_ne_zero
    have he0 : e ≠ 0 := norm_ne_zero_iff.mp (he ▸ one_ne_zero)
    let P := rankOne ℂ e e
    have np : J P ≠ 0 := fun h => rankOne_ne_zero (𝕜 := ℂ) he0 he0 (inj (h.trans (map_zero J).symm))
    have ep : J P * J P = J P := by
      rw [← mul, (show P * P = P from (isIdempotentElem_rankOne_self (𝕜 := ℂ) he).eq)]
    obtain ⟨f,hf,k⟩ := unit_range ep np
    let U := column J e f
    have m (a : Op H) (x : H) : U (a x) = J a (U x) := by
      change J (rankOne ℂ (a x) e) f = (J a * J (rankOne ℂ x e)) f
      rw [← mul, show a * rankOne ℂ x e = _ from comp_rankOne x e a]
    have surj : Function.Surjective U := by
      intro y
      obtain ⟨a,ha⟩ := onto (rankOne ℂ y f)
      exact ⟨a e, by rw [m, ha, show U e = f from k, rankOne_apply,
        inner_self_eq_one_of_norm_eq_one hf, one_smul]⟩
    have iso : star U * U = 1 := by
      apply ContinuousLinearMap.ext
      intro y
      apply ext_inner_left ℂ
      intro x
      rw [mul_apply_eq_comp, star_eq_adjoint, adjoint_inner_right]
      have w : star (rankOne ℂ x e) * rankOne ℂ y e = ⟪x,y⟫_ℂ • P := by
        rw [star_eq_adjoint, adjoint_rankOne]
        exact rankOne_comp_rankOne _ _ _ _
      have g := congrArg J w
      rw [mul, adj, map_smul] at g
      change ⟪J (rankOne ℂ x e) f, J (rankOne ℂ y e) f⟫_ℂ = _
      rw [← adjoint_inner_right, ← star_eq_adjoint, ← mul_apply_eq_comp, g,
        smul_apply, k, inner_smul_right, inner_self_eq_one_of_norm_eq_one hf, mul_one]
      rfl
    have co : U * star U = 1 := by
      apply ContinuousLinearMap.ext
      intro y
      obtain ⟨x,rfl⟩ := surj y
      rw [← mul_apply_eq_comp, mul_assoc, iso, mul_one]
      rfl
    refine ⟨U, ⟨iso, co⟩, fun x => ?_⟩
    have q : U*x = J x*U := ContinuousLinearMap.ext (m x)
    rw [q, mul_assoc, co, mul_one]

lemma shrink {x : A} (hx : 0 ≤ x) : ∃ r : ℝ, 0 < r ∧ r • x ≤ 1 := by
  obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
  have hp := (norm_nonneg _).trans_lt hn
  refine ⟨(n : ℝ)⁻¹, inv_pos.mpr hp, ?_⟩
  rw [← CStarAlgebra.norm_le_one_iff_of_nonneg _ (smul_nonneg (inv_nonneg.mpr hp.le) hx),
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
  exact (inv_mul_le_iff₀ hp).mpr (by simpa using hn.le)

/-- The square root of an effect, as an effect. -/
def root (a : Eff A) : Eff A :=
  ⟨sqrt a.val, sqrt_nonneg _, by simpa using sqrt_le_sqrt _ _ a.property.2⟩

lemma root_sq (a : Eff A) : (root a).val * (root a).val = a.val :=
  sqrt_mul_sqrt_self _ a.property.1

lemma root_comm {a : Eff A} {x : A} (c : Commute a.val x) : Commute (root a).val x :=
  sqrtComm c

namespace Three
variable {s : Eff (Op H) → Eff (Op H) → Eff (Op H)} (h : Three s)
include h

lemma inverse_rule {a : Eff (Op H)} (ha : IsStrictlyPositive a.val) :
    ∃ b : Eff (Op H), ∃ r : ℝ, 0 < r ∧
      (∀ x, h.L b (h.L a x) = r • x) ∧ (∀ x, h.L a (h.L b x) = r • x) := by
  obtain ⟨r,hr,le⟩ := shrink ha.ringInverse.nonneg
  let b : Eff (Op H) := ⟨_, smul_nonneg hr.le ha.ringInverse.nonneg, le⟩
  have e : a.val * b.val = r • (1 : Op H) := by
    unfold b
    simp only [mul_smul_comm, Ring.mul_inverse_cancel _ ha.isUnit]
  have d : b.val * a.val = r • (1 : Op H) := by
    unfold b
    simp only [smul_mul_assoc, Ring.inverse_mul_cancel _ ha.isUnit]
  have c : Commute a.val b.val := e.trans d.symm
  have f : (s a b).val = r • (1 : Op H) := (h.multiply c).trans e
  have k (x : Op H) : h.L a (h.L b x) = r • x := by
    have m : Commute (s a b).val x := f.symm ▸ (Commute.one_left x).smul_left r
    rw [h.compose c, h.left_mul m, f, smul_mul_assoc, one_mul]
  exact ⟨b,r,hr,fun x => (h.swap (Eq.symm (h.compat c)) x).trans (k x),k⟩

/-- The map `x ↦ a^(-1/2) · (a ∘ x) · a^(-1/2)`. -/
def piMap (a : Eff (Op H)) : Op H →L[ℂ] Op H :=
  let d := Ring.inverse (root a).val
  (mulLeftRight ℂ (Op H) d d).comp (h.L a)

lemma pi_eval (a : Eff (Op H)) (x : Op H) :
    h.piMap a x = Ring.inverse (root a).val * h.L a x * Ring.inverse (root a).val := rfl

lemma unscale {a : Eff (Op H)} (ha : IsStrictlyPositive a.val) (x : Op H) :
    (root a).val * h.piMap a x * (root a).val = h.L a x := by
  have z : IsUnit (root a).val := (IsStrictlyPositive.sqrt _ ha).isUnit
  rw [h.pi_eval, ← mul_assoc, ← mul_assoc, Ring.mul_inverse_cancel _ z, one_mul,
    mul_assoc, Ring.inverse_mul_cancel _ z, mul_one]

lemma pi_fix {a : Eff (Op H)} (ha : IsStrictlyPositive a.val)
    {x : Op H} (c : Commute a.val x) : h.piMap a x = x := by
  have z : IsUnit (root a).val := (IsStrictlyPositive.sqrt _ ha).isUnit
  have e : h.L a x = (root a).val * x * (root a).val := by
    rw [h.left_mul c, mul_assoc, ← (root_comm c).eq, ← mul_assoc, root_sq]
  rw [h.pi_eval, e, ← mul_assoc, ← mul_assoc, Ring.inverse_mul_cancel _ z, one_mul,
    mul_assoc, Ring.mul_inverse_cancel _ z, mul_one]

/-- For an invertible `a` this map preserves the order both ways and fixes 1. -/
lemma pi_iso {a : Eff (Op H)} (ha : IsStrictlyPositive a.val) :
    OrderIsoData (h.piMap a) := by
  obtain ⟨b,r,hr,k,l⟩ := h.inverse_rule ha
  have z : IsStrictlyPositive (root a).val := IsStrictlyPositive.sqrt _ ha
  refine ⟨h.pi_fix ha (.one_right _), ?_, fun x => ⟨?_, ?_⟩⟩
  · intro y
    refine ⟨h.L b (r⁻¹ • ((root a).val*y*(root a).val)), ?_⟩
    rw [h.pi_eval, l, smul_inv_smul₀ hr.ne', ← mul_assoc, ← mul_assoc,
      Ring.inverse_mul_cancel _ z.isUnit, one_mul, mul_assoc, Ring.mul_inverse_cancel _ z.isUnit,
      mul_one]
  · intro u
    have v := IsSelfAdjoint.conjugate_nonneg u z.nonneg.isSelfAdjoint
    rw [h.unscale ha] at v
    have w := h.pos b v
    rw [k] at w
    simpa only [inv_smul_smul₀ hr.ne'] using smul_nonneg (inv_nonneg.mpr hr.le) w
  · intro u
    exact IsSelfAdjoint.conjugate_nonneg (h.pos a u) z.ringInverse.nonneg.isSelfAdjoint

theorem pi_mul {a b : Eff (Op H)} (ha : IsStrictlyPositive a.val) (hb : IsStrictlyPositive b.val)
    (c : Commute a.val b.val) (x : Op H) :
    h.piMap (s a b) x = h.piMap a (h.piMap b x) := by
  have hp : IsStrictlyPositive (s a b).val := by
    rw [h.multiply c]
    exact ⟨c.mul_nonneg ha.nonneg hb.nonneg, ha.isUnit.mul hb.isUnit⟩
  have t := (root_comm (root_comm c).symm).symm
  have r : (root (s a b)).val = (root a).val*(root b).val := by
    apply sqrt_unique _ (t.mul_nonneg (root a).property.1 (root b).property.1)
    rw [h.multiply c, mul_assoc, ← mul_assoc (root b).val, ← t.eq, mul_assoc, root_sq,
      ← mul_assoc, root_sq]
  have f := h.pi_fix ha (root_comm (a := b) c.symm).symm
  have d : h.L (s a b) x = (root (s a b)).val * h.piMap a (h.piMap b x) * (root (s a b)).val := by
    rw [← h.compose c, ← h.unscale ha, ← h.unscale hb, (h.pi_iso ha).sandwich, f, r]
    calc
      _ = (root a).val * (root b).val * h.piMap a (h.piMap b x) *
          ((root b).val * (root a).val) := by simp only [mul_assoc]
      _ = _ := by rw [← t.eq]
  have z : IsUnit (root (s a b)).val := (IsStrictlyPositive.sqrt _ hp).isUnit
  rw [h.pi_eval,d,← mul_assoc, ← mul_assoc, Ring.inverse_mul_cancel _ z, one_mul,
    mul_assoc, Ring.mul_inverse_cancel _ z, mul_one]

lemma square_pi {a : Eff (Op H)} (ha : IsStrictlyPositive a.val) (x : Op H) :
    h.piMap a x = h.piMap (root a) (h.piMap (root a) x) := by
  have hb : IsStrictlyPositive (root a).val := IsStrictlyPositive.sqrt _ ha
  have e : s (root a) (root a) = a := Subtype.ext ((h.multiply (.refl _)).trans (root_sq a))
  have k := h.pi_mul hb hb (.refl _) x
  rwa [e] at k

/-- For an invertible `a` this map is conjugation by a unitary that commutes with everything `a`
commutes with. It can't reverse products, because it is the square of the same map for `√a`. -/
theorem auto {a : Eff (Op H)} (ha : IsStrictlyPositive a.val) :
    ∃ U : Op H, U ∈ unitary (Op H) ∧ (∀ x, Commute x a.val → Commute x U) ∧
      ∀ x, h.piMap a x = U*x*star U := by
  have k := h.pi_iso ha
  have m := h.pi_iso (a := root a) (IsStrictlyPositive.sqrt _ ha)
  have g (x y : Op H) : h.piMap a (x*y) = h.piMap a x * h.piMap a y := by
    rw [h.square_pi ha, h.square_pi ha x, h.square_pi ha y, m.square_mul]
  obtain ⟨U,hu,e⟩ := spatial _ k.inj k.onto g k.mapStar
  refine ⟨U, hu, fun x c => ?_, e⟩
  have v := (h.pi_fix ha c.symm).symm.trans (e x)
  exact (congrArg (· * U) v).trans (by rw [mul_assoc, hu.1, mul_one])

/-- For an invertible `a` there is a normal `X` with `X X⋆ = a` and `a ∘ b = X b X⋆`. -/
theorem invertible {a : Eff (Op H)} (ha : IsStrictlyPositive a.val) :
    ∃ X : Op H, IsStarNormal X ∧ X * star X = a.val ∧
    (∀ c : Op H, Commute c a.val → Commute c X) ∧
    ∀ b, h.L a b = X*b*star X := by
  obtain ⟨U,hu,k,e⟩ := h.auto ha
  let X := (root a).val * U
  have r : X * star X = a.val := by
    unfold X
    rw [star_mul, (root a).property.1.isSelfAdjoint.star_eq, ← mul_assoc,
      mul_assoc _ U, hu.2, mul_one, root_sq]
  have l : star X * X = a.val := by
    unfold X
    rw [star_mul, (root a).property.1.isSelfAdjoint.star_eq, ← mul_assoc, mul_assoc (star U),
      root_sq, mul_assoc, (k a.val (.refl _)).eq, ← mul_assoc, hu.1, one_mul]
  refine ⟨X, ⟨l.trans r.symm⟩, r, fun c hc =>
    (root_comm hc.symm).symm.mul_right (k c hc), fun b => ?_⟩
  rw [← h.unscale ha, e]
  simp only [X, star_mul, (root a).property.1.isSelfAdjoint.star_eq, mul_assoc]

end Three

/-- The zero product is included, so no cancellation at a singular effect. -/
lemma ratio {L R : Op H} (h : ∀ c : Op H, L*c*star L = R*c*star R) :
    ∃ w : ℂ, w*star w = 1 ∧ L = w • R := by
  have e := h 1
  rw [mul_one, mul_one] at e
  by_cases z : L = 0
  · rw [z, zero_mul] at e
    have k := mul_star_self_eq_zero.mp e.symm
    exact ⟨1, by simp, by simp [k,z]⟩
  obtain ⟨w,hw⟩ := scalar_ratio H z h
  have n : R*star R ≠ 0 := e ▸ mul_star_self_eq_zero.not.mpr z
  rw [hw, star_smul, smul_mul_assoc, mul_smul_comm, smul_smul] at e
  exact ⟨w, smul_left_injective ℂ n (e.trans (one_smul ℂ _).symm), hw⟩

end Twist.BH
