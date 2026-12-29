/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under the Apache License, Version 2.0, as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import OneRule.Compatible

/-!
# The phase of an effect

Write an invertible effect as a multiple of `e^x`. Its phase `V x` is a unitary that depends on `x`
alone. Phases multiply when commuting `x` are added, and the phase of `e^(a p)`, for a real number
`a` and a projection `p ≠ 1`, is a number `psi a` of absolute value 1 on the range of `p`
(`Twist.BH.Rule.V_smul_proj`, `Twist.BH.Rule.psi_add`).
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
local instance ratOp : NormedAlgebra ℚ (Op H) := .restrictScalars ℚ ℂ (Op H)

/-- `e^(x/2)`, the square root of `e^x`. -/
def rootExp (x : Op H) := exp ((2:ℝ)⁻¹ • x)

lemma rootExp_sa (h : IsSelfAdjoint x) : IsSelfAdjoint (rootExp x) :=
  (IsSelfAdjoint.smul (show IsSelfAdjoint ((2:ℝ)⁻¹) from star_trivial _) h).exp

lemma rootExp_sq (x : Op H) : rootExp x * rootExp x = exp x := by
  unfold rootExp
  rw [← exp_add_of_commute (.refl _), ← add_smul, show (2:ℝ)⁻¹ + 2⁻¹ = 1 by norm_num, one_smul]

/-- `u` is a phase of `e^x`: a unitary such that some multiple `a` of `e^x` acts by `b ↦ X b X⋆`
with `X = √a · u`. -/
def Rep (s : Eff (Op H) → Eff (Op H) → Eff (Op H)) (x u : Op H) : Prop :=
  u ∈ unitary (Op H) ∧ ∃ (r : ℝ) (a : Eff (Op H)), 0 < r ∧ a.val = r • exp x ∧
    ∀ b, (s a b).val = r • ((rootExp x * u) * b.val * star (rootExp x * u))

/-- A rule that obeys the five laws, together with its shape from `Shape.lean`. -/
structure Rule (s : Eff (Op H) → Eff (Op H) → Eff (Op H)) : Prop where
  law : Laws s
  sh : Shape s

namespace Rule
variable (h : Rule s)
include h

lemma cm {a b : Eff (Op H)} (c : Commute a.val b.val) : (s a b).val = a.val*b.val := by
  obtain ⟨X,_,w,k,e⟩ := h.sh a
  rw [e, ← (k _ c.symm).eq, mul_assoc, w, c.eq]

lemma assoc {a b : Eff (Op H)} (c : Commute a.val b.val) (b' : Eff (Op H)) :
    s a (s b b') = s (s a b) b' :=
  (h.law.S4 a b (Subtype.ext (by rw [h.cm c, h.cm c.symm, c.eq]))).2 b'

lemma scale {a b : Eff (Op H)} {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (e : a.val = r • b.val) (c : Eff (Op H)) : (s a c).val = r • (s b c).val := by
  let d : Eff (Op H) := ⟨r • 1, smul_nonneg hr zero_le_one,
    (smul_le_smul_of_nonneg_right hr' zero_le_one).trans_eq (one_smul _ _)⟩
  have comm (y : Eff (Op H)) : Commute d.val y.val := (Commute.one_left _).smul_left _
  have k (y : Eff (Op H)) : (s d y).val = r • y.val := by
    rw [h.cm (comm y)]; change (r • (1 : Op H))*_ = _; rw [smul_mul_assoc,one_mul]
  rw [show a = s d b from Subtype.ext (e.trans (k b).symm), ← h.assoc (comm b), k]

lemma compare {a b : Eff (Op H)} {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (e : a.val = r • x) (f : b.val = t • x) (c : Eff (Op H)) :
    t • (s a c).val = r • (s b c).val := by
  rcases le_total r t with k|k
  · rw [h.scale (div_nonneg hr.le ht.le) ((div_le_one ht).mpr k)
        (b := b) (by rw [e,f, smul_smul, div_mul_cancel₀ _ ht.ne']),
        smul_smul, mul_div_cancel₀ _ ht.ne']
  · rw [h.scale (div_nonneg ht.le hr.le) ((div_le_one hr).mpr k)
        (a := b) (b := a) (by rw [e,f, smul_smul, div_mul_cancel₀ _ hr.ne']),
        smul_smul, mul_div_cancel₀ _ hr.ne']

lemma eval (hu : Rep s x u) {a : Eff (Op H)} {r : ℝ} (hr : 0 < r)
    (e : a.val = r • exp x) (c : Eff (Op H)) :
    (s a c).val = r • ((rootExp x * u) * c.val * star (rootExp x * u)) := by
  obtain ⟨_,t,b,ht,f,w⟩ := hu
  apply smul_right_injective _ ht.ne'
  dsimp only
  rw [h.compare hr ht e f, w, smul_comm r t]

lemma ratio [Nontrivial H] (hu : Rep s x u) (hv : Rep s x v) : ∃ z : ℂ, u = z • v := by
  have uu : IsUnit u := @Unitary.isUnit_coe _ _ _ ⟨u, hu.1⟩
  obtain ⟨_,r,a,hr,e,w⟩ := hu
  have un : IsUnit (rootExp x) := isUnit_exp _
  obtain ⟨z,k⟩ := scalar_ratio H (un.mul uu).ne_zero (R := rootExp x * v)
    (Twist.extend (fun c => smul_right_injective _ hr.ne' ((w c).symm.trans (h.eval hv hr e c))))
  exact ⟨z, un.mul_left_cancel (by rw [mul_smul_comm,k])⟩

lemma get (hx : IsSelfAdjoint x) :
    ∃ u, Rep s x u ∧ ∀ y, Commute y x → Commute y u := by
  obtain ⟨r,hr,b⟩ := Twist.shrink (exp x) ⟨hx.exp_nonneg,isUnit_exp _⟩
  let a : Eff (Op H) := ⟨r • exp x,smul_nonneg hr.le hx.exp_nonneg,b⟩
  obtain ⟨w,n,d,k,e⟩ := h.sh a
  let B := Real.sqrt r • rootExp x
  have st : star B = B := (IsSelfAdjoint.smul (show IsSelfAdjoint (Real.sqrt r) from
    star_trivial _) (rootExp_sa hx)).star_eq
  have sq : B*B = a.val := by
    unfold B
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,Real.mul_self_sqrt hr.le,rootExp_sq]
  have un := ((Commute.refl B).isUnit_mul_iff.mp
    (sq ▸ (scale_pos hr (show IsStrictlyPositive (exp x) from ⟨hx.exp_nonneg,isUnit_exp _⟩)).isUnit : IsUnit (B*B))).1
  let u := ↑(un.unit⁻¹) * w
  have bu : B*u = w := by unfold u; rw [← mul_assoc,IsUnit.mul_val_inv,one_mul]
  have com (y : Op H) (c : Commute y x) : Commute y u := by
    have cb : Commute y B := (c.smul_right _).exp_right.smul_right _
    apply un.mul_left_cancel
    rw [← mul_assoc, ← cb.eq, mul_assoc, bu, (k y (c.exp_right.smul_right r)).eq, ← mul_assoc B u, bu]
  have ux := com _ (.refl _)
  have ub : Commute B u := (ux.smul_left _).exp_left.smul_left _
  have uu : u * star u = 1 := by
    apply un.mul_left_cancel
    apply un.mul_right_cancel
    rw [mul_one]
    rw [← sq, ← bu, star_mul, st] at d
    simpa only [mul_assoc] using d
  have us : Commute (star u) x := by
    have c := ux.symm.star_star
    rwa [hx.star_eq] at c
  refine ⟨u,⟨Unitary.mem_iff.mpr ⟨(com _ us).eq.trans uu,uu⟩,r,a,hr,rfl,fun c => ?_⟩,com⟩
  rw [e, ← bu]
  unfold B
  rw [smul_mul_assoc, star_smul, star_trivial, smul_mul_assoc, smul_mul_assoc,
    mul_smul_comm, smul_smul, Real.mul_self_sqrt hr.le]

lemma bic [Nontrivial H] (hx : IsSelfAdjoint x) (hu : Rep s x u) (c : Commute y x) :
    Commute y u := by
  obtain ⟨v,hv,k⟩ := h.get hx
  obtain ⟨z,rfl⟩ := h.ratio hu hv
  exact (k y c).smul_right _

/-- Phases multiply when commuting `x` and `y` are added. -/
lemma prod [Nontrivial H] (hx : IsSelfAdjoint x) (hu : Rep s x u)
    (hv : Rep s y v) (c : Commute x y) : Rep s (x+y) (u*v) := by
  have m : Commute u (rootExp y) := ((h.bic hx hu c.symm).symm.smul_right _).exp_right
  obtain ⟨a,r,d,hr,e,w⟩ := hu
  obtain ⟨b,t,f,ht,g,z⟩ := hv
  have l : Commute d.val f.val := by
    rw [e,g]; exact (c.exp_left.exp_right.smul_left _).smul_right _
  refine ⟨(unitary _).mul_mem a b,r*t,s d f,mul_pos hr ht,?_,fun j => ?_⟩
  · rw [h.cm l,e,g,smul_mul_assoc,mul_smul_comm,smul_smul,exp_add_of_commute c]
  have eq : rootExp (x+y) * (u*v) = (rootExp x*u)*(rootExp y*v) := by
    have re : rootExp (x+y) = rootExp x * rootExp y := by
      unfold rootExp
      rw [smul_add, exp_add_of_commute ((c.smul_left _).smul_right _)]
    rw [re,mul_assoc,← mul_assoc (rootExp y),← m.eq]
    simp only [mul_assoc]
  rw [← h.assoc l, w, z, mul_smul_comm, smul_mul_assoc, smul_smul, eq, star_mul]
  simp only [star_mul,mul_assoc]

omit h in
lemma rephase (hu : Rep s x u) {z : ℂ} (hz : z*star z = 1) : Rep s x (z • u) := by
  obtain ⟨a,r,d,hr,e,w⟩ := hu
  refine ⟨Unitary.mem_iff.mpr ⟨?_,?_⟩,r,d,hr,e,fun j => ?_⟩
  · rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (star z), hz, one_smul,
      Unitary.star_mul_self_of_mem a]
  · rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, hz, one_smul,
      Unitary.mul_star_self_of_mem a]
  · rw [w, mul_smul_comm,star_smul,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul,hz,one_smul]

lemma scalar_on [Nontrivial H] (hx : IsSelfAdjoint x) (hu : Rep s x u)
    (np : p ≠ 0) {a : ℝ} (e : x*p = a • p) :
    ∃ z : ℂ, z*star z = 1 ∧ p = z • (u*p) := by
  have g := congrArg star e
  rw [star_mul,hx.star_eq,star_smul,star_trivial a] at g
  have f (b : Op H) : Commute (p*b*star p) x := by
    rw [Commute, SemiconjBy, mul_assoc, g, mul_smul_comm,
      ← mul_assoc x, ← mul_assoc, e, smul_mul_assoc, smul_mul_assoc]
  obtain ⟨z,k⟩ := scalar_ratio H np (R := u*p) (fun b => by
    have l := (h.bic hx hu (f b)).eq
    rw [star_mul, ← mul_assoc _ (star p), mul_assoc u p, mul_assoc u, ← l, mul_assoc _ u, Unitary.mul_star_self_of_mem hu.1, mul_one])
  have eq : star p*p = (z * star z) • (star p*p) := by
    conv => lhs; rw [k]
    rw [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (star z), star_mul,
      mul_assoc, ← mul_assoc (star u), Unitary.star_mul_self_of_mem hu.1, one_mul]
  exact ⟨z, smul_left_injective ℂ (star_mul_self_eq_zero.not.mpr np)
    (eq.symm.trans (one_smul ℂ _).symm), k⟩

/-- A phase is fixed only up to a number of absolute value 1. It can be chosen to be 1 where `x` is
0. -/
lemma normalized [Nontrivial H] (hx : IsSelfAdjoint x) :
    ∃ u, Rep s x u ∧ ∀ p, x*p = 0 → u*p = p := by
  obtain ⟨u,hu,_⟩ := h.get hx
  obtain ⟨p,hp,e,ann,_⟩ := support hx
  have k (b : Op H) (hb : x*b = 0) : (1-p)*b = b := by
    have g := congrArg star hb
    rw [star_mul,hx.star_eq,star_zero] at g
    have w := congrArg star (ann _ g)
    rw [star_mul,hp.isSelfAdjoint.star_eq, star_star,star_zero] at w
    rw [sub_mul,one_mul,w,sub_zero]
  suffices ∃ v, Rep s x v ∧ v*(1-p) = 1-p by
    obtain ⟨v,hv,t⟩ := this
    exact ⟨v,hv,fun b hb => by rw [← k b hb, ← mul_assoc,t]⟩
  by_cases l : 1-p = 0
  · exact ⟨u,hu,by rw [l,mul_zero]⟩
  obtain ⟨z,hz,g⟩ := h.scalar_on hx hu l (a := 0) (by rw [mul_sub,mul_one,e,sub_self,zero_smul])
  exact ⟨_,rephase hu hz,by rw [smul_mul_assoc,← g]⟩

variable [Nontrivial H]
open Classical in
/-- The phase of `e^x` that is 1 where `x` is 0. -/
def V (h : Rule s) (x : Op H) := if hx : IsSelfAdjoint x then (h.normalized hx).choose else 1

lemma rep (hx : IsSelfAdjoint x) : Rep s x (h.V x) := by
  rw [V,dite_eq_left hx]; exact (h.normalized hx).choose_spec.1

lemma fix (hx : IsSelfAdjoint x) (e : x*p = 0) : h.V x*p = p := by
  rw [V,dite_eq_left hx]; exact (h.normalized hx).choose_spec.2 _ e

/-- The phase commutes with everything `x` commutes with. -/
lemma V_commute (hx : IsSelfAdjoint x) (c : Commute y x) : Commute y (h.V x) :=
  h.bic hx (h.rep hx) c

/-- `V (x + y) = V x · V y` if `x` and `y` commute and vanish on a common part of the space. -/
lemma V_add (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y) (c : Commute x y)
    (np : p ≠ 0) (e : x*p = 0) (f : y*p = 0) : h.V (x+y) = h.V x*h.V y := by
  obtain ⟨z,k⟩ := h.ratio (h.rep (hx.add hy)) (h.prod hx (h.rep hx) (h.rep hy) c)
  have w := h.fix (hx.add hy) (p := p) (by rw [add_mul,e,f,zero_add])
  rw [k,smul_mul_assoc,mul_assoc,h.fix hy f,h.fix hx e] at w
  rw [k,smul_left_injective ℂ np (w.trans (one_smul ℂ _).symm),one_smul]

/-- Where `x` and `y` agree, so do their phases. -/
lemma V_local (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y) (c : Commute x y)
    (np : p ≠ 0) (e : x*p = 0) (f : y*p = 0) (eq : x*q = y*q) :
    h.V x*q = h.V y*q := by
  have g := h.V_add hy (hx.sub hy) (c.symm.sub_right (.refl _)) np f (by rw [sub_mul,e,f,sub_zero])
  rw [add_sub_cancel] at g
  rw [g,mul_assoc,h.fix (hx.sub hy) (by rw [sub_mul,eq,sub_self])]

omit h in
omit [Nontrivial H] in
lemma flip {a b : Op H} (e : a*b = 0) : star b * star a = 0 := by
  rw [← star_mul,e,star_zero]

omit h in
omit [Nontrivial H] in
lemma reverse0 {a b : Op H} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b)
    (e : a*b = 0) : b*a = 0 := by simpa only [ha.star_eq,hb.star_eq] using flip e

lemma fix' (hx : IsSelfAdjoint x) (e : p*x = 0) : p*h.V x = p := by
  have k := flip e
  rw [hx.star_eq] at k
  have l := congrArg star (h.fix hx k)
  rw [star_mul,star_star] at l
  calc
    _ = p * star (h.V x) * h.V x := by rw [l]
    _ = _ := by rw [mul_assoc,Unitary.star_mul_self_of_mem (h.rep hx).1,mul_one]

/-- If `x v = v y`, then `V x · v = v · V y`. First for `x` and `y` that live on parts orthogonal to
each other. -/
lemma V_intertwine_disjoint (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y)
    (e : x*y = 0) (f : x*v = v*y) (a : y*v = 0) (b : v*x = 0) :
    h.V x*v = v*h.V y := by
  have k := h.prod hx (h.rep hx) (h.rep hy) (e.trans (reverse0 hx hy e).symm)
  have l := (h.bic (hx.add hy) k (y := v) (by
    rw [Commute, SemiconjBy,add_mul,mul_add,a,b,f,zero_add,add_zero])).eq
  rwa [← mul_assoc,h.fix' hx b,mul_assoc (h.V x),h.fix hy a,eq_comm] at l

/-- If `x v = v y`, then `V x · v = v · V y`, provided that `x` and `y` vanish on a copy of the
space. -/
lemma V_intertwine (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y)
    {j : Op H} (iso : star j*j = 1) (a : x*j = 0) (b : y*j = 0) (f : x*v = v*y) :
    h.V x*v = v*h.V y := by
  have k (z w : Op H) (hz : IsSelfAdjoint z) (e : z*j = 0) (l : z*w = w*y)
      (r : star j*w = 0) : h.V z*w = w*(star j*h.V (j*y*star j)*j) := by
    have g := flip e
    rw [hz.star_eq] at g
    have d := h.V_intertwine_disjoint hz (hy.conjugate j) (v := w*star j)
      (by rw [← mul_assoc,← mul_assoc,e,zero_mul,zero_mul])
      (by simp only [← mul_assoc,l]; rw [mul_assoc w (star j) j,iso,mul_one])
      (by rw [← mul_assoc,mul_assoc (j*y),r,mul_zero,zero_mul])
      (by rw [mul_assoc,g,mul_zero])
    have m := congrArg (fun t => t*j) d
    simp only [mul_assoc,iso,mul_one] at m
    simpa only [mul_assoc] using m
  have allw (z w : Op H) (hz : IsSelfAdjoint z) (e : z*j = 0) (l : z*w = w*y) :
      h.V z*w = w*(star j*h.V (j*y*star j)*j) := by
    have g' := flip e
    rw [hz.star_eq] at g'
    have r : star j*w*y = 0 := by rw [mul_assoc,← l,← mul_assoc,g',zero_mul]
    have t := k z (w-j*(star j*w)) hz e
      (by rw [mul_sub,← mul_assoc,e,zero_mul,sub_zero,sub_mul,mul_assoc j,r,mul_zero,sub_zero,l])
      (by rw [mul_sub, ← mul_assoc, iso,one_mul,sub_self])
    have f := h.fix' (hy.conjugate j) (p := star j*w*star j)
      (by simp only [← mul_assoc]; rw [mul_assoc _ (star j) j,iso,mul_one,r,zero_mul])
    rw [mul_sub,sub_mul,← mul_assoc (h.V z),h.fix hz e,mul_assoc j _ (star j*_ *j),
        ← mul_assoc (star j*w),← mul_assoc (star j*w),f,mul_assoc (star j*w),iso,mul_one] at t
    exact sub_left_injective t
  have t := allw y 1 hy b (by rw [mul_one,one_mul])
  rw [mul_one,one_mul] at t
  exact (allw x v hx a f).trans (congrArg (v*·) t.symm)

omit h [Nontrivial H] in
lemma scalar_sa (hp : IsStarProjection p) (a : ℝ) : IsSelfAdjoint (a • p) :=
  IsSelfAdjoint.smul (show IsSelfAdjoint a from star_trivial _) hp.isSelfAdjoint

lemma point (hp : IsStarProjection p) (np : p ≠ 0) (a : ℝ) :
    ∃ z : ℂ, z*star z = 1 ∧ h.V (a • p)*p = z • p := by
  have t := scalar_sa hp a
  obtain ⟨z,hz,k⟩ := h.scalar_on t (h.rep t) np (a := a)
    (by rw [smul_mul_assoc,hp.isIdempotentElem.eq])
  refine ⟨star z, by rw [star_star,mul_comm,hz],?_⟩
  conv => rhs; rw [k]
  rw [smul_smul,mul_comm,hz,one_smul]

omit h [Nontrivial H] in
omit [CompleteSpace H] in
lemma vec (np : p ≠ 0) : ∃ b, p b ≠ 0 := by
  by_contra! e
  exact np (ContinuousLinearMap.ext e)

omit h [Nontrivial H] in
lemma link (hp : IsStarProjection p) (hq : IsStarProjection q) (np : p ≠ 0) (nq : q ≠ 0) :
    ∃ v : Op H, v ≠ 0 ∧ p*v = v ∧ v*q = v := by
  obtain ⟨b,hb⟩ := vec np
  obtain ⟨d,hd⟩ := vec nq
  let v := rankOne ℂ (p b) (q d)
  refine ⟨v,fun e => ?_,ContinuousLinearMap.ext fun i => ?_,ContinuousLinearMap.ext fun i => ?_⟩
  · have r := DFunLike.congr_fun e (q d)
    exact (smul_ne_zero (inner_self_ne_zero.mpr hd) hb) r
  · have f : p (p b) = p b := DFunLike.congr_fun hp.isIdempotentElem.eq b
    rw [mul_apply_eq_comp]; simp only [v,rankOne_apply,map_smul,f]
  · have f : q (q d) = q d := DFunLike.congr_fun hq.isIdempotentElem.eq d
    rw [mul_apply_eq_comp]; simp only [v,rankOne_apply,← adjoint_inner_left q, ← star_eq_adjoint,
      hq.isSelfAdjoint.star_eq,f]

lemma bridge (hp : IsStarProjection p) (hq : IsStarProjection q) (np : p ≠ 0) (nq : q ≠ 0)
    (pq : p*q = 0) (a : ℝ) {z : ℂ} (k : h.V (a • p)*p = z • p) :
    h.V (a • q)*q = z • q := by
  obtain ⟨v,nv,b,d⟩ := link hp hq np nq
  obtain ⟨w,_,l⟩ := h.point hq nq a
  have f := reverse0 hp.isSelfAdjoint hq.isSelfAdjoint pq
  have t := h.V_intertwine_disjoint (scalar_sa hp a) (scalar_sa hq a) (v := v)
    (by rw [smul_mul_assoc,mul_smul_comm,pq,smul_zero,smul_zero])
    (by rw [smul_mul_assoc,mul_smul_comm,b,d])
    (by rw [smul_mul_assoc, ← b, ← mul_assoc, f,zero_mul,smul_zero])
    (by rw [mul_smul_comm, ← d, mul_assoc,f,mul_zero,smul_zero])
  have m := (h.V_commute (scalar_sa hq a) ((Commute.refl q).smul_right a)).eq.trans l
  have eq : z • v = w • v := by
    calc
      _ = h.V (a • p)*v := by rw [← b,← mul_assoc,k,smul_mul_assoc]
      _ = _ := by rw [t,← d,mul_assoc,m,mul_smul_comm]
  rw [l,smul_left_injective ℂ nv eq]

open Submodule
def ray (b : H) := (ℂ ∙ b).starProjection

omit h [Nontrivial H] in
omit [CompleteSpace H] in
lemma ray_ne {b : H} (hb : b ≠ 0) : ray b ≠ 0 := by
  intro e
  have g : ray b b = b := starProjection_eq_self_iff.mpr (mem_span_singleton_self b)
  rw [e] at g
  exact hb g.symm

omit h [Nontrivial H] in
omit [CompleteSpace H] in
lemma ray_ann {b : H} (e : p b = 0) : p*ray b = 0 := by
  apply ContinuousLinearMap.ext
  intro d
  obtain ⟨c,w⟩ := mem_span_singleton.mp ((ℂ ∙ b).starProjection_apply_mem d)
  change p ((ℂ ∙ b).starProjection d) = 0
  rw [← w,map_smul,e,smul_zero]

omit h [Nontrivial H] in
lemma ker_ray (hp : IsStarProjection p) (np : p ≠ 1) : ∃ b, b ≠ 0 ∧ p*ray b = 0 := by
  obtain ⟨b,hb⟩ := vec (sub_ne_zero.mpr (Ne.symm np))
  exact ⟨_,hb,ray_ann (DFunLike.congr_fun hp.mul_one_sub_self b)⟩

variable [Fact (¬ FiniteDimensional ℂ H)]
omit h [Nontrivial H] in
omit [CompleteSpace H] in
lemma third (b d : H) : ∃ c, c ≠ 0 ∧ ray b * ray c = 0 ∧ ray d * ray c = 0 := by
  let K := span ℂ ({b,d} : Set H)
  have : FiniteDimensional ℂ K := FiniteDimensional.span_of_finite _ (by simp)
  have n : Kᗮ ≠ ⊥ := by
    intro e
    exact (Fact.out : ¬ FiniteDimensional ℂ H) (FiniteDimensional.of_surjective K.subtype
      (LinearMap.range_eq_top.mp (K.range_subtype.trans (orthogonal_eq_bot_iff.mp e))))
  obtain ⟨c,hc,nc⟩ := exists_mem_ne_zero_of_ne_bot n
  have k (v : H) (hv : v ∈ K) : ray v * ray c = 0 :=
    ray_ann ((starProjection_apply_eq_zero_iff _).mpr
      (mem_orthogonal_singleton_iff_inner_right.mpr ((mem_orthogonal _ _).mp hc _ hv)))
  exact ⟨c,nc,k b (subset_span (by simp)),k d (subset_span (by simp))⟩

lemma universal (a : ℝ) :
    ∃ z : ℂ, z*star z = 1 ∧ ∀ p : Op H, IsStarProjection p → p ≠ 1 →
      h.V (a • p)*p = z • p := by
  obtain ⟨b,hb⟩ := exists_ne (0:H)
  obtain ⟨z,hz,k⟩ := h.point isStarProjection_starProjection (ray_ne hb) a
  refine ⟨z,hz,fun p hp np => ?_⟩
  by_cases w : p = 0
  · rw [w,mul_zero,smul_zero]
  obtain ⟨d,nd,g⟩ := ker_ray hp np
  obtain ⟨c,nc,f,l⟩ := third b d
  have m := h.bridge isStarProjection_starProjection isStarProjection_starProjection
    (ray_ne hb) (ray_ne nc) f a k
  have r : IsStarProjection (ray c) := isStarProjection_starProjection
  have j : IsStarProjection (ray d) := isStarProjection_starProjection
  have t := h.bridge r j (ray_ne nc) (ray_ne nd) (reverse0 j.isSelfAdjoint r.isSelfAdjoint l) a m
  exact h.bridge j hp (ray_ne nd) w (reverse0 hp.isSelfAdjoint j.isSelfAdjoint g) a t

/-- The number that is the phase of `e^(a p)` on the range of `p`. It is the same for every
projection `p ≠ 1`. -/
def psi (h : Rule s) (a : ℝ) := (h.universal a).choose

lemma psi_unit (a : ℝ) : h.psi a * star (h.psi a) = 1 := (h.universal a).choose_spec.1

/-- The phase of `e^(a p)` is `psi a` on the range of a projection `p ≠ 1`. -/
lemma V_smul_proj (a : ℝ) (hp : IsStarProjection p) (np : p ≠ 1) :
    h.V (a • p)*p = h.psi a • p := (h.universal a).choose_spec.2 _ hp np

omit h in
lemma proper : ∃ p : Op H, IsStarProjection p ∧ p ≠ 0 ∧ p ≠ 1 := by
  obtain ⟨b,hb⟩ := exists_ne (0:H)
  obtain ⟨c,nc,f,_⟩ := third b b
  refine ⟨ray b,isStarProjection_starProjection,ray_ne hb,fun e => ?_⟩
  rw [e,one_mul] at f
  exact ray_ne nc f

/-- `psi` turns sums into products. Nothing is known about its continuity at this point. -/
lemma psi_add (a b : ℝ) : h.psi (a+b) = h.psi a * h.psi b := by
  obtain ⟨p,hp,np,n⟩ := proper (H := H)
  apply smul_left_injective ℂ np
  have g := h.V_add (scalar_sa hp a) (scalar_sa hp b)
    (((Commute.refl _).smul_left _).smul_right _) (sub_ne_zero.mpr (Ne.symm n))
    (by rw [smul_mul_assoc,hp.mul_one_sub_self,smul_zero])
    (by rw [smul_mul_assoc,hp.mul_one_sub_self,smul_zero])
  dsimp only
  rw [← h.V_smul_proj _ hp n,add_smul,g,mul_assoc,h.V_smul_proj _ hp n,mul_smul_comm,h.V_smul_proj _ hp n,
    smul_smul,mul_comm]

end Rule
end Twist.BH

end
