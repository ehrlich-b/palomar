/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under the Apache License, Version 2.0, as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Mathlib.Analysis.Normed.Operator.Extend
public import OneRule.Auto

/-!
# Every effect: the row is a sandwich

For every effect `a` there is a normal operator `X` with `X X⋆ = a` and `a ∘ b = X b X⋆` for all `b`
(`Twist.BH.shape_three`). It is `√a` times a phase (`Twist.BH.partial_phase`).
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

lemma small_corner {a p y : A} {r : ℝ} (hr : 0 < r)
    (hp : IsStarProjection p) (c : Commute a p) (lo : 0 ≤ y) (hy : y ≤ 1)
    (le : y ≤ a) (k : a * (1-p) ≤ r • (1-p)) :
    ‖y - p*y*p‖ ≤ 2 * Real.sqrt r := by
  let q := 1-p
  have u : y*y ≤ y := by
    have v := ((Commute.one_right y).sub_right (.refl _)).mul_nonneg lo (sub_nonneg.mpr hy)
    rwa [mul_sub, mul_one, sub_nonneg] at v
  have d := (Commute.one_right _).sub_right c
  have b := IsSelfAdjoint.conjugate_le_conjugate (u.trans le) hp.one_sub.isSelfAdjoint
  rw [← d.eq, mul_assoc a, hp.one_sub.isIdempotentElem.eq] at b
  have v := b.trans (k.trans (smul_le_smul_of_nonneg_left hp.one_sub.le_one hr.le))
  have z : ‖y*q‖ ≤ Real.sqrt r := by
    apply Real.le_sqrt_of_sq_le
    rw [sq, ← CStarRing.norm_star_mul_self, star_mul, hp.one_sub.isSelfAdjoint.star_eq,
      lo.isSelfAdjoint.star_eq, ← mul_assoc, mul_assoc q y y]
    exact ((normBounds (IsSelfAdjoint.of_nonneg (IsSelfAdjoint.conjugate_nonneg
      ((Commute.refl y).mul_nonneg lo lo) hp.one_sub.isSelfAdjoint)) hr.le).mpr
      ⟨(neg_nonpos.mpr (smul_nonneg hr.le zero_le_one)).trans
        (IsSelfAdjoint.conjugate_nonneg ((Commute.refl y).mul_nonneg lo lo)
          hp.one_sub.isSelfAdjoint),v⟩)
  have z' : ‖q*y‖ ≤ Real.sqrt r := by
    rw [← norm_star, star_mul, hp.one_sub.isSelfAdjoint.star_eq, lo.isSelfAdjoint.star_eq]
    exact z
  have m : ‖p*(y*q)‖ ≤ Real.sqrt r :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      ((CStarAlgebra.norm_le_one_iff_of_nonneg _ hp.nonneg).mpr hp.le_one)).trans z)
  rw [show y-p*y*p = q*y + p*(y*q) by unfold q; noncomm_ring, two_mul]
  exact (norm_add_le _ _).trans (add_le_add z' m)

lemma norm_by_effects (F : A →L[ℂ] A) {r : ℝ} (hr : 0 ≤ r)
    (k : ∀ x : Eff A, ‖F x.val‖ ≤ r) : ‖F‖ ≤ 4*r := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro x hx
  obtain ⟨y,hy,ey,e⟩ := CStarAlgebra.exists_sum_four_nonneg x
  rw [e, map_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => r) fun i _ => ?_).trans ?_)
  · rw [map_smul, norm_smul, norm_pow, Complex.norm_I, one_pow, one_mul]
    exact k ⟨_,hy i,(CStarAlgebra.norm_le_one_iff_of_nonneg _ (hy i)).mp ((ey i).trans_eq hx)⟩
  · simp

def sandwiches (a : Op H) : Set (Op H →L[ℂ] Op H) :=
  {F | ∃ X : Op H, IsStarNormal X ∧ (∀ c, Commute c a → Commute c X) ∧
    ∀ b, F b = X * b * star X}

namespace Three
variable {s : Eff (Op H) → Eff (Op H) → Eff (Op H)} (h : Three s)
include h

/-- Cut off the part of `a` below `r`. On what is left the row is a sandwich. -/
lemma cut_shape (a : Eff (Op H)) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ p : Op H, IsStarProjection p ∧ Commute a.val p ∧ a.val * (1-p) ≤ r • (1-p) ∧
      (mulLeftRight ℂ _ p p).comp (h.L a) ∈ sandwiches a.val := by
  obtain ⟨p,hp,k,lo,hi⟩ := cut a r
  have c := k _ (.refl _)
  have m := c.mul_nonneg a.property.1 hp.nonneg
  have l := part_le hp a.property.2 c
  let b : Eff (Op H) := ⟨a.val*p+(1-p),add_nonneg m hp.one_sub.nonneg,
    (add_le_add_left l _).trans_eq (add_sub_cancel _ _)⟩
  have hb : IsStrictlyPositive b.val := by
    apply (IsStrictlyPositive.smul hr (isStrictlyPositive_one (A := Op H))).of_le
    have d := smul_le_smul_of_nonneg_right hr' hp.one_sub.nonneg
    rw [one_smul] at d
    exact (show r • (1 : Op H) = r • p + r • (1-p) by module).trans_le (add_le_add lo d)
  have bc (x : Op H) (cx : Commute x a.val) : Commute x b.val :=
    (cx.mul_right (k _ cx)).add_right ((Commute.one_right _).sub_right (k _ cx))
  have pb := bc p c.symm
  have eq : s (proj hp) a = s (proj hp) b := by
    apply Subtype.ext
    rw [h.multiply c.symm, h.multiply pb]
    change p * a.val = p * (a.val*p + (1-p))
    rw [mul_add, ← mul_assoc, ← c.eq, mul_assoc, hp.isIdempotentElem.eq, hp.mul_one_sub_self, add_zero]
  obtain ⟨X,n,_,d,e⟩ := h.invertible hb
  have t := d p pb
  have ts := t.star_star
  rw [hp.isSelfAdjoint.star_eq] at ts
  refine ⟨p,hp,c,hi,p*X,?_,fun x cx => (k x cx).mul_right (d x (bc x cx)), fun x => ?_⟩
  · constructor
    change star (p*X) * (p*X) = p*X * star (p*X)
    rw [star_mul, hp.isSelfAdjoint.star_eq, ← mul_assoc, mul_assoc (star X), hp.isIdempotentElem.eq,
      ← ts.eq, mul_assoc, n.star_comm_self.eq, ← mul_assoc, ← mul_assoc,
      mul_assoc p X p, ← t.eq, ← mul_assoc p p, hp.isIdempotentElem.eq]
  · change (proj hp).val * h.L a x * (proj hp).val = _
    rw [← h.compressL (p := proj hp) hp,
      h.compose (a := proj hp) (b := a) c.symm, eq, ← h.compose (a := proj hp) (b := b) pb, h.compressL (p := proj hp) hp, e, star_mul]
    change p * _ * p = _ * _ * (star X * star p)
    rw [hp.isSelfAdjoint.star_eq]
    simp only [mul_assoc]

end Three

lemma Three.approx {s : Eff (Op H) → Eff (Op H) → Eff (Op H)}
    (h : Three s) (a : Eff (Op H)) : h.L a ∈ closure (sandwiches a.val) := by
  apply Metric.mem_closure_iff.mpr
  intro ε he
  let t := min 1 (ε/16)
  have ht : 0 < t := lt_min zero_lt_one (by positivity)
  have ht' : t ≤ 1 := min_le_left _ _
  obtain ⟨p,hp,c,k,m⟩ := h.cut_shape a (sq_pos_of_pos ht)
    (by rw [sq]; exact (mul_le_of_le_one_right ht.le ht').trans ht')
  refine ⟨_,m,?_⟩
  rw [dist_eq_norm]
  refine (norm_by_effects _ (show 0 ≤ 2 * Real.sqrt (t^2) by positivity) ?_).trans_lt ?_
  · intro x
    rw [sub_apply, comp_apply, mulLeftRight_apply, h.onE]
    exact small_corner (sq_pos_of_pos ht) hp c (s a x).property.1 (s a x).property.2 (h.le a x) k
  · rw [Real.sqrt_sq ht.le]
    have lt : t ≤ ε/16 := min_le_right _ _
    linarith

lemma column_sand {F : Op H →L[ℂ] Op H} {X : Op H}
    (k : ∀ b, F b = X*b*star X) (e f : H) :
    column F e f = ⟪X e, f⟫_ℂ • X := by
  apply ContinuousLinearMap.ext
  intro x
  rw [column_apply, k]
  simp only [mul_apply_eq_comp, rankOne_apply, star_eq_adjoint, adjoint_inner_right,
    map_smul, smul_apply]

lemma column_cont (e f : H) : Continuous (fun F : Op H →L[ℂ] Op H => column F e f) :=
  continuous_const.clm_comp (continuous_id.clm_comp continuous_const)

lemma closed_identity {D : Type u} [TopologicalSpace D] {B : Type v} [TopologicalSpace B] [T2Space B]
    {S : Set D} {x : D} (hx : x ∈ closure S)
    (f g : D → B) (hf : Continuous f) (hg : Continuous g) (eq : ∀ y ∈ S, f y = g y) :
    f x = g x := closure_minimal (t := {y | f y = g y}) (fun y hy => eq y hy)
      (isClosed_eq hf hg) hx

/-- Quadratic identity without any choice of phases. -/
theorem column_identity {a : Op H} {L : Op H →L[ℂ] Op H}
    (ha : L ∈ closure (sandwiches a)) (e f : H) :
    IsStarNormal (column L e f) ∧ (∀ c, Commute c a → Commute c (column L e f)) ∧
    ∀ b, column L e f * b * star (column L e f) = ⟪f, L (rankOne ℂ e e) f⟫_ℂ • L b := by
  have u := column_cont e f
  refine ⟨⟨?_⟩, fun c hc => ?_, fun b => ?_⟩
  · refine closed_identity ha (fun F => star (column F e f) * column F e f)
      (fun F => column F e f * star (column F e f)) (u.star.mul u) (u.mul u.star) ?_
    rintro F ⟨X,n,_,k⟩
    rw [column_sand k]
    exact (IsStarNormal.smul _ X).star_comm_self.eq
  · refine closed_identity ha (fun F => c * column F e f) (fun F => column F e f * c)
      (continuous_const.mul u) (u.mul continuous_const) ?_
    rintro F ⟨X,_,v,k⟩
    rw [column_sand k]
    exact ((v c hc).smul_right _).eq
  · refine closed_identity ha (fun F => column F e f * b * star (column F e f))
      (fun F => ⟪f, F (rankOne ℂ e e) f⟫_ℂ • F b)
      ((u.mul continuous_const).mul u.star) (by fun_prop) ?_
    rintro F ⟨X,_,_,k⟩
    change _ = ⟪f, column F e f e⟫_ℂ • F b
    rw [column_sand k, star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
      smul_smul, smul_apply, inner_smul_right, Complex.star_def, inner_conj_symm, k]

lemma Three.anchor {s : Eff (Op H) → Eff (Op H) → Eff (Op H)}
    (h : Three s) (a : Eff (Op H)) (ne : a.val ≠ 0) :
    ∃ e f : H, ∃ z : ℂ, z ≠ 0 ∧ ⟪f, h.L a (rankOne ℂ e e) f⟫_ℂ = z * star z := by
  let r := ‖a.val‖/2
  have n := norm_pos_iff.mpr ne
  have m := (CStarAlgebra.norm_le_one_iff_of_nonneg _ a.property.1).mpr a.property.2
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨p,hp,c,k,X,_,_,w⟩ := h.cut_shape a hr (by unfold r; linarith)
  let F := (mulLeftRight ℂ _ p p).comp (h.L a)
  have eq (b : Op H) : p * h.L a b * p = X*b*star X := w b
  have t := eq 1
  rw [h.unit, mul_one, ← c.eq, mul_assoc, hp.isIdempotentElem.eq] at t
  have nx : X ≠ 0 := by
    intro j
    rw [j, zero_mul] at t
    rw [mul_sub, mul_one, t, sub_zero] at k
    have v := k.trans (smul_le_smul_of_nonneg_left hp.one_sub.le_one hr.le)
    have z := (normBounds a.property.1.isSelfAdjoint hr.le).mpr
      ⟨(neg_nonpos.mpr (smul_nonneg hr.le zero_le_one)).trans a.property.1,v⟩
    unfold r at z
    linarith
  have f (x : H) : p (X x) = X x := by
    have u : (1-p)*X = 0 := by
      apply mul_star_self_eq_zero.mp
      rw [star_mul, hp.one_sub.isSelfAdjoint.star_eq, ← mul_assoc, mul_assoc (1-p),
        ← t, c.eq, ← mul_assoc, hp.one_sub_mul_self, zero_mul, zero_mul]
    have v := DFunLike.congr_fun u x
    rw [sub_mul, one_mul] at v
    exact (sub_eq_zero.mp v).symm
  obtain ⟨e,he⟩ : ∃ e, X e ≠ 0 := by
    by_contra! l
    exact nx (ContinuousLinearMap.ext l)
  refine ⟨e,X e,⟪X e,X e⟫_ℂ,inner_self_ne_zero.mpr he,?_⟩
  have g : ⟪X e, F (rankOne ℂ e e) (X e)⟫_ℂ = ⟪X e,X e⟫_ℂ * star ⟪X e,X e⟫_ℂ := by
    change ⟪X e, column F e (X e) e⟫_ℂ = _
    rw [column_sand w, smul_apply, inner_smul_right, Complex.star_def, inner_conj_symm]
  simp only [F, comp_apply, mulLeftRight_apply, mul_apply_eq_comp, f,
    ← adjoint_inner_left p, ← star_eq_adjoint p, hp.isSelfAdjoint.star_eq] at g
  exact g

/-- For every effect `a` there is a normal `X` with `X X⋆ = a` and `a ∘ b = X b X⋆`, and `X`
commutes with everything that commutes with `a`. Only S1, S2 and S4 are used. -/
theorem shape_three {seq : Eff (Op H) → Eff (Op H) → Eff (Op H)}
    (h : Three seq) : Shape seq := by
  intro a
  by_cases ha : a.val = 0
  · refine ⟨0, inferInstance, by simp [ha], fun c _ => Commute.zero_right c, fun b => ?_⟩
    simpa only [zero_mul] using le_antisymm ((h.le a b).trans_eq ha) (seq a b).property.1
  obtain ⟨e,f,z,nz,d⟩ := h.anchor a ha
  obtain ⟨n,k,w⟩ := column_identity (h.approx a) e f
  let X := z⁻¹ • column (h.L a) e f
  have g (b : Op H) : X*b*star X = h.L a b := by
    unfold X
    rw [star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, w, d,
      star_inv₀, ← mul_inv, inv_smul_smul₀ (mul_ne_zero nz (star_ne_zero.mpr nz))]
  refine ⟨X, IsStarNormal.smul _ _, ?_, fun c hc => (k _ hc).smul_right _,
    fun b => (h.onE _ _).symm.trans (g b.val).symm⟩
  simpa only [mul_one] using (g 1).trans (h.unit a)

variable {seq : Eff (Op H) → Eff (Op H) → Eff (Op H)}

theorem shape : Laws seq → Shape seq := fun h => shape_three (three h)

/-- If `X⋆ X = T⋆ T`, then `X = W T` for some `W`. -/
lemma through_range {X T : Op H} (h : star X * X = star T * T) :
    ∃ W : Op H, W*T = X := by
  let K := T.range.topologicalClosure
  have : CompleteSpace K := T.range.isClosed_topologicalClosure.completeSpace_coe
  let j : H →ₗ[ℂ] K := T.toLinearMap.codRestrict K
    (fun x => T.range.le_topologicalClosure (LinearMap.mem_range_self _ x))
  have dense : DenseRange j := by
    apply Metric.denseRange_iff.mpr
    intro x r hr
    have m : (x : H) ∈ closure (Set.range T) := x.property
    obtain ⟨_,⟨y,rfl⟩,hy⟩ := Metric.mem_closure_iff.mp m r hr
    exact ⟨y,hy⟩
  have b (x : H) : ‖X.toLinearMap x‖ ≤ 1 * ‖j x‖ := by
    rw [one_mul]
    change ‖X x‖ ≤ ‖T x‖
    apply le_of_eq
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
      ← adjoint_inner_right, ← adjoint_inner_right T, ← star_eq_adjoint, ← star_eq_adjoint,
      ← mul_apply_eq_comp, ← mul_apply_eq_comp (star T)]
    rw [h]
  refine ⟨(X.toLinearMap.extendOfNorm j).comp K.orthogonalProjectionOnto, ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  have t : K.orthogonalProjectionOnto (T x) = j x :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (j x)
  rw [mul_apply_eq_comp, comp_apply, t]
  exact LinearMap.extendOfNorm_eq dense ⟨1,b⟩ x

/-- `X` is `√a` times a phase `U`: `U` is unitary on the range of `p` and 0 on the rest, where `p`
is the projection onto the part of the space where `a` isn't 0. -/
theorem partial_phase (h : Three seq) (a : Eff (Op H)) :
    ∃ p U : Op H, IsStarProjection p ∧ a.val*p = a.val ∧
      (∀ b, b*a.val = 0 → b*p = 0) ∧ star U*U = p ∧ U*star U = p ∧
      (∀ c, Commute c a.val → Commute c U) ∧
      ∀ b, (seq a b).val = (sqrt a.val*U)*b.val*star (sqrt a.val*U) := by
  obtain ⟨X,n,e,comm,impl⟩ := shape_three h a
  let T := sqrt a.val
  have ht : IsSelfAdjoint T := (sqrt_nonneg _).isSelfAdjoint
  have sq : T*T = a.val := sqrt_mul_sqrt_self _ a.property.1
  obtain ⟨W,w⟩ := through_range (X := X) (T := T) (by rw [ht.star_eq, sq, n.star_comm_self.eq,e])
  obtain ⟨p,hp,ep,ann,pc⟩ := support a.property.1.isSelfAdjoint
  have tc : Commute T a.val := sqrtComm (.refl _)
  have pt : p*T = T := by
    have u := congrArg star ep
    rw [star_mul, hp.isSelfAdjoint.star_eq, a.property.1.isSelfAdjoint.star_eq] at u
    have t : (1-p)*T = 0 := by
      apply mul_star_self_eq_zero.mp
      rw [star_mul, ht.star_eq, hp.one_sub.isSelfAdjoint.star_eq, ← mul_assoc,
        mul_assoc (1-p), sq, sub_mul, one_mul, u, sub_self, zero_mul]
    rw [sub_mul, one_mul] at t
    exact (sub_eq_zero.mp t).symm
  let U := W*p
  have up : U*p = U := by unfold U; rw [mul_assoc,hp.isIdempotentElem.eq]
  have ut : U*T = X := by unfold U; rw [mul_assoc,pt,w]
  have cancel (B C : Op H) (v : B*T = C*T) : B*p = C*p := by
    have u := ann (B-C) (by rw [← sq, ← mul_assoc, sub_mul, v, sub_self, zero_mul])
    rw [sub_mul] at u
    exact sub_eq_zero.mp u
  have k (c : Op H) (hc : Commute c a.val) : Commute c U := by
    have v := cancel (c*U) (U*c) (by
      rw [mul_assoc, ut, (comm c hc).eq, mul_assoc, ← (sqrtComm hc.symm).eq, ← mul_assoc, ut])
    rwa [mul_assoc, up, mul_assoc, (pc c hc).eq, ← mul_assoc U p c, up] at v
  have ua := k a.val (.refl _)
  have su := ua.star_star
  rw [a.property.1.isSelfAdjoint.star_eq] at su
  have uu : star U*U = p := by
    have z := n.star_comm_self.eq.trans e
    have tu := (k T tc).eq.trans ut
    rw [← tu, star_mul, ht.star_eq, ← mul_assoc, mul_assoc (star U), sq, mul_assoc, ua.eq,
      ← mul_assoc] at z
    have v := ann (star U*U-1) (by rw [sub_mul,z,one_mul,sub_self])
    rw [sub_mul,one_mul,mul_assoc,up] at v
    exact sub_eq_zero.mp v
  refine ⟨p,U,hp,ep,ann,uu,(k (star U) su.symm).eq.symm.trans uu,k, fun b => ?_⟩
  change _ = T*U * _ * star (T*U)
  rw [(k T tc).eq, ut, impl]

end Twist.BH
