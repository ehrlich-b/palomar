/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under the Apache License, Version 2.0, as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NoncommRing
public import OneRule.NoTwist
public import OneRule.FiniteMatrix

/-!
# Every row of a rule is a positive linear map

`Three` keeps the laws S1, S2 and S4 only. For a rule that obeys them, `b ↦ a ∘ b` extends to a
positive bounded linear map `L a` on all operators (`Twist.BH.Three.linear`). No continuity of the
rule is assumed.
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

/-- Each row `b ↦ a ∘ b` is `b ↦ X b X⋆` with a normal `X` such that `X X⋆ = a`, and `X` commutes
with everything that commutes with `a`. -/
def Shape {A : Type u} [CStarAlgebra A] [PartialOrder A]
    (seq : Eff A → Eff A → Eff A) : Prop :=
  ∀ a, ∃ X : A, IsStarNormal X ∧ X * star X = a.val ∧
    (∀ c : A, Commute c a.val → Commute c X) ∧
    ∀ b, (seq a b).val = X * b.val * star X

/-- The laws S1, S2 and S4. -/
structure Three (seq : Eff A → Eff A → Eff A) : Prop where
  S1 : ∀ x y z w, sum y z = some w → sum (seq x y) (seq x z) = some (seq x w)
  S2 : ∀ x, seq one x = x
  S4 : ∀ x y, Compatible seq x y → Compatible seq x (compl y) ∧
    ∀ z, seq x (seq y z) = seq (seq x y) z

lemma three (h : Laws seq) : Three seq := ⟨h.S1, h.S2, h.S4⟩

section
open OrderEffects
variable {V : Type u} [OrderUnitSpace V]
-- Of the laws only S1 is used here.
theorem exists_pos_sub (x : V) : ∃ u v : V, 0 ≤ u ∧ 0 ≤ v ∧ x = u - v := by
  obtain ⟨r, hr, h⟩ := OrderUnitSpace.archimedean (-x)
  have hv := OrderUnitSpace.smul_nonneg' hr (OrderUnitSpace.ousUnit_nonneg (V := V))
  have hu := OrderUnitSpace.add_le_add_left _ _ h x
  rw [add_neg_cancel] at hu
  exact ⟨_, _, hu, hv, by abel⟩

/-- A map on effects that is additive where the sum is an effect extends to an additive map on the
whole space. -/
theorem additive_extension (f : V → V)
    (pos : ∀ x, orderEffect x → orderEffect (f x))
    (add : ∀ u v, orderEffect u → orderEffect v → orderEffect (u+v) → f (u+v) = f u + f v) :
    ∃ T : V →+ V, (∀ b, orderEffect b → T b = f b) ∧ (∀ b, 0 ≤ b → 0 ≤ T b) := by
  classical
  let e : V := orderUnit V
  let E : V → Prop := orderEffect
  have addEffect {u v : V} (hu : E u) (hv : E v) (hs : E (u + v)) :
      f (u + v) = f u + f v := add u v hu hv hs
  have fpos {x : V} (hx : E x) : 0 ≤ f x := (pos x hx).1
  have hz : E 0 := OrderUnitSpace.isEffect_zero
  have fzero : f 0 = 0 := by
    have h := addEffect hz hz (by simpa only [add_zero] using hz)
    rw [add_zero] at h
    exact add_left_cancel (show f 0 + f 0 = f 0 + 0 by simpa only [add_zero] using h.symm)
  have natEffect (n : ℕ) {x : V} (hx : 0 ≤ x) :
      E (n • x) → f (n • x) = n • f x := by
    induction n with
    | zero => intro _; simpa using fzero
    | succ n ih =>
      rw [succ_nsmul, succ_nsmul]
      intro h
      have hnp : 0 ≤ n • x := by
        rw [← Nat.cast_smul_eq_nsmul ℝ]
        exact OrderUnitSpace.smul_nonneg' (by positivity) hx
      have hn : E (n • x) :=
        ⟨hnp, (OrderUnitSpace.le_add_of_nonneg_right hx).trans h.2⟩
      have hxe : E x :=
        ⟨hx, (by
          apply le_trans (OrderUnitSpace.le_add_of_nonneg_right hnp)
          rw [add_comm]
          exact h.2)⟩
      rw [addEffect hn hxe h, ih hn]
  have scale {x : V} (hx : 0 ≤ x) : ∃ n : ℕ, 0 < n ∧ E ((n : ℝ)⁻¹ • x) := by
    obtain ⟨r, hr, hb⟩ := OrderUnitSpace.archimedean x
    obtain ⟨n, hn⟩ := exists_nat_gt r
    have hnp : 0 < (n : ℝ) := hr.trans_lt hn
    have hne : (n : ℝ) ≠ 0 := hnp.ne'
    have hle : x ≤ (n : ℝ) • e := hb.trans
      (OrderUnitSpace.smul_le_smul_of_le_of_nonneg hn.le OrderUnitSpace.ousUnit_nonneg)
    refine ⟨n, by exact_mod_cast hnp, OrderUnitSpace.smul_nonneg' (by positivity) hx, ?_⟩
    have h := OrderUnitSpace.smul_nonneg_mono ((n : ℝ)⁻¹) (by positivity) hle
    rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at h
  have common (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (x : V) :
      m • (((n : ℝ) * m)⁻¹ • x) = (n : ℝ)⁻¹ • x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    field_simp [show (n : ℝ) ≠ 0 by positivity, show (m : ℝ) ≠ 0 by positivity]
  have independent {x : V} (hx : 0 ≤ x) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
      (hne : E ((n : ℝ)⁻¹ • x)) (hme : E ((m : ℝ)⁻¹ • x)) :
      n • f ((n : ℝ)⁻¹ • x) = m • f ((m : ℝ)⁻¹ • x) := by
    let y := ((n : ℝ) * m)⁻¹ • x
    have hy : 0 ≤ y := OrderUnitSpace.smul_nonneg' (by positivity) hx
    have h₁ : m • y = (n : ℝ)⁻¹ • x := common n m hn hm x
    have h₂ : n • y = (m : ℝ)⁻¹ • x := by
      simpa only [mul_comm (m : ℝ) (n : ℝ)] using common m n hm hn x
    have hme' : E (m • y) := h₁ ▸ hne
    have hne' : E (n • y) := h₂ ▸ hme
    rw [← h₁, ← h₂, natEffect m hy hme', natEffect n hy hne',
      smul_smul, smul_smul, Nat.mul_comm]
  let g : (x : V) → 0 ≤ x → V := fun x hx => (scale hx).choose •
    f (((scale hx).choose : ℝ)⁻¹ • x)
  have g_eq {x : V} (hx : 0 ≤ x) (n : ℕ) (hn : 0 < n)
      (he : E ((n : ℝ)⁻¹ • x)) : g x hx = n • f ((n : ℝ)⁻¹ • x) :=
    independent hx (scale hx).choose_spec.1 hn (scale hx).choose_spec.2 he
  have gpos {x : V} (hx : 0 ≤ x) : 0 ≤ g x hx := by
    dsimp [g]
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact OrderUnitSpace.smul_nonneg' (by positivity) (fpos (scale hx).choose_spec.2)
  have g_add {x y : V} (hx : 0 ≤ x) (hy : 0 ≤ y) :
      g (x + y) (OrderUnitSpace.add_nonneg hx hy) = g x hx + g y hy := by
    obtain ⟨n, hn, he⟩ := scale (OrderUnitSpace.add_nonneg hx hy)
    let c : ℝ := (n : ℝ)⁻¹
    have hc : 0 ≤ c := by dsimp [c]; positivity
    have hcx : 0 ≤ c • x := OrderUnitSpace.smul_nonneg' hc hx
    have hcy : 0 ≤ c • y := OrderUnitSpace.smul_nonneg' hc hy
    have he' : E (c • x + c • y) := by rwa [← smul_add]
    have hex : E (c • x) := ⟨hcx, (OrderUnitSpace.le_add_of_nonneg_right hcy).trans he'.2⟩
    have hey : E (c • y) := ⟨hcy, (by
      apply le_trans (OrderUnitSpace.le_add_of_nonneg_right hcx)
      rw [add_comm]
      exact he'.2)⟩
    rw [g_eq (OrderUnitSpace.add_nonneg hx hy) n hn he, g_eq hx n hn hex, g_eq hy n hn hey,
      smul_add, addEffect hex hey he', nsmul_add]
  have gzero : g 0 le_rfl = 0 := by
    rw [g_eq le_rfl 1 Nat.zero_lt_one (by simpa using hz)]
    simp [fzero]
  let decomp (x : V) := exists_pos_sub x
  let F (x : V) := g (decomp x).choose (decomp x).choose_spec.choose_spec.1 -
    g (decomp x).choose_spec.choose (decomp x).choose_spec.choose_spec.2.1
  have rep {x u v : V} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : x = u - v) :
      F x = g u hu - g v hv := by
    dsimp only [F]
    have hu'' := (decomp x).choose_spec.choose_spec.1
    have hv'' := (decomp x).choose_spec.choose_spec.2.1
    have h' : x = (decomp x).choose - (decomp x).choose_spec.choose :=
      (decomp x).choose_spec.choose_spec.2.2
    have ht : (decomp x).choose + v = u + (decomp x).choose_spec.choose :=
      sub_eq_sub_iff_add_eq_add.mp (h'.symm.trans h)
    have heq : g ((decomp x).choose + v) (OrderUnitSpace.add_nonneg hu'' hv) =
        g (u + (decomp x).choose_spec.choose) (OrderUnitSpace.add_nonneg hu hv'') := by
      generalize_proofs
      congr 1
    rw [g_add hu'' hv, g_add hu hv''] at heq
    exact sub_eq_sub_iff_add_eq_add.mpr heq
  let T : V →+ V :=
    { toFun := F
      map_zero' := by rw [rep le_rfl le_rfl (sub_zero (0 : V)).symm, sub_self]
      map_add' := by
        intro x y
        obtain ⟨u, v, hu, hv, h⟩ := decomp x
        obtain ⟨s, t, hs, ht, k⟩ := decomp y
        change F (x + y) = F x + F y
        have hsum : x + y = (u + s) - (v + t) := by rw [h, k]; abel
        rw [rep hu hv h, rep hs ht k,
          rep (OrderUnitSpace.add_nonneg hu hs) (OrderUnitSpace.add_nonneg hv ht) hsum,
          g_add hu hs, g_add hv ht]
        abel }
  have T_pos {x : V} (hx : 0 ≤ x) : T x = g x hx := by
    change F x = _
    rw [rep hx le_rfl (sub_zero x).symm, gzero, sub_zero]
  refine ⟨T, ?_, fun x hx => by rw [T_pos hx]; exact gpos hx⟩
  intro b hb
  rw [T_pos hb.1, g_eq hb.1 1 Nat.zero_lt_one (by simpa using hb)]
  simp

/-- If the norm is the one given by the order, the additive extension is real-linear. -/
theorem real_extension (hnorm : OrderNorm V) (f : V → V)
    (pos : ∀ x, orderEffect x → orderEffect (f x))
    (add : ∀ u v, orderEffect u → orderEffect v → orderEffect (u+v) → f (u+v) = f u + f v) :
    ∃ L : V →ₗ[ℝ] V, (∀ b, orderEffect b → L b = f b) ∧ (∀ x, 0 ≤ x → 0 ≤ L x) := by
  obtain ⟨T, hT, hpos⟩ := additive_extension f pos add
  have mono : Monotone T := by
    intro x y h
    apply OrderUnitSpace.le_of_sub_nonneg
    rw [← map_sub]
    exact hpos _ (OrderUnitSpace.sub_nonneg_of_le h)
  have hu : T (orderUnit V) ≤ orderUnit V := by
    rw [hT _ OrderUnitSpace.isEffect_unit]
    exact (pos _ OrderUnitSpace.isEffect_unit).2
  have hball (x : V) : ‖x‖ ≤ 1 ↔ -(orderUnit V) ≤ x ∧ x ≤ orderUnit V := by
    simpa only [one_smul] using hnorm x 1 zero_le_one
  have hc : Continuous T := by
    apply T.continuous_of_isBounded_nhds_zero (Metric.ball_mem_nhds 0 zero_lt_one)
    apply Bornology.IsBounded.subset (Metric.isBounded_closedBall (x := (0 : V)) (r := 1))
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_ball, dist_zero_right] at hx
    rw [Metric.mem_closedBall, dist_zero_right, hball]
    obtain ⟨hl, hr⟩ := (hball x).mp hx.le
    refine ⟨(OrderUnitSpace.neg_le_neg hu).trans ?_, (mono hr).trans hu⟩
    rw [← map_neg]
    exact mono hl
  refine ⟨{ toFun := T, map_add' := T.map_add, map_smul' := map_real_smul T hc }, hT, hpos⟩
end

def cx (T : selfAdjoint A →ₗ[ℝ] selfAdjoint A) : A →ₗ[ℂ] A where
  toFun x := (T (ℜ x) : A) + Complex.I • (T (ℑ x) : A)
  map_add' := by intros; simp [map_add, smul_add]; abel
  map_smul' z x := by
    rw [RingHom.id_apply, ← Complex.re_add_im z, add_smul, add_smul, mul_smul, mul_smul,
      Complex.coe_smul, Complex.coe_smul, Complex.coe_smul, Complex.coe_smul]
    simp only [map_add, map_smul, realPart_I_smul, imaginaryPart_I_smul, map_neg,
      AddSubgroup.coe_add, AddSubgroup.coe_neg, selfAdjoint.val_smul, smul_add,
      smul_neg, smul_smul, Complex.I_mul_I, neg_smul, one_smul]
    module

omit [PartialOrder A] [StarOrderedRing A] in
lemma cx_sa (T : selfAdjoint A →ₗ[ℝ] selfAdjoint A) (x : selfAdjoint A) :
    cx T x = (T x : A) := by
  have e : ℜ (x : A) = x := by
    apply Subtype.ext
    simpa only [(show IsSelfAdjoint (x : A) from x.property).imaginaryPart,
      AddSubgroup.coe_zero, smul_zero, add_zero] using realPart_add_I_smul_imaginaryPart (x : A)
  simp [cx, e, (show IsSelfAdjoint (x : A) from x.property).imaginaryPart]

namespace Three
variable (h : Three seq)
include h

open OrderEffects in
/-- For each `a` the map `b ↦ a ∘ b` extends to a positive bounded linear map. -/
theorem linear (a : Eff A) :
    ∃ L : A →L[ℂ] A, (∀ x, 0 ≤ x → 0 ≤ L x) ∧ ∀ b : Eff A, L b.val = (seq a b).val := by
  classical
  let f (x : selfAdjoint A) := if hx : orderEffect x then sa (seq a ⟨x, hx.1, hx.2⟩) else 0
  have pos (x) (hx : orderEffect x) : orderEffect (f x) := by
    rw [show f x = _ from dite_eq_left hx]
    exact sa_eff _
  have add (x y) (hx : orderEffect x) (hy : orderEffect y) (hz : orderEffect (x+y)) :
      f (x+y) = f x + f y := by
    simp only [f, dite_eq_left hz, dite_eq_left hx, dite_eq_left hy]
    exact ((sa_sum _ _ _).mp (h.S1 a _ _ _ (sum_eq.mpr rfl))).symm
  obtain ⟨T, ht, hp⟩ := real_extension saNorm f pos add
  have p (x : A) (hx : 0 ≤ x) : 0 ≤ cx T x := by
    let y : selfAdjoint A := ⟨x, hx.isSelfAdjoint⟩
    change 0 ≤ cx T y
    rw [cx_sa]
    exact hp y hx
  let g := PositiveLinearMap.mk₀ (cx T) p
  refine ⟨⟨cx T, show Continuous g from map_continuous g⟩, p, fun b => ?_⟩
  change cx T (sa b) = _
  rw [cx_sa, ht _ (sa_eff b)]
  simp only [f, dite_eq_left (sa_eff b)]
  rfl

/-- The linear map that extends `b ↦ a ∘ b`. -/
def L (a : Eff A) := (h.linear a).choose

lemma pos (a : Eff A) {x : A} (hx : 0 ≤ x) : 0 ≤ h.L a x := (h.linear a).choose_spec.1 _ hx

lemma mono (a : Eff A) : Monotone (h.L a) := by
  intro x y hxy
  simpa only [map_sub, sub_nonneg] using h.pos a (sub_nonneg.mpr hxy)

lemma onE (a b : Eff A) : h.L a b.val = (seq a b).val := (h.linear a).choose_spec.2 b

lemma atZero (a : Eff A) : seq a zero = zero := by
  apply Subtype.ext
  rw [← h.onE]
  exact map_zero _

lemma atOne (a : Eff A) : seq a one = a := by
  have c := (h.S4 one one rfl).1
  have e : compl (one : Eff A) = zero := Subtype.ext (sub_self _)
  rw [e] at c
  have d : seq zero a = zero := by
    apply Subtype.ext
    apply le_antisymm _ (seq zero a).property.1
    rw [← h.onE]
    exact (h.mono zero a.property.2).trans_eq
      ((h.onE zero one).trans (congrArg Subtype.val ((Eq.symm c).trans (h.atZero _))))
  have f := (h.S4 a zero ((h.atZero _).trans d.symm)).1
  rw [show compl (zero : Eff A) = one from Subtype.ext (sub_zero _)] at f
  exact Eq.trans f (h.S2 a)

lemma unit (a : Eff A) : h.L a 1 = a.val :=
  (h.onE a one).trans (congrArg Subtype.val (h.atOne a))

lemma le (a b : Eff A) : (seq a b).val ≤ a.val :=
  (h.onE a b).symm.trans_le ((h.mono a b.property.2).trans_eq (h.unit a))

lemma flip (a b : Eff A) : (seq a (compl b)).val = a.val - (seq a b).val := by
  rw [← h.onE, ← h.onE]
  change h.L a (1 - b.val) = _
  rw [map_sub, h.unit]

omit h in
lemma extE {F G : A →L[ℂ] A} (e : ∀ a : Eff A, F a.val = G a.val) (x : A) :
    F x = G x := by
  have k (c : A) (hc : 0 ≤ c) : F c = G c := by
    by_cases he : c = 0
    · simp [he]
    have hp := norm_pos_iff.mpr he
    have hu : ‖‖c‖⁻¹ • c‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
    have hk := smul_nonneg (inv_nonneg.mpr hp.le) hc
    have eq := e ⟨_, hk, (CStarAlgebra.norm_le_one_iff_of_nonneg _ hk).mp hu⟩
    simpa only [map_smul_of_tower, (smul_right_injective A (inv_ne_zero hp.ne')).eq_iff] using eq
  obtain ⟨y, hy, _, ey⟩ := CStarAlgebra.exists_sum_four_nonneg x
  conv_lhs => rw [ey]
  conv_rhs => rw [ey]
  simp only [map_sum, map_smul, k _ (hy _)]

lemma comp {a b : Eff A} (c : Compatible seq a b) (x : A) :
    h.L a (h.L b x) = h.L (seq a b) x := by
  refine extE (F := (h.L a).comp (h.L b)) (G := h.L (seq a b)) ?_ x
  intro y
  rw [comp_apply, h.onE, h.onE, h.onE, (h.S4 a b c).2]

lemma swap {a b : Eff A} (c : Compatible seq a b) (x : A) :
    h.L a (h.L b x) = h.L b (h.L a x) := by
  rw [h.comp c, h.comp (a := b) (b := a) (Eq.symm c), show seq a b = seq b a from c]

end Three
end Twist.BH
