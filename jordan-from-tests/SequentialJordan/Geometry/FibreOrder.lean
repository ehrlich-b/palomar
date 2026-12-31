/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import SequentialJordan.Geometry.Fibre

/-!
# The order on the quotient

The quotient at a point is an order unit space with its order unit norm.
-/

@[expose] public section

universe uOct
noncomputable section
open Filter Topology Sequential Sequential.Reconstruction
namespace InfiniteReduction
attribute [local instance] ordered scaled
variable {V : Type uOct} [OrderUnitSpace V] {S : Base V}
local notation "U" => orderUnit V
local notation "E" => orderEffect
open Base
variable {a b c d x y z p q e f w : V} {r s t : ℝ}
namespace Point
variable (K : Point S)
lemma trim (h : K.near z) (x : V) : K.π (S.L z x) = K.π x := K.cutId h.1 (K.below h) x
lemma upperNorm (x : V) (h : K.near z) : ‖K.π x‖ ≤ ‖S.L z x‖ :=
  (congrArg norm (K.trim h x)).symm.trans_le (K.qnorm _)
lemma normOne (hp : S.Sharp p) (hn : K.π p ≠ 0) : ‖K.π p‖ = 1 := by
  apply le_antisymm ((K.qnorm p).trans (S.nle hp.1))
  by_contra! h
  obtain ⟨w,hw,i⟩ := (K.nearby.and (K.almost p h)).exists
  have k : S.L w p ≠ 0 := fun e => hn (by rw [← K.trim hw p,e,map_zero])
  exact i.ne (S.nsharp (hw.1.cut hp) k)
lemma survives (hp : S.Selected p) : K.π p ≠ 0 := by
  intro h
  obtain ⟨w,hw,i⟩ := (K.cuts.and (K.almost p (by rw [h,norm_zero]; exact zero_lt_one))).exists
  exact i.ne (S.nsharp (hw.1.cut hp.1) (hp.full hw.1 hw.2))

def rel (x y : K.Q) := ∀ ε : ℝ, 0 < ε →
  ∃ a : V, 0 ≤ a ∧ K.π a = y-x+ε • K.π U
lemma liftRel (h : ∀ᶠ z in K.F, S.L z x ≤ S.L z y) : K.rel (K.π x) (K.π y) := by
  obtain ⟨w,hw,i⟩ := (K.nearby.and h).exists
  exact fun ε he => ⟨S.L w y-S.L w x+ε • U,
    add_nonneg (sub_nonneg.mpr i) (smul_nonneg he.le OrderUnitSpace.ousUnit_nonneg),
    by rw [map_add,map_sub,map_smul,K.trim hw,K.trim hw]⟩

lemma relIff : K.rel (K.π x) (K.π y) ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ z in K.F, S.L z x ≤ S.L z y + ε • z := by
  constructor
  · intro h ε he
    obtain ⟨a,ha,i⟩ := h (ε/2) (half_pos he)
    have l : K.π (a-(y-x+(ε/2) • U)) = 0 := by rw [map_sub,map_add,map_sub,map_smul,i,sub_self]
    filter_upwards [K.cuts,(K.small _).mp ((K.vanish _).mp l) _ (half_pos he)] with z hz k
    have m := ((S.order_norm _ _ (half_pos he).le).mp k.le).2
    have n := S.mono hz.1.1.1 m
    rw [S.nest hz.1.1 hz.1.1 le_rfl,map_sub,map_add,map_sub,map_smul,S.unit hz.1.1.1] at n
    have v := (sub_le_iff_le_add.mp n)
    have b := (S.pos hz.1.1.1 ha).trans v
    rw [show ε • z = (ε/2) • z + (ε/2) • z by rw [← add_smul,add_halves]]
    exact sub_nonneg.mp (by convert b using 1; abel)
  intro h ε he
  obtain ⟨z,hz,i⟩ := (K.nearby.and (h ε he)).exists
  refine ⟨S.L z (y-x+ε • U),?_,by rw [K.trim hz,map_add,map_sub,map_smul]⟩
  rw [map_add,map_sub,map_smul,S.unit hz.1.1.1,sub_add_eq_add_sub]
  exact sub_nonneg.mpr i

instance po : PartialOrder K.Q where
  le := K.rel
  le_refl x ε he := ⟨ε • U,smul_nonneg he.le OrderUnitSpace.ousUnit_nonneg,
    by rw [sub_self,zero_add,map_smul]⟩
  le_trans x y z h i ε he := by
    obtain ⟨a,ha,l⟩ := h _ (half_pos he)
    obtain ⟨b,hb,r⟩ := i _ (half_pos he)
    exact ⟨_,add_nonneg ha hb,by rw [map_add,l,r]; module⟩
  le_antisymm x y h i := by
    obtain ⟨a,rfl⟩ := K.onto x
    obtain ⟨b,rfl⟩ := K.onto y
    rw [← sub_eq_zero,← map_sub,K.vanish,K.small]
    intro ε he
    filter_upwards [K.cuts,K.relIff.mp h _ (half_pos he),K.relIff.mp i _ (half_pos he)] with z hz l r
    have v := smul_le_smul_of_nonneg_left hz.1.1.1.2 (half_pos he).le
    rw [map_sub]
    apply lt_of_le_of_lt ((S.order_norm _ _ (half_pos he).le).mpr ?_) (half_lt_self he)
    exact ⟨neg_le.mpr (by rw [neg_sub]; exact (sub_le_iff_le_add'.mpr r).trans v),
      (sub_le_iff_le_add'.mpr l).trans v⟩

lemma mono : Monotone K.π := fun _ _ h =>
  K.liftRel (K.cuts.mono fun _ i => S.mono i.1.1.1 h)

instance space : OrderUnitSpace K.Q where
  toPartialOrder := K.po
  ousUnit := K.π U
  ousUnit_nonneg := by simpa only [map_zero] using K.mono OrderUnitSpace.ousUnit_nonneg
  add_le_add_left a b h c := by
    change K.rel a b at h
    intro ε he
    simpa only [add_sub_add_left_eq_sub] using h ε he
  smul_nonneg_mono r hr a b h := by
    rcases hr.eq_or_lt with i|i
    · rw [← i,zero_smul,zero_smul]
    change K.rel a b at h
    intro ε he
    obtain ⟨v,hv,l⟩ := h _ (div_pos he i)
    exact ⟨_,smul_nonneg hr hv,by rw [map_smul,l,smul_add,smul_sub,smul_smul,mul_div_cancel₀ _ i.ne']⟩
  archimedean x := by
    obtain ⟨v,rfl⟩ := K.onto x
    exact ⟨_,norm_nonneg v,by simpa only [map_smul] using K.mono (S.le_norm v)⟩

lemma unit : K.π U = orderUnit K.Q := rfl
lemma pos (hx : 0 ≤ x) : 0 ≤ K.π x := by simpa only [map_zero] using K.mono hx
lemma loc (h : K.π x ≤ K.π y) (ht : 0 < t) :
    ∀ᶠ z in K.F, S.L z x ≤ S.L z y + t • z := K.relIff.mp h t ht

lemma onorm : OrderNorm K.Q := by
  intro a r hr
  obtain ⟨x,rfl⟩ := K.onto a
  rw [← K.unit,← map_smul,← map_neg]
  constructor
  · intro h
    have v (ε : ℝ) (he : 0 < ε) :
        ∀ᶠ z in K.F, S.L z (-(r • U)) ≤ S.L z x + ε • z ∧
          S.L z x ≤ S.L z (r • U) + ε • z := by
      filter_upwards [K.cuts,K.almost x (h.trans_lt (lt_add_of_pos_right r he))] with z hz l
      obtain ⟨i,j⟩ := (S.order_norm _ (r+ε) (by linarith)).mp l.le
      have u := S.mono hz.1.1.1 i
      have w := S.mono hz.1.1.1 j
      rw [map_neg,map_smul,S.unit hz.1.1.1,S.nest hz.1.1 hz.1.1 le_rfl,add_smul,neg_add] at u
      rw [map_smul,S.unit hz.1.1.1,S.nest hz.1.1 hz.1.1 le_rfl,add_smul] at w
      rw [map_neg,map_smul,S.unit hz.1.1.1]
      exact ⟨sub_le_iff_le_add.mp (by simpa only [sub_eq_add_neg,add_comm] using u),w⟩
    exact ⟨K.relIff.mpr fun ε he => (v ε he).mono fun _ i => i.1,
      K.relIff.mpr fun ε he => (v ε he).mono fun _ i => i.2⟩
  rintro ⟨a,b⟩
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨z,hz,l,j⟩ := (K.nearby.and ((K.loc a he).and (K.loc b he))).exists
  rw [map_neg,map_smul,S.unit hz.1.1.1] at l
  rw [map_smul,S.unit hz.1.1.1,← add_smul] at j
  have d := smul_le_smul_of_nonneg_left hz.1.1.1.2 (add_nonneg hr he.le)
  apply (K.upperNorm x hz).trans
  refine (S.order_norm _ _ (add_nonneg hr he.le)).mpr ⟨(neg_le_neg d).trans ?_,j.trans d⟩
  rw [add_smul,neg_add,← sub_eq_add_neg]
  exact sub_le_iff_le_add.mpr l
end Point
end InfiniteReduction
end
