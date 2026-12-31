/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import SequentialJordan.Geometry.TwoSharps

/-!
# Order unit spaces with two levels

An *edge* is an effect `p` with `‖p‖ = ‖1 - p‖ = 1`. In a `Geometry` every edge can be stretched by an
automorphism that fixes its complement, and some state gives it the value 1.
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
/- A point needs only its order norm, the closed cone and binary scalings.
   In particular it is never equipped with a sequential product. -/
structure Model (V : Type uOct) [OrderUnitSpace V] : Prop where
  order_norm : OrderNorm V
  cone_closed : IsClosed {x : V | 0 ≤ x}
  nz : orderUnit V ≠ 0

namespace Model
variable (D : Model V)
include D
lemma le_norm (x : V) : x ≤ ‖x‖ • U := ((D.order_norm x _ (norm_nonneg x)).mp le_rfl).2
lemma norm_le (hx : 0 ≤ x) (ht : 0 ≤ t) (h : x ≤ t • U) : ‖x‖ ≤ t :=
  (D.order_norm x t ht).mpr ⟨(neg_nonpos.mpr (smul_nonneg ht OrderUnitSpace.ousUnit_nonneg)).trans hx,h⟩
lemma nmono (hx : 0 ≤ x) (h : x ≤ y) : ‖x‖ ≤ ‖y‖ :=
  D.norm_le hx (norm_nonneg y) (h.trans (D.le_norm y))
lemma nle (hx : E x) : ‖x‖ ≤ 1 := D.norm_le hx.1 zero_le_one (by rw [one_smul]; exact hx.2)
lemma ucmp : s • U ≤ t • U ↔ s ≤ t :=
  scalar_le OrderUnitSpace.ousUnit_nonneg D.nz
lemma upper (x : V) (s : ℝ) : x ≤ s • U ↔ M x ≤ s := by
  have n := neg_le_iff_add_nonneg.mp ((D.order_norm x ‖x‖ (norm_nonneg _)).mp le_rfl).1
  have n' : 0 ≤ x + ‖x‖ • U := by simpa [add_comm] using n
  rw [← add_le_add_iff_right (‖x‖ • U), ← add_smul, M, sub_le_iff_le_add]
  refine ⟨fun h => D.norm_le n' ?_ h, fun h => (D.le_norm _).trans (D.ucmp.mpr h)⟩
  exact D.ucmp.mp ((zero_smul ℝ U).trans_le (n'.trans h))

lemma lower (x : V) (s : ℝ) : s • U ≤ x ↔ s ≤ m x := by
  rw [m,le_neg,← D.upper,neg_smul,neg_le_neg_iff]

lemma lo (x : V) : m x • U ≤ x := (D.lower _ _).mpr le_rfl
lemma hi (x : V) : x ≤ M x • U := (D.upper _ _).mpr le_rfl
lemma gap (x : V) : m x ≤ M x := D.ucmp.mp ((D.lo x).trans (D.hi x))
lemma posM (hx : 0 ≤ x) : M x = ‖x‖ := by
  have h : 0 ≤ M x := D.ucmp.mp ((zero_smul ℝ U).trans_le (hx.trans (D.hi x)))
  exact le_antisymm ((D.upper _ _).mp (D.le_norm x)) (D.norm_le hx h (D.hi x))

lemma unorm : ‖U‖ = 1 := le_antisymm (D.nle OrderUnitSpace.isEffect_unit)
  (D.ucmp.mp (by rw [one_smul]; exact D.le_norm U))
lemma near (h : ‖x-y‖ ≤ s) : y-s • U ≤ x ∧ x ≤ y+s • U := by
  obtain ⟨u,v⟩ := (D.order_norm _ s ((norm_nonneg _).trans h)).mp h
  exact ⟨by rw [sub_eq_add_neg,add_comm]; exact le_sub_iff_add_le.mp u,
    sub_le_iff_le_add'.mp v⟩

end Model
structure Edge (p : V) : Prop where
  eff : E p
  norm : ‖p‖ = 1
  opp : ‖U-p‖ = 1

lemma Edge.co (hp : Edge p) : Edge (U-p) :=
  ⟨Support.compl hp.eff,hp.opp,by rw [sub_sub_cancel,hp.norm]⟩
lemma Edge.nz (hp : Edge p) : p ≠ 0 := norm_pos_iff.mp (hp.norm.symm ▸ zero_lt_one : 0 < ‖p‖)
lemma Edge.ray (hp : Edge p) (D : Model V) : Ray p := by
  refine ⟨hp.eff.1,hp.nz,?_⟩
  rintro ⟨s,hs,h⟩
  have u := sub_le_sub_left h U
  rw [show U-s • U = (1-s) • U by rw [sub_smul,one_smul]] at u
  have k := D.ucmp.mp (show s • U ≤ 1 • U by rw [one_smul]; exact h.trans hp.eff.2)
  linarith [D.norm_le hp.co.eff.1 (sub_nonneg.mpr k) u,hp.opp]

structure Geometry (V : Type uOct) [OrderUnitSpace V] : Prop extends Model V where
  axis : ∀ {p : V} {s : ℝ}, Edge p → 1 ≤ s →
    ∃ F : Iso V, F.f p = s • p ∧ F.f (orderUnit V-p) = orderUnit V-p
  compress : ∀ {p : V}, Edge p → ∃ f, St f ∧ f p = 1

namespace Point
variable (K : Point S)
lemma nzU : K.π U ≠ 0 := by
  intro h
  obtain ⟨z,hz,i⟩ := (K.cuts.and (K.zeroSharp S.compression_base.one h)).exists
  exact hz.2 ((S.unit hz.1.1.1).symm.trans i)
lemma model : Model K.Q := by
  refine ⟨K.onorm,?_,K.nzU⟩
  apply isClosed_of_closure_subset
  intro a ha
  obtain ⟨x,rfl⟩ := K.onto a
  change 0 ≤ K.π x
  rw [← map_zero K.π]
  apply K.relIff.mpr
  intro ε he
  obtain ⟨b,hb,i⟩ := Metric.mem_closure_iff.mp ha (ε/2) (half_pos he)
  rw [dist_eq_norm] at i
  have k := (K.onorm _ _ (half_pos he).le).mp i.le
  have l : K.π 0 ≤ K.π (x+(ε/2) • U) := by
    rw [map_zero,map_add,map_smul,K.unit]
    exact (show 0 ≤ b from hb).trans (by rw [← sub_le_iff_le_add]; rw [sub_le_comm]; simpa only [neg_sub] using neg_le.mp k.1)
  filter_upwards [K.cuts,K.loc l (half_pos he)] with z hz m
  rwa [map_add,map_smul,S.unit hz.1.1.1,add_assoc,← add_smul,add_halves] at m

lemma edge (hp : S.Selected p) : Edge (K.π p) := by
  refine ⟨⟨K.pos hp.1.1.1,K.mono hp.1.1.2⟩,K.normOne hp.1 (K.survives hp),?_⟩
  rw [← K.unit,← map_sub]
  exact K.normOne hp.co.1 (K.survives hp.co)

lemma corner (H : Law S) (hp : S.Sharp p) (thin : K.Thin p) (ha : E a) (ap : a ≤ p) :
    K.π a = ‖K.π a‖ • K.π p := by
  obtain ⟨A,mono,i⟩ := K.liftMap (S.L p) (S.mono hp.1) (fun _ hz => hz.commute hp.1)
  have up := mono (K.model.le_norm (K.π a))
  rw [i,(S.fixes hp ha ap).1,map_smul,← K.unit,i,S.unit hp.1] at up
  apply le_antisymm up
  by_cases n : K.π a = 0
  · rw [n,norm_zero,zero_smul]
  have l := norm_pos_iff.mpr n
  have cl : IsClosed {s : ℝ | s • K.π p ≤ K.π a} :=
    (show IsClosed {y : K.Q | 0 ≤ y} from K.model.cone_closed).preimage
      (show Continuous (fun s : ℝ => K.π a - s • K.π p) by fun_prop) |>
      fun h => by simpa only [Set.preimage_ofPred_eq,sub_nonneg] using h
  change ‖K.π a‖ ∈ {s : ℝ | s • K.π p ≤ K.π a}
  rw [← cl.closure_eq]
  apply closure_mono (s := Set.Ioo 0 ‖K.π a‖) _ (by rw [closure_Ioo l.ne]; exact ⟨l.le,le_rfl⟩)
  rintro t ⟨ht,m⟩
  obtain ⟨d,hd,hn,dp,j⟩ := K.high H ha hp ap ht m
  have k := (thin d hd (K.le dp)).resolve_left fun v =>
    hn (le_antisymm (v.pi.trans_eq (map_zero _)) (K.pos hd.1.1))
  exact (smul_le_smul_of_nonneg_left k.pi ht.le).trans ((map_smul K.π t d).symm.trans_le (K.mono j))
end Point
end InfiniteReduction
end
