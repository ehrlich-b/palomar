/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import SequentialJordan.Geometry.PointGap

/-!
# Properties that hold near a point

What fails at a point fails for a central piece around it.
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
namespace Base.Central
lemma disjoint (hz : S.Central z) (hw : S.Central w) (he : S.Selected e)
    (h : S.L w (S.L z e) = 0) : w ≤ U-z := by
  have k := S.comp hw.1.1 hz.1.1 (Eq.symm (hw.comm hz.1.1)) e
  have a : S.L w z = 0 := by_contra fun n => he.full (hw.meet hz) n (k.symm.trans h)
  exact le_sub_comm.mp (S.compression_base.kernel hw.1 hz.1.1 a)
end Base.Central

namespace Law
variable (H : Law S)
include H
lemma missingOne (he : S.Selected e) (ha : E a) (l : a ≤ e) :
    ∃ z, S.Central z ∧ S.L z a = 0 ∧ ∀ w, S.Central w → S.L w a = 0 → w ≤ z := by
  obtain ⟨d,hd,ad,_,minim,_⟩ := S.supportSplit H.sc H.cc ha OrderUnitSpace.isEffect_zero (map_zero _)
  obtain ⟨v,⟨hv,i⟩,_⟩ := he.2.1 _ hd (minim e he.1 l)
  refine ⟨_,hv.co,S.orth hv.co.1 ha (by rw [sub_sub_cancel]; exact ad.trans (i.symm.trans_le (S.left hv.1.1 he.1.1))),fun w hw k => ?_⟩
  exact hv.disjoint hw he (by rw [i]; exact S.orth hw.1 hd.1 (minim _ hw.co.1 (S.compression_base.kernel hw.1 ha k)))

lemma missing (he : S.Selected e) (ha : E a) :
    ∃ z, S.Central z ∧ S.L z a = 0 ∧ ∀ w, S.Central w → S.L w a = 0 → w ≤ z := by
  obtain ⟨p,hp,u,i⟩ := H.missingOne he (S.EL he.1.1 ha) (S.left he.1.1 ha)
  obtain ⟨q,hq,v,j⟩ := H.missingOne he.co (S.EL he.co.1.1 ha) (S.left he.co.1.1 ha)
  let z := S.L p q
  have hz : S.Central z := hp.meet hq
  have l : z ≤ p := S.left hp.1.1 hq.1.1
  have r : z ≤ q := hp.down hq.1.1.1
  refine ⟨_,hz,?_,fun w hw h => (hp.glb hq hw.1).mpr
    ⟨i w hw (by rw [hw.commute he.1.1,h,map_zero]),j w hw (by rw [hw.commute he.co.1.1,h,map_zero])⟩⟩
  have k := S.EL hz.1.1 ha
  have le := S.compression_base.kernel he.1 k (by
    rw [← hz.commute he.1.1,← S.nest hp.1 hz.1 l,u,map_zero])
  have lo := S.compression_base.kernel he.co.1 k (by
    rw [← hz.commute he.co.1.1,← S.nest hq.1 hz.1 r,v,map_zero])
  rw [sub_sub_cancel] at lo
  exact (S.fixes he.1 k lo).1.symm.trans (S.orth he.1 k le)
end Law

namespace Point
variable (K : Point S)
lemma persists (H : Law S) (he : S.Selected e) (hd : S.Sharp d) (n : K.π d ≠ 0) :
    ∀ᶠ z in K.F, ∀ J : Point S, J.near z → J.π d ≠ 0 := by
  obtain ⟨w,hw,k,l⟩ := H.missing he hd.1
  have a := (K.either hw).resolve_left fun i => n (by rw [← K.trim i d,k,map_zero])
  filter_upwards [K.below a] with z hz
  intro J j h
  obtain ⟨b,hb,bz,i⟩ := (J.nearby.and ((J.below j).and (J.zeroSharp hd h))).exists
  exact J.nz hb ((S.fixes hw.1 hb.1.1.1 (l b hb.1 i)).1.symm.trans (S.orth hw.1 hb.1.1.1 (bz.trans hz)))

lemma openNeg (H : Law S) (he : S.Selected e) (n : ¬ 0 ≤ K.π x) :
    ∀ᶠ z in K.F, ∀ J : Point S, J.near z → ¬ 0 ≤ J.π x := by
  have low : m (K.π x) < 0 := lt_of_not_ge fun h =>
    n ((smul_nonneg h OrderUnitSpace.ousUnit_nonneg).trans (K.model.lo _))
  obtain ⟨t,ht,tn⟩ := exists_between low
  obtain ⟨d,hd,l,i,j⟩ := level H x t
  have m' : K.π (U-d) ≠ 0 := by
    intro k
    have r := congrArg K.π l
    have zero : K.π (S.L (U-d) x) = 0 := by
      obtain ⟨A,mono,f⟩ := K.liftMap (S.L (U-d)) (S.mono (S.co hd).1) (fun _ hz => hz.commute (S.co hd).1)
      obtain ⟨a,b⟩ := (K.onorm (K.π x) _ (norm_nonneg _)).mp le_rfl
      have u := mono a
      have v := mono b
      rw [map_neg,map_smul,← K.unit,f,f,S.unit (S.co hd).1,k,smul_zero,neg_zero] at u
      rw [map_smul,← K.unit,f,f,S.unit (S.co hd).1,k,smul_zero] at v
      exact le_antisymm v u
    rw [map_add,zero,add_zero] at r
    rw [map_sub,sub_eq_zero] at k
    have v := K.mono i
    rw [map_smul,← k,K.unit,← r] at v
    exact ht.not_ge ((K.model.lower _ _).mp v)
  filter_upwards [K.persists H he (S.co hd) m'] with z hz
  intro J near pos
  obtain ⟨A,mono,f⟩ := J.liftMap (S.L (U-d)) (S.mono (S.co hd).1) (fun _ hw => hw.commute (S.co hd).1)
  have a := mono pos
  rw [map_zero,f] at a
  have b := a.trans (J.mono j)
  rw [map_smul] at b
  exact tn.not_ge ((scalar_le (J.pos (S.co hd).1.1) (hz J near)).mp (by rw [zero_smul]; exact b))
end Point
end InfiniteReduction
end
