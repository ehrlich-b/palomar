/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import SequentialJordan.Geometry.Thin

/-!
# Sharp effects next to a selected one

If one sharp effect is selected, then at every point each sharp effect other than 0 and 1 is thin.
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

lemma Le.pi {K : Point S} (l : K.Le a b) : K.π a ≤ K.π b := K.liftRel l

lemma high (H : Law S) (ha : E a) (hp : S.Sharp p) (ap : a ≤ p)
    (ht : 0 < t) (m : t < ‖K.π a‖) :
    ∃ d, S.Sharp d ∧ K.π d ≠ 0 ∧ d ≤ p ∧ t • d ≤ a := by
  obtain ⟨d,hd,dp,h,k,c⟩ := H.band ha hp ap ht (m.le.trans ((K.qnorm a).trans (S.nle ha)))
  have l := (S.split_iff hd ha).mpr c
  unfold Splits at l
  refine ⟨d,hd,?_,dp,h.trans ((le_add_of_nonneg_right (S.pos (S.co hd).1 ha.1)).trans_eq l.symm)⟩
  intro n
  have u := K.mono (S.left hd.1 ha)
  have v := le_antisymm (u.trans_eq n) (K.pos (S.pos hd.1 ha.1))
  have b := K.mono k
  rw [map_smul,map_sub,n,sub_zero] at b
  have eq := congrArg K.π l
  rw [map_add,v,zero_add] at eq
  exact m.not_ge ((K.onorm _ _ ht.le).mpr
    ⟨(neg_nonpos.mpr (smul_nonneg ht.le (K.pos OrderUnitSpace.ousUnit_nonneg))).trans (K.pos ha.1),
      eq.trans_le b⟩)

lemma properThin (H : Law S) (he : S.Selected e) (hp : S.Sharp p)
    (n : K.π p ≠ 0) (m : K.π p ≠ K.π U) : K.Thin p := by
  let x := p + (1/8:ℝ) • (U-p)
  have hx : E x := by
    exact ⟨add_nonneg hp.1.1 (smul_nonneg (by norm_num) (S.co hp).1.1),
      (add_le_add le_rfl (smul_smaller (S.co hp).1.1 (by norm_num : (1/8:ℝ) ≤ 1))).trans_eq
        (by rw [one_smul,add_sub_cancel])⟩
  have l : p ≤ x := le_add_of_nonneg_right (smul_nonneg (by norm_num) (S.co hp).1.1)
  have ix : Inside x := by
    refine ⟨1/8,by norm_num,?_⟩
    conv_lhs => rhs; rw [← add_sub_cancel p U]
    rw [smul_add]
    exact add_le_add ((smul_smaller hp.1.1 (by norm_num : (1/8:ℝ) ≤ 1)).trans_eq (one_smul _ _)) le_rfl
  obtain ⟨G,g⟩ := H.trans ix
  have choose : ∃ f, S.Selected f ∧ (1/4:ℝ) < ‖K.π (G.f f)‖ := by
    have i := (K.onorm (K.π x) _ (norm_nonneg _)).mp le_rfl
    have j := K.mono l
    have h := (K.onorm (K.π p) _ (norm_nonneg (K.π x))).mpr
      ⟨(neg_nonpos.mpr (smul_nonneg (norm_nonneg _) OrderUnitSpace.ousUnit_nonneg)).trans (K.pos hp.1.1),j.trans i.2⟩
    have b := norm_add_le (K.π (G.f e)) (K.π (G.f (U-e)))
    rw [← map_add,← map_add,add_sub_cancel,g] at b
    rw [K.normOne hp n] at h
    by_cases u : 1/4 < ‖K.π (G.f e)‖
    · exact ⟨e,he,u⟩
    exact ⟨_,he.co,by linarith⟩
  obtain ⟨f,hf,large⟩ := choose
  have fx := (G.mono hf.1.1.2).trans_eq g
  obtain ⟨d,link⟩ := G.link H hf.1
  obtain ⟨a,ha,an,_,al⟩ := K.high H ⟨G.pos hf.1.1.1,fx.trans hx.2⟩ S.compression_base.one
    (fx.trans hx.2) (by norm_num : (0:ℝ) < 1/4) large
  have ad := ((Dom.inv al (by norm_num)).trans link.upper).absorb link.right ha.1
  have td := (K.thin hf).push H link
  have cd := (K.thin hf.co).other H link
  have sub : K.Le d a := (td a ha (K.le ad)).resolve_left fun j =>
    an (le_antisymm (j.pi.trans_eq (map_zero _)) (K.pos ha.1.1))
  obtain ⟨z,hz,i⟩ := (K.nearby.and sub).exists
  have v : d ≤ a+(U-z) := (hz.1.2 d).symm.trans_le
    (add_le_add (i.trans (hz.1.down ha.1.1)) (S.left hz.1.co.1.1 link.right.1))
  have w := smul_le_smul_of_nonneg_left v (by norm_num : (0:ℝ) ≤ 1/4)
  rw [smul_add] at w
  have b := w.trans (add_le_add (al.trans fx) (smul_smaller hz.1.co.1.1.1 (by norm_num : (1/4:ℝ) ≤ 1)))
  have y := add_le_add b (smul_smaller (S.co link.right).1.1 (by norm_num : (1/4:ℝ) ≤ 1))
  rw [← smul_add,add_sub_cancel,one_smul,one_smul] at y
  have j := (smul_smaller hp.1.1 (by norm_num : (0:ℝ) ≤ 1/8))
  rw [zero_smul] at j
  refine K.crossThin H hp (S.co link.right) cd (by rw [sub_sub_cancel]; exact td)
    (fun bad => m (le_antisymm (K.mono hp.1.2) bad.pi)) hz ⟨1/8,by norm_num,?_⟩
  have k := (add_le_add y j)
  unfold x at k
  rw [← sub_nonneg]
  convert sub_nonneg.mpr k using 1
  module
end Point
end InfiniteReduction
end
