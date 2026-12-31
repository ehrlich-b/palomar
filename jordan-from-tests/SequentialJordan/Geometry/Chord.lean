/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import SequentialJordan.Geometry.Edges

/-!
# Boundary rays and approximate moves

Every element that isn't a multiple of the unit is `α • p + β • (1 - p)` for an edge `p` (`spectral`).
`Move a b c d` says that automorphisms take the pair `(a, b)` as close as wanted to `(c, d)`.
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
namespace Iso
variable (F : Iso V)
lemma estimateNorm (S : Geometry V) (x : V) : ‖F.f x‖ ≤ ‖x‖ * ‖F.f U‖ := by
  obtain ⟨a,b⟩ := (S.order_norm x _ (norm_nonneg x)).mp le_rfl
  have e := F.mono a
  have k := F.mono b
  rw [map_neg,map_smul] at e
  rw [map_smul] at k
  have u := smul_le_smul_of_nonneg_left (S.le_norm (F.f U)) (norm_nonneg x)
  rw [← mul_smul] at u
  exact (S.order_norm _ _ (by positivity)).mpr ⟨(neg_le_neg u).trans e,k.trans u⟩
end Iso
namespace Geometry
variable (H : Geometry V)
include H
lemma spectral (hx : ¬ Scalar x) :
    ∃ p, Edge p ∧ x = M x • p + m x • (U-p) := by
  have g : 0 < M x - m x := sub_pos.mpr ((H.gap x).lt_of_ne (fun e =>
    hx ⟨M x,le_antisymm (H.hi x) (by rw [← e]; exact H.lo x)⟩))
  let t := M x - m x
  let p := t⁻¹ • (x-m x • U)
  have e : t • p = x-m x • U := smul_inv_smul₀ g.ne' _
  have f : t • (U-p) = M x • U - x := by rw [smul_sub,e]; unfold t; module
  have ep : E p := by
    refine ⟨smul_nonneg (inv_pos.mpr g).le (sub_nonneg.mpr (H.lo x)),?_⟩
    have h := smul_le_smul_of_nonneg_left (sub_le_sub_left (H.hi x) (M x • U)) (inv_pos.mpr g).le
    rw [sub_self,← f,inv_smul_smul₀ g.ne',smul_zero] at h
    exact sub_nonneg.mp h
  have a := smul_le_smul_of_nonneg_left (H.le_norm p) g.le
  change t • p ≤ t • _ at a
  rw [e,smul_smul,sub_le_iff_le_add,← add_smul,H.upper] at a
  have b := smul_le_smul_of_nonneg_left (H.le_norm (U-p)) g.le
  change t • (U-p) ≤ t • _ at b
  rw [f,smul_smul,sub_le_comm,← sub_smul,H.lower] at b
  have k : ‖p‖ = 1 := le_antisymm (H.nle ep)
    (le_of_mul_le_mul_left (by unfold t at a; linarith : (M x-m x)*1 ≤ _ * ‖p‖) g)
  have j : ‖U-p‖ = 1 := le_antisymm (H.nle (Support.compl ep))
    (le_of_mul_le_mul_left (by unfold t at b; linarith : (M x-m x)*1 ≤ _ * ‖U-p‖) g)
  refine ⟨p,⟨ep,k,j⟩,?_⟩
  calc
    x = t • p + m x • U := (eq_sub_iff_add_eq.mp e).symm
    _ = _ := by unfold t; module

lemma boundary (hx : Ray x) : ∃ p, Edge p ∧ x = ‖x‖ • p := by
  have k : m x = 0 := le_antisymm (le_of_not_gt (fun h => hx.2.2 ⟨_,h,H.lo x⟩))
    ((H.lower x 0).mp (by rw [zero_smul]; exact hx.1))
  have n : ¬ Scalar x := by
    rintro ⟨s,e⟩
    have l := (H.lower x s).mp e.ge
    rw [k] at l
    exact hx.2.1 (le_antisymm (e.trans_le (smul_nonpos_of_nonpos_of_nonneg l
      OrderUnitSpace.ousUnit_nonneg)) hx.1)
  obtain ⟨p,hp,e⟩ := H.spectral n
  rw [k,zero_smul,add_zero,H.posM hx.1] at e
  exact ⟨p,hp,e⟩

lemma stretch (hp : Edge p) (hs : 0 < s) :
    ∃ F : Iso V, F.f p = s • p ∧ F.f (U-p) = U-p := by
  rcases le_total 1 s with h|h
  · obtain ⟨F,l,r⟩ := H.axis hp h
    exact ⟨F,l,r⟩
  obtain ⟨F,l,r⟩ := H.axis hp ((one_le_inv₀ hs).mpr h)
  refine ⟨F.inv,?_,?_⟩
  · change F.g p = _
    conv_rhs => arg 2; rw [← F.gf p,l,map_smul]
    rw [smul_inv_smul₀ hs.ne']
  · exact (congrArg F.g r.symm).trans (F.gf _)

lemma transitive (hx : Inside x) : ∃ F : Iso V, F.f U = x := by
  obtain ⟨t,ht,k⟩ := hx
  by_cases e : Scalar x
  · obtain ⟨s,rfl⟩ := e
    exact ⟨Iso.scale s (ht.trans_le (H.ucmp.mp k)),rfl⟩
  obtain ⟨p,hp,h⟩ := H.spectral e
  have l := ht.trans_le ((H.lower x t).mp k)
  obtain ⟨F,a,b⟩ := H.stretch hp (div_pos (l.trans_le (H.gap x)) l)
  refine ⟨(Iso.scale (m x) l).mul F,?_⟩
  change m x • F.f U = x
  have j := congrArg F.f (add_sub_cancel p U)
  rw [map_add,a,b] at j
  rw [← j,smul_add,smul_smul,mul_div_cancel₀ _ l.ne']
  exact h.symm

lemma complementary (ha : Ray a) (hb : Ray (U-a)) : Edge a := by
  have one {v : V} (h : Ray v) (k : Ray (U-v)) : ‖v‖ = 1 := by
    refine le_antisymm (H.nle ⟨h.1,sub_nonneg.mp k.1⟩) (le_of_not_gt fun l => k.2.2 ?_)
    exact ⟨_,sub_pos.mpr l,by rw [sub_smul,one_smul]; exact sub_le_sub_left (H.le_norm v) U⟩
  exact ⟨⟨ha.1,sub_nonneg.mp hb.1⟩,one ha hb,one hb (by rwa [sub_sub_cancel])⟩

lemma scalePair (ha : Ray a) (hb : Ray b) (h : Inside (a+b)) (hs : 0 < s) (ht : 0 < t) :
    ∃ F : Iso V, F.f a = s • a ∧ F.f b = t • b := by
  obtain ⟨G,hG⟩ := H.transitive h
  have e : U-G.g a = G.g b := by
    have k := G.gf U
    rw [hG,map_add] at k
    exact sub_eq_of_eq_add' k.symm
  have hp := H.complementary (G.inv.ray ha) (by change Ray (U-G.g a); rw [e]; exact G.inv.ray hb)
  obtain ⟨F,f,g⟩ := H.stretch hp (div_pos hs ht)
  change F.f (G.g a) = (s/t) • G.g a at f
  change F.f (U-G.g a) = U-G.g a at g
  rw [e] at g
  refine ⟨(Iso.scale t ht).mul (G.mul (F.mul G.inv)),?_,?_⟩
  · change t • G.f (F.f (G.g a)) = _
    rw [f,map_smul,G.fg,smul_smul,mul_div_cancel₀ _ ht.ne']
  · change t • G.f (F.f (G.g b)) = _
    rw [g,G.fg]

end Geometry
def Slopes (a b c : V) := {k : ℝ | ∃ t : ℝ, 0 < t ∧ 0 ≤ a+t • (b-k • c)}

lemma slopeBound (ha : Ray a) (hac : Inside (a+c)) (b : V) :
    BddAbove (Slopes a b c) := by
  obtain ⟨K,hK,h⟩ := hac.major b
  refine ⟨K,?_⟩
  rintro k ⟨t,ht,u⟩
  by_contra! l
  have j := add_nonneg u (smul_nonneg ht.le (sub_nonneg.mpr h))
  rw [show a+t • (b-k • c)+t • (K • (a+c)-b) =
    (1+t*K) • a - (t*(k-K)) • c by module] at j
  have v := mul_pos ht (sub_pos.mpr l)
  have y : Inside ((t*(k-K)+(1+t*K)) • a) :=
    (hac.scale v).up (by rw [smul_add,add_smul]; exact add_le_add le_rfl (sub_nonneg.mp j))
  exact ha.2.2 (y.down (by positivity))

lemma slopeSmall (ha : Ray a) {k u : ℝ} (hu : 0 < u)
    (h : 0 ≤ a+u • (b-k • c)) (ht : 0 ≤ t) (htu : t ≤ u) :
    0 ≤ a+t • (b-k • c) := by
  have e := add_nonneg (smul_nonneg (sub_nonneg.mpr htu) ha.1) (smul_nonneg ht h)
  rw [show (u-t) • a + t • (a+u • (b-k • c)) = u • (a+t • (b-k • c)) by module] at e
  simpa only [inv_smul_smul₀ hu.ne'] using smul_nonneg (inv_pos.mpr hu).le e

lemma edge (S : Geometry V) {k : ℝ} (_hc : Ray c) (ht : 0 < t) (h : 0 ≤ a+t • (b-k • c))
    (bd : BddAbove (Slopes a b c)) :
    ∃ v : ℝ, k ≤ v ∧ v ∈ Slopes a b c ∧ ¬ Inside (a+t • (b-v • c)) ∧
      0 ≤ a+t • (b-v • c) := by
  let A := {v : ℝ | 0 ≤ a+t • (b-v • c)}
  have cl : IsClosed A := S.cone_closed.preimage
    (show Continuous (fun v : ℝ => a+t • (b-v • c)) by fun_prop)
  have sub : A ⊆ Slopes a b c := fun v hv => ⟨t,ht,hv⟩
  have mA : BddAbove A := bd.mono sub
  let v := sSup A
  have vA : v ∈ A := cl.csSup_mem ⟨k,h⟩ mA
  refine ⟨v,le_csSup mA h,sub vA,?_,vA⟩
  intro j
  obtain ⟨s,hs,w⟩ := j.dominates (t • c)
  have z : v+s ∈ A := by
    change 0 ≤ a+t • (b-(v+s) • c)
    rw [show a+t • (b-(v+s) • c) = a+t • (b-v • c) - s • (t • c) by module]
    exact sub_nonneg.mpr w
  exact (lt_add_of_pos_right v hs).not_ge (le_csSup mA z)

/- A finite chord replaces the planar differentiability lemma. -/
lemma tangent (S : Geometry V) (ha : Ray a) (hc : Ray c) (hab : Inside (a+b)) (hac : Inside (a+c))
    {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) :
    ∃ w : V, Ray w ∧ ‖w-a‖ < δ ∧ ∃ k s : ℝ, 0 < k ∧ 0 < s ∧
      -(s • w + ε • c) ≤ k • b - c ∧ k • b - c ≤ s • w + ε • c := by
  let A := Slopes a b c
  have bd : BddAbove A := slopeBound ha hac _
  obtain ⟨l,hl,hl'⟩ := hab.dominates c
  have lA : l ∈ A := ⟨1,zero_lt_one,by rw [one_smul,← add_sub_assoc]; exact sub_nonneg.mpr hl'⟩
  let d := sSup A
  have d0 : 0 < d := hl.trans_le (le_csSup bd lA)
  have r : d/(1+ε) < sSup A := (div_lt_iff₀ (by positivity)).mpr
    (by change d < d*(1+ε); nlinarith)
  obtain ⟨k,⟨u,hu,h⟩,hk⟩ := exists_lt_of_lt_csSup (show A.Nonempty from ⟨l,lA⟩) r
  have k0 := (div_pos d0 (by positivity : 0 < 1+ε)).trans hk
  have e := (div_lt_iff₀ (by positivity : 0 < 1+ε)).mp hk
  obtain ⟨τ,hτ,z⟩ := tiny (C := ‖b‖+d*‖c‖) (lt_min hd (norm_pos_iff.mpr ha.2.1))
  let t := min (u/2) τ
  have ht : 0 < t := by unfold t; positivity
  have tu : 2*t ≤ u := by linarith [show t ≤ u/2 from min_le_left _ _]
  obtain ⟨v,hv,vm,wi,wp⟩ := edge S hc ht (slopeSmall ha hu h ht.le (by linarith)) bd
  let w := a+t • (b-v • c)
  have vd : v ≤ d := le_csSup bd vm
  have close : ‖w-a‖ < min δ ‖a‖ := calc
    _ = t * ‖b-v • c‖ := by unfold w; rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.le]
    _ ≤ τ * (‖b‖+d*‖c‖) := by
      refine mul_le_mul (min_le_right _ _) ((norm_sub_le _ _).trans ?_) (norm_nonneg _) hτ.le
      rw [norm_smul,Real.norm_of_nonneg (k0.le.trans hv)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right vd (norm_nonneg _))
    _ < _ := z
  have wn : w ≠ 0 := by
    intro eq
    have i := (lt_min_iff.mp close).2
    rw [eq,zero_sub,norm_neg] at i
    exact lt_irrefl _ i
  have j : 0 ≤ (ε*k - (v-k)) := by nlinarith
  have m₁ : 0 ≤ w + (t*k) • (ε • c) - t • (b-k • c) := by
    rw [show w + (t*k) • (ε • c) - t • (b-k • c) =
      a + t • ((ε*k - (v-k)) • c) by unfold w; module]
    exact add_nonneg ha.1 (smul_nonneg ht.le (smul_nonneg j hc.1))
  have m₂ : 0 ≤ w + (t*k) • (ε • c) + t • (b-k • c) := by
    rw [show w + (t*k) • (ε • c) + t • (b-k • c) =
      a+(2*t) • (b-k • c) + t • ((ε*k - (v-k)) • c) by unfold w; module]
    exact add_nonneg (slopeSmall ha hu h (by positivity) tu)
      (smul_nonneg ht.le (smul_nonneg j hc.1))
  have i := mul_pos ht k0
  have eq : (t*k)⁻¹ • (t • (b-k • c)) = k⁻¹ • b-c := by
    rw [mul_inv_rev, mul_smul, inv_smul_smul₀ ht.ne',smul_sub,inv_smul_smul₀ k0.ne']
  refine ⟨w,⟨wp,wn,wi⟩,(lt_min_iff.mp close).1,k⁻¹,(t*k)⁻¹,inv_pos.mpr k0,inv_pos.mpr i,?_,?_⟩
  · have g := smul_le_smul_of_nonneg_left (neg_le_iff_add_nonneg.mpr m₂) (inv_pos.mpr i).le
    rw [smul_neg,smul_add,inv_smul_smul₀ i.ne',eq] at g
    exact neg_le.mp g
  · have g := smul_le_smul_of_nonneg_left (sub_nonneg.mp m₁) (inv_pos.mpr i).le
    rwa [smul_add,inv_smul_smul₀ i.ne',eq] at g
def Move (a b c d : V) : Prop := ∀ ε : ℝ, 0 < ε →
  ∃ F : Iso V, ‖F.f a-c‖ < ε ∧ ‖F.f b-d‖ < ε

lemma Move.flip (h : Move a b c d) : Move b a d c := by
  intro ε he
  obtain ⟨F,u,v⟩ := h ε he
  exact ⟨F,v,u⟩

lemma Move.trans (S : Geometry V) (h : Move a b c d) (k : Move c d x y) : Move a b x y := by
  intro ε he
  obtain ⟨G,u,v⟩ := k (ε/2) (by positivity)
  obtain ⟨δ,hδ,hd⟩ := tiny (C := ‖G.f U‖) (by positivity : 0 < ε/2)
  obtain ⟨F,i,j⟩ := h δ hδ
  have z {a c x : V} (l : ‖F.f a-c‖ < δ) (r : ‖G.f c-x‖ < ε/2) :
      ‖G.f (F.f a)-x‖ < ε := by
    have e := (G.estimateNorm S (F.f a-c)).trans_lt
      ((mul_le_mul_of_nonneg_right l.le (norm_nonneg _)).trans_lt hd)
    rw [map_sub] at e
    exact (norm_sub_le_norm_sub_add_norm_sub _ (G.f c) _).trans_lt (by linarith)
  exact ⟨G.mul F,z i u,z j v⟩

lemma Inside.robust (S : Geometry V) (h : Inside a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b, ‖b-a‖ < δ → δ • U ≤ b := by
  obtain ⟨t,ht,k⟩ := h
  refine ⟨t/2,by positivity,fun b hb => le_trans ?_ (S.near hb.le).1⟩
  rw [le_sub_iff_add_le,← add_smul,add_halves]
  exact k

lemma Iso.estimate (F : Iso V) (S : Geometry V) (hs : 0 < s) (h : s • U ≤ a) :
    ‖F.f U‖ ≤ ‖F.f a‖ / s := by
  have l := S.nmono (F.pos (smul_nonneg hs.le OrderUnitSpace.ousUnit_nonneg)) (F.mono h)
  rw [map_smul,norm_smul,Real.norm_of_nonneg hs.le,mul_comm] at l
  exact (le_div_iff₀ hs).mpr l

namespace Geometry
variable (H : Geometry V)
include H
lemma chordMove (ha : Ray a) (hb : Ray b) (hc : Ray c) (hab : Inside (a+b)) (hac : Inside (a+c))
    {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ)
    (ib : ∀ w, ‖w-a‖ < δ → Inside (w+b)) (ic : ∀ w, ‖w-a‖ < δ → Inside (w+c)) :
    ∃ w, ‖w-a‖ < δ ∧ ∃ F : Iso V, F.f w = w ∧ ‖F.f b-c‖ < ε := by
  obtain ⟨η,hη,v⟩ := tiny (C := ‖c‖) (by positivity : 0 < ε/2)
  obtain ⟨w,hw,close,k,s,hk,hs,l,r⟩ := tangent H ha hc hab hac hη hd
  obtain ⟨t,ht,u⟩ := tiny (C := s*‖w‖) (by positivity : 0 < ε/2)
  obtain ⟨G,g,i⟩ := H.scalePair hw hc (ic _ close) ht zero_lt_one
  rw [one_smul] at i
  obtain ⟨F,f,j⟩ := H.scalePair hw hb (ib _ close) (inv_pos.mpr ht) hk
  refine ⟨w,close,G.mul F,?_,?_⟩
  · change G.f (F.f w) = _
    rw [f,map_smul,g,inv_smul_smul₀ ht.ne']
  change ‖G.f (F.f b)-c‖ < _
  rw [j,← show G.f (k • b - c) = G.f (k • b) - c by rw [map_sub,i]]
  have a₁ := G.mono l
  have a₂ := G.mono r
  let z := G.f (s • w + η • c)
  have h₁ : ‖G.f (k • b - c)‖ ≤ ‖z‖ := by
    rw [map_neg] at a₁
    exact (H.order_norm _ _ (norm_nonneg z)).mpr
      ⟨(neg_le_neg (H.le_norm z)).trans a₁,a₂.trans (H.le_norm z)⟩
  refine h₁.trans_lt ?_
  unfold z
  rw [map_add,map_smul,map_smul,g,i]
  apply (norm_add_le _ _).trans_lt
  rw [norm_smul,norm_smul,norm_smul,Real.norm_of_nonneg ht.le,Real.norm_of_nonneg hs.le,
    Real.norm_of_nonneg hη.le,mul_left_comm]
  linarith

lemma replace (ha : Ray a) (hb : Ray b) (hc : Ray c) (hab : Inside (a+b)) (hac : Inside (a+c)) :
    Move a b a c := by
  intro ε he
  obtain ⟨r,hr,rl⟩ := hab.robust H
  obtain ⟨s,hs,sl⟩ := hac.robust H
  let K := (‖a‖+1+(‖c‖+1))/r
  obtain ⟨t,ht,tk⟩ := tiny (C := K+1) he
  let δ := min (min t 1) (min r s)
  have hd : 0 < δ := by unfold δ; positivity
  have rb (w : V) (h : ‖w-a‖ < δ) : r • U ≤ w+b :=
    rl _ (by rw [add_sub_add_right_eq_sub]; exact (lt_min_iff.mp (lt_min_iff.mp h).2).1)
  have rc (w : V) (h : ‖w-a‖ < δ) : s • U ≤ w+c :=
    sl _ (by rw [add_sub_add_right_eq_sub]; exact (lt_min_iff.mp (lt_min_iff.mp h).2).2)
  obtain ⟨w,h,F,f,g⟩ := H.chordMove ha hb hc hab hac (lt_min he zero_lt_one) hd
    (fun w k => ⟨_,hr,rb w k⟩) (fun w k => ⟨_,hs,rc w k⟩)
  have e := (lt_min_iff.mp (lt_min_iff.mp h).1)
  have i : ‖F.f U‖ ≤ K := by
    refine (F.estimate H hr (rb w h)).trans (div_le_div_of_nonneg_right ?_ hr.le)
    rw [map_add,f]
    exact (norm_add_le _ _).trans (add_le_add (nearNorm e.2) (nearNorm (lt_min_iff.mp g).2))
  refine ⟨F,?_,(lt_min_iff.mp g).1⟩
  have k := (F.estimateNorm H (a-w)).trans (mul_le_mul (by rw [norm_sub_rev]; exact e.1.le) i
    (norm_nonneg _) ht.le)
  rw [map_sub,f] at k
  exact (norm_sub_le_norm_sub_add_norm_sub _ w _).trans_lt (by linarith [e.1])

end Geometry
end InfiniteReduction
end
