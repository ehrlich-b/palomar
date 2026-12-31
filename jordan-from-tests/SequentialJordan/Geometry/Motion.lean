/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import SequentialJordan.Geometry.Chord

/-!
# Moving one pair of edges to another

Every pair `(p, 1 - p)` of an edge and its complement can be moved to any other such pair.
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
/- Replacement works in the open neighborhood of every normalized ray.
   Join two directions by normalizing their segment modulo the unit. -/
def direction (x : V) := (M x-m x)⁻¹ • (x-m x • U)
namespace Geometry
variable (H : Geometry V)
include H
lemma short (hp : Edge p) (hq : Edge q) (k : ‖q-p‖ < 1) :
    Move p (U-p) q (U-q) := by
  have i : Inside (U-p+q) := by
    refine ⟨1-‖q-p‖,sub_pos.mpr k,?_⟩
    have l := (H.order_norm _ _ (norm_nonneg (q-p))).mp le_rfl
    rw [sub_smul,one_smul,show U-p+q = U+(q-p) by abel]
    rw [sub_eq_add_neg U]; exact add_le_add le_rfl l.1
  have a := (H.replace (hp.co.ray H.toModel) (hp.ray H.toModel) (hq.ray H.toModel)
    (by rw [sub_add_cancel]; exact unitIn) i).flip
  exact Move.trans H a (H.replace (hq.ray H.toModel) (hp.co.ray H.toModel) (hq.co.ray H.toModel)
    (by rwa [add_comm]) (by rw [add_sub_cancel]; exact unitIn))

lemma dir (hx : ¬ Scalar x) : Edge (direction x) := by
  obtain ⟨q,hq,k⟩ := H.spectral hx
  have g : 0 < M x - m x := sub_pos.mpr ((H.gap x).lt_of_ne (fun e =>
    hx ⟨M x,le_antisymm (H.hi x) (by rw [← e]; exact H.lo x)⟩))
  have e : x - m x • U = (M x-m x) • q := by
    conv_lhs => lhs; rw [k]
    module
  rwa [direction,e,inv_smul_smul₀ g.ne']

lemma dirId (hp : Edge p) : direction p = p := by
  have l : m p = 0 := le_antisymm (le_of_not_gt (fun h => (hp.ray H.toModel).2.2 ⟨_,h,H.lo p⟩))
    ((H.lower p 0).mp (by rw [zero_smul]; exact hp.eff.1))
  rw [direction,l,H.posM hp.eff.1,hp.norm,sub_zero,inv_one,zero_smul,sub_zero,one_smul]

lemma segment (hp : Edge p) (hq : Edge q) (n : U-p ≠ q) :
    Move p (U-p) q (U-q) := by
  let X := fun t : ℝ => (1-t) • p + t • q
  have good (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : ¬ Scalar (X t) := by
    rintro ⟨a,i⟩
    obtain ⟨f,hf,u⟩ := H.compress hp
    obtain ⟨g,hg,v⟩ := H.compress hp.co
    obtain ⟨h,hh,w⟩ := H.compress hq
    obtain ⟨j,hj,b⟩ := H.compress hq.co
    rw [hg.sub,hg.unit] at v
    rw [hj.sub,hj.unit] at b
    have eq {f : V → ℝ} (hf : St f) : (1-t)*f p+t*f q=a := by
      have r := congrArg f i
      unfold X at r
      rwa [hf.add,hf.smul,hf.smul,hf.smul,hf.unit,mul_one] at r
    have l := eq hf
    have r := eq hg
    have m := eq hh
    have o := eq hj
    rw [u] at l
    rw [show g p=0 by linarith] at r
    rw [w] at m
    rw [show j q=0 by linarith] at o
    have low := mul_nonneg ht.1 (hf.pos hq.eff.1)
    have high := mul_le_mul_of_nonneg_left (hg.eff hq.eff) ht.1
    have low' := mul_nonneg (sub_nonneg.mpr ht.2) (hh.pos hp.eff.1)
    have high' := mul_le_mul_of_nonneg_left (hj.eff hp.eff) (sub_nonneg.mpr ht.2)
    have t2 : t = 1/2 := by linarith
    have a2 : a = 1/2 := by linarith
    unfold X at i
    rw [t2,a2,show 1-(1/2:ℝ)=1/2 by norm_num,← smul_add] at i
    exact n (sub_eq_of_eq_add' ((smul_right_injective _ (by norm_num : (1/2:ℝ) ≠ 0)) i.symm))
  let P := fun t => direction (X t)
  have c : ContinuousOn P (Set.Icc 0 1) := by
    unfold P direction
    have k : Continuous X := by unfold X; fun_prop
    have hi : Continuous (fun t => M (X t)) := by unfold M; fun_prop
    have lo : Continuous (fun t => m (X t)) := by unfold m M; fun_prop
    refine ((hi.sub lo).continuousOn.inv₀ ?_).smul (k.sub (lo.smul continuous_const)).continuousOn
    intro t ht
    exact sub_ne_zero.mpr fun e => good _ ht ⟨M (X t),le_antisymm (H.hi _)
      (by change M (X t) = m (X t) at e; rw [e]; exact H.lo _)⟩
  have path : Move (P 0) (U-P 0) (P 1) (U-P 1) := by
    refine isPreconnected_Icc.induction₂' (fun s t => Move (P s) (U-P s) (P t) (U-P t)) ?_
      (fun _ _ _ _ _ _ => Move.trans H) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    intro s hs
    filter_upwards [self_mem_nhdsWithin, (c s hs).eventually (Metric.ball_mem_nhds (P s) one_pos)] with t ht i
    have d : ‖P t-P s‖ < 1 := by simpa only [Metric.mem_ball,dist_eq_norm] using i
    exact ⟨H.short (H.dir (good s hs)) (H.dir (good t ht)) d,
      H.short (H.dir (good t ht)) (H.dir (good s hs)) (by rw [norm_sub_rev]; exact d)⟩
  simpa only [P,X,sub_zero,sub_self,one_smul,zero_smul,add_zero,zero_add,H.dirId hp,H.dirId hq] using path
lemma swap (hp : Edge p) : Move p (U-p) (U-p) p := by
  have e : Inside (p+(U-p)) := by rw [add_sub_cancel]; exact unitIn
  by_cases j : ∃ q, Edge q ∧ p ≠ q ∧ U-p ≠ q
  · obtain ⟨q,hq,a,b⟩ := j
    simpa only [sub_sub_cancel] using Move.trans H (H.segment hp hq b) (H.segment hq hp.co
      (fun eq => a (sub_right_inj.mp eq.symm)))
  obtain ⟨f,hf,i⟩ := H.compress hp
  obtain ⟨g,hg,k⟩ := H.compress hp.co
  have gp : g p = 0 := by rw [hg.sub,hg.unit] at k; linarith
  let F : V →ₗ[ℝ] V := {
    toFun := fun x => f x • (U-p)+g x • p
    map_add' := by intro x y; rw [hf.add,hg.add]; module
    map_smul' := by intro t x; simp only [hf.smul,hg.smul,RingHom.id_apply]; module }
  have u : F U = U := by change f U • (U-p) + g U • p = _; rw [hf.unit,hg.unit]; module
  have v : F p = U-p := by change f p • (U-p) + g p • p = _; rw [i,gp]; module
  have w : F (U-p) = p := by rw [map_sub,u,v,sub_sub_cancel]
  have mono : Monotone F := fun _ _ h => add_le_add (smul_smaller (hp.co.ray H.toModel).1 (hf.mono h))
    (smul_smaller (hp.ray H.toModel).1 (hg.mono h))
  have inv (x) : F (F x) = x := by
    by_cases s : Scalar x
    · obtain ⟨t,rfl⟩ := s
      rw [map_smul,u,map_smul,u]
    obtain ⟨q,hq,r⟩ := H.spectral s
    have z : p = q ∨ U-p = q := Classical.or_iff_not_imp_left.mpr fun n =>
      by_contra fun l => j ⟨q,hq,n,l⟩
    have id : F (F q) = q := by
      rcases z with rfl|l
      · rw [v,w]
      · rw [← l,w,v]
    conv_lhs => rw [r]
    rw [map_add,map_smul,map_smul,map_sub,u,map_add,map_smul,map_smul,map_sub,u,id]
    exact r.symm
  intro ε he
  exact ⟨⟨F,F,inv,inv,mono,mono⟩,by change ‖F p - _‖ < _; rwa [v,sub_self,norm_zero],
    by change ‖F (U-p)-_‖ < _; rwa [w,sub_self,norm_zero]⟩

lemma sharpMove (hp : Edge p) (hq : Edge q) : Move p (U-p) q (U-q) := by
  by_cases h : U-p = q
  · rw [← h,sub_sub_cancel]
    exact H.swap hp
  exact H.segment hp hq h

lemma transport (hp : Edge p) (hq : Edge q) (ht : 0 < t) :
    ∃ F : Iso V, ‖F.f U - U‖ < t ∧ ‖F.f p - q‖ < t := by
  obtain ⟨F,i,j⟩ := H.sharpMove hp hq (t/2) (by positivity)
  rw [map_sub] at j
  refine ⟨F,?_,by linarith⟩
  rw [show F.f U-U = F.f p-q+(F.f U-F.f p-(U-q)) by abel]
  exact (norm_add_le _ _).trans_lt (by linarith)
end Geometry
end InfiniteReduction
end
