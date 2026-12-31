/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Mathlib.Analysis.Normed.Group.Quotient
public import SequentialJordan.Geometry.Cuts

/-!
# The quotient at a point

`K.Q` divides out all `x` whose norm on the central neighbourhoods of the point `K` tends to 0.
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
lemma Base.normL (S : Base V) (ha : E a) (x : V) : ‖S.L a x‖ ≤ ‖x‖ := by
  have l := (S.order_norm x _ (norm_nonneg _)).mp le_rfl
  have i := S.mono ha l.1
  have j := S.mono ha l.2
  rw [map_neg,map_smul,S.unit ha] at i
  rw [map_smul,S.unit ha] at j
  have k := smul_le_smul_of_nonneg_left ha.2 (norm_nonneg x)
  exact (S.order_norm _ _ (norm_nonneg _)).mpr ⟨(neg_le_neg k).trans i,j.trans k⟩

namespace Point
variable (K : Point S)
def nullSpace : Submodule ℝ V where
  carrier := {x | Tendsto (fun z => S.L z x) K.F (𝓝 0)}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at *
    simpa using hx.add hy
  smul_mem' := by
    intro r x hx
    simp only [Set.mem_ofPred_eq] at *
    simpa using hx.const_smul r

lemma small (x : V) : x ∈ K.nullSpace ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ z in K.F, ‖S.L z x‖ < ε := by
  change Tendsto (fun z => S.L z x) K.F (𝓝 0) ↔ _
  simp only [Metric.tendsto_nhds,dist_zero_right]

instance cl : IsClosed (K.nullSpace : Set V) := by
  apply isClosed_of_closure_subset
  intro x hx
  apply (K.small x).mpr
  intro ε he
  obtain ⟨y,hy,i⟩ := Metric.mem_closure_iff.mp hx (ε/2) (half_pos he)
  rw [dist_eq_norm] at i
  filter_upwards [K.cuts,(K.small y).mp hy _ (half_pos he)] with z hz h
  have b := S.normL hz.1.1.1 (x-y)
  rw [map_sub] at b
  linarith [norm_sub_norm_le (S.L z x) (S.L z y)]

abbrev Q := V ⧸ K.nullSpace
def π : V →ₗ[ℝ] K.Q := K.nullSpace.mkQ
lemma onto : Function.Surjective K.π := Submodule.Quotient.mk_surjective _
lemma vanish (x : V) : K.π x = 0 ↔ x ∈ K.nullSpace := Submodule.Quotient.mk_eq_zero _
lemma eq (h : ∀ᶠ z in K.F, S.L z x = S.L z y) : K.π x = K.π y := by
  rw [← sub_eq_zero,← map_sub,K.vanish,K.small]
  intro ε he
  filter_upwards [h] with z i
  rwa [map_sub,i,sub_self,norm_zero]

lemma cutId (hz : S.Central z) (l : ∀ᶠ w in K.F, w ≤ z) (x : V) :
    K.π (S.L z x) = K.π x := by
  apply K.eq
  filter_upwards [K.cuts,l] with w hw h
  exact S.nest hz.1 hw.1.1 h _

lemma almost (x : V) {ε : ℝ} (he : ‖K.π x‖ < ε) : ∀ᶠ z in K.F, ‖S.L z x‖ < ε := by
  let δ := (ε - ‖K.π x‖)/2
  have hd : 0 < δ := half_pos (sub_pos.mpr he)
  obtain ⟨y,i,j⟩ := Submodule.Quotient.norm_mk_lt (K.π x) hd
  change K.π y = K.π x at i
  have k : K.π (x-y) = 0 := by rw [map_sub,i,sub_self]
  filter_upwards [K.cuts,(K.small _).mp ((K.vanish _).mp k) δ hd] with z hz h
  rw [map_sub] at h
  unfold δ at h j
  linarith [norm_sub_norm_le (S.L z x) (S.L z y),S.normL hz.1.1.1 y]

lemma qnorm (x : V) : ‖K.π x‖ ≤ ‖x‖ := Submodule.Quotient.norm_mk_le _ _

end Point
end InfiniteReduction
end
