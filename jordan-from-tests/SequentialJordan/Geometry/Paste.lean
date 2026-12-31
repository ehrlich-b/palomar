/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import SequentialJordan.Geometry.Open

/-!
# From points to the whole space

What holds near every point, and passes to smaller central pieces and to the union of two of them, holds
everywhere (`compact`). So local choices can be put together.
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
lemma vanish (S : Base V) (x : V) : S.L 0 x = 0 := by
  have k := (zero S).2 x
  rw [sub_zero,S.idU] at k
  exact add_eq_right.mp k

lemma paste (hz : S.Central z) (i : Inside x) (j : Inside y) :
    Inside (S.L z x + S.L (U-z) y) := by
  obtain ⟨t,ht,l⟩ := i
  obtain ⟨s,hs,r⟩ := j
  have a := S.mono hz.1.1 ((smul_smaller OrderUnitSpace.ousUnit_nonneg (min_le_left t s)).trans l)
  have b := S.mono hz.co.1.1 ((smul_smaller OrderUnitSpace.ousUnit_nonneg (min_le_right t s)).trans r)
  exact ⟨_,lt_min ht hs,by simpa only [hz.2] using add_le_add a b⟩
lemma mixed (hz : S.Central z) (i : Inside (x-a)) (j : Inside (x-b)) :
    Inside (x-(S.L z a+S.L (U-z) b)) := by
  have k := hz.paste i j
  rwa [map_sub,map_sub,sub_add_sub_comm,hz.2] at k
end Base.Central

namespace Point
lemma compact (P : V → Prop) (zero : P 0)
    (down : ∀ z w, S.Central z → S.Central w → z ≤ w → P w → P z)
    (join : ∀ z w, S.Central z → S.Central w →
      P (S.L z w) → P (S.L z (U-w)) → P z)
    (cover : ∀ K : Point S, ∀ᶠ z in K.F, P z) : P U := by
  by_contra n
  obtain ⟨K,h⟩ := exists_bad (S := S) (fun v => ¬ P v) n
    (fun z w hz hw l i j => i (down z w hz hw l j))
    (fun z w hz hw k => or_iff_not_imp_left.mpr fun i j => k (join z w hz hw (not_not.mp i) j))
    (not_not.mpr zero)
  obtain ⟨v,a,b⟩ := (h.and (cover K)).exists
  exact a b

lemma detect (i : ∀ K : Point S, K.π x ≤ K.π y) : x ≤ y := by
  have a (t : ℝ) (ht : 0 < t) : x ≤ y+t • U := by
    let P (z : V) := S.L z x ≤ S.L z (y+t • U)
    have z : P U := by
      refine compact (S := S) P (by unfold P; rw [Central.vanish,Central.vanish]) ?_ ?_ ?_
      · intro z w hz hw l m
        unfold P at *
        simpa only [S.nest hw.1 hz.1 l] using S.mono hz.1.1 m
      · intro z w hz hw l r
        unfold P at *
        simpa only [hz.distrib hw] using add_le_add l r
      intro K
      filter_upwards [K.cuts,K.loc (i K) ht] with w hw l
      unfold P
      rwa [map_add,map_smul,S.unit hw.1.1.1]
    simpa only [P,S.idU] using z
  let D := (fun n : ℕ => ((n:ℝ)+1)⁻¹)
  have k : Tendsto D atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa only [D,one_div] using h
  have l : Tendsto (fun n => y+D n • U) atTop (𝓝 y) := by
    simpa using (tendsto_const_nhds (x := y)).add (k.smul_const U)
  exact S.leftLimit l (.of_forall fun n => a _ (by unfold D; positivity))

variable (K : Point S)
lemma wider (hz : K.near z) (hw : S.Central w) (l : z ≤ w) : K.near w :=
  ⟨hw,hz.2.mono fun _ h => h.trans l⟩
lemma part (hz : K.near z) (x : V) : K.π (S.L (U-z) x) = 0 := by
  have m := congrArg K.π (hz.1.2 x)
  rw [map_add,K.trim hz] at m
  exact add_eq_left.mp m

lemma localInside (i : Inside (K.π x)) :
    ∀ᶠ z in K.F, ∃ t : ℝ, 0 < t ∧ t • z ≤ S.L z x := by
  obtain ⟨t,ht,h⟩ := i
  rw [← K.unit,← map_smul] at h
  filter_upwards [K.cuts,K.loc h (half_pos ht)] with z hz l
  rw [map_smul,S.unit hz.1.1.1] at l
  refine ⟨_,half_pos ht,?_⟩
  exact le_of_add_le_add_right (b := (t/2) • z) (by rw [← add_smul,add_halves]; exact l)

lemma localSub (hx : Inside x) (i : Inside (K.π (x-y))) :
    ∀ᶠ z in K.F, Inside (x-S.L z y) := by
  obtain ⟨s,hs,l⟩ := hx
  filter_upwards [K.cuts,K.localInside i] with z hz a
  obtain ⟨t,ht,r⟩ := a
  have j := S.mono hz.1.co.1.1 l
  rw [map_smul,S.unit hz.1.co.1.1] at j
  rw [map_sub] at r
  have u := add_le_add ((smul_smaller hz.1.1.1.1 (min_le_left t s)).trans r)
    ((smul_smaller hz.1.co.1.1.1 (min_le_right t s)).trans j)
  rw [← smul_add,add_sub_cancel,sub_add_eq_add_sub,hz.1.2] at u
  exact ⟨_,lt_min ht hs,u⟩
end Point
end InfiniteReduction
end
