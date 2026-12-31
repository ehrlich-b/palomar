/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import SequentialJordan.Geometry.Balance

/-!
# No gap at a point without triples

The symmetry excludes the gap of `SequentialJordan.Product.StrictWitness`.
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
lemma noGapAt (H : Law S) (nt : ¬ Triples K.Q) : S.NoGap := by
  intro e f a l he hf i j
  have u := K.edge he
  have v := K.edge hf
  obtain ⟨g,hg,r,b⟩ := K.state H he he.1 u.nz (fun h => u.co.nz (by rw [h,K.unit,sub_self]))
  obtain ⟨h,hh,s,c⟩ := K.state H he hf.1 v.nz (fun h => v.co.nz (by rw [h,K.unit,sub_self]))
  have m := K.mono i
  have n := K.mono j
  rw [map_smul,b] at m
  rw [c,map_smul] at n
  exact ((scalar_le u.eff.1 u.nz).mp m).trans (((K.geometry H he).symmetry nt v u hh hg s r).trans
    ((scalar_le v.eff.1 v.nz).mp n))
end Point
end InfiniteReduction
end
