/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import SequentialJordan.Product.Setting
public import SequentialJordan.Space.Norm

/-!
# The space as an order unit space

The space with its order unit norm is an `OrderUnitSpace`.
-/

@[expose] public section

universe uOct
noncomputable section
open Sequential Sequential.Reconstruction
namespace Bridge
namespace Ready
variable {W : Type uOct} [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W]
  [Module ℝ W] [IsOrderedModule ℝ W] {u : W}
@[instance_reducible]
def ous (H : Ready u) : OrderUnitSpace W :=
  letI := H.gauge.toNormedAddCommGroup
  letI := H.space
  { ousUnit := u
    ousUnit_nonneg := H.pos
    add_le_add_left := fun _ _ h _ => add_le_add le_rfl h
    smul_nonneg_mono := fun _ hr {_ _} h => smul_le_smul_of_nonneg_left h hr
    archimedean := H.bounds }
theorem order_norm (H : Ready u) : letI := H.ous; OrderNorm W :=
  H.law
end Ready
end Bridge
