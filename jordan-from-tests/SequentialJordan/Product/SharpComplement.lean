/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import SequentialJordan.Product.Rules

/-!
# The remaining laws, and complements of sharp effects

`FiveProduct` adds associativity for commuting effects and the law for sums.
-/

@[expose] public section

universe uOct

open Sequential
noncomputable section
namespace Sequential.Reconstruction

structure FiveProduct (V : Type uOct) [OrderUnitSpace V] extends BareProduct V where
  S5 : ∀ a b c, orderEffect a → orderEffect b → orderEffect c → sp a b = sp b a →
    sp a (sp b c) = sp (sp a b) c
  S6_sum : ∀ a b c, orderEffect a → orderEffect b → orderEffect c → orderEffect (b+c) →
    sp a b = sp b a → sp a c = sp c a → sp a (b+c) = sp (b+c) a

variable {V : Type uOct} [OrderUnitSpace V]

private theorem below_one {x y : V} (h : x ≤ y) : Below x y :=
  ⟨1, zero_le_one, by rwa [one_smul]⟩

/-- L7. Take the complement relative to a possibly smaller sharp unit. -/
theorem sharp_complement_in (hnorm : OrderNorm V) (P : BareProduct V)
    {e q : V} (he : P.IsSharp e) (hq : P.IsSharp q) (hle : q ≤ e) :
    P.IsSharp (e - q) ∧ P.sp q (e - q) = 0 ∧ P.sp (e - q) q = 0 := by
  have hpe : e - q ≤ e := OrderUnitSpace.sub_le_self_of_nonneg hq.1.1
  have hp : orderEffect (e - q) := ⟨OrderUnitSpace.sub_nonneg_of_le hle, hpe.trans he.1.2⟩
  have hqe := (sharp_fixes_face hnorm P he hq.1 (below_one hle)).2.1
  have hqp : P.sp q (e - q) = 0 := by
    obtain ⟨L, hL⟩ := left_map hnorm P q hq.1
    rw [← hL.1 _ hp, map_sub, hL.1 _ he.1, hqe, hL.1 _ hq.1, hq.2, sub_self]
  have hpq := P.S4 _ _ hq.1 hp hqp
  refine ⟨⟨hp, ?_⟩, hqp, hpq⟩
  obtain ⟨L, hL⟩ := left_map hnorm P _ hp
  have hpe' := (sharp_fixes_face hnorm P he hp (below_one hpe)).2.1
  rw [← hL.1 _ hp, map_sub, hL.1 _ he.1, hpe', hL.1 _ hq.1, hpq, sub_zero]

end Sequential.Reconstruction
