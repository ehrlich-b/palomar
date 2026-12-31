/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import SequentialJordan.Geometry.Glue
public import SequentialJordan.Jordan.Laws
public import SequentialJordan.Jordan.Spectral
public import SequentialJordan.Product.Setting
public import SequentialJordan.Product.StrictWitness

/-!
# Every setting is a JB-algebra

The two halves give norm symmetry (`sharp_norm_symmetry`), and this gives the JB-algebra
(`jb_of_setting`).
-/

@[expose] public section

universe uOct
open Sequential Sequential.Reconstruction

namespace Whole
variable {V : Type uOct} [OrderUnitSpace V]

def gOfA (T : StepA.Setting V) : InfiniteReduction.Setting V :=
  { toFiveProduct := T.toFiveProduct, complete := T.complete, cone_closed := T.cone_closed,
    order_norm := T.order_norm, SC := T.SC, CC := T.CC }

def aOfC (S : RedC.Setting V) : StepA.Setting V :=
  { toFiveProduct := S.toFiveProduct, complete := S.complete, cone_closed := S.cone_closed,
    order_norm := S.order_norm, SC := S.SC, CC := S.CC }

theorem sharp_norm_symmetry : ∀ (V : Type uOct) [OrderUnitSpace V] (S : RedC.Setting V), S.N := by
  intro V _ S
  exact StepA.Down.halfA (fun W _ T nz => InfiniteReduction.halfB W (gOfA T) nz) V (aOfC S)

/-- The sharp identity gives the JB laws. -/
theorem jb_of_sharp_identity (S : RedC.Setting V) (I : RedC.Identity S.Sharp S.L) : RedC.JB V :=
  RedC.JP.jb_of_identity S I
    ⟨RedC.JP.b2 S.toBase S.SC S.CC,RedC.JP.b4 S.toBase,RedC.JP.b5 S.toBase,
      RedC.JP.c7 S.toBase S.SC S.CC⟩

/-- Every Setting is a monotone sigma-complete Jordan Banach algebra. No hypothesis. -/
theorem jb_of_setting (S : RedC.Setting V) : RedC.JB V ∧ RedC.MonotoneSigma V :=
  ⟨jb_of_sharp_identity S
    (RedC.Facts.identity (S := S.toBase) ⟨S.SC,S.CC,sharp_norm_symmetry V S⟩),
    S.sigma_complete S.SC⟩

end Whole
