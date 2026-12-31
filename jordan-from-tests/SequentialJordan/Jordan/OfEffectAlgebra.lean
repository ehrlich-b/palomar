/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import SequentialJordan.Jordan.Main
public import SequentialJordan.Space.Transport

/-!
# The theorem for effect algebras

Limits of sequences are enough: a sequential effect algebra with scalars and the laws `Sigma` is the whole
interval `[0,1]` of a JB-algebra, and its product is carried over (`jordan`).
-/

@[expose] public section

universe uOct
noncomputable section
open TauCeti TauCeti.EffectAlgebra TauCeti.SequentialEffectAlgebra
open Sequential Sequential.Reconstruction
namespace Bridge

/-- The form with the fewest assumptions: `p` is any product with the laws `Rules`, infima of decreasing
sequences exist, and commutation passes to them. -/
theorem jordan_weak {E : Type uOct} [EffectAlgebra E] [Action E]
    (p : E → E → E) (R : Rules p) (sc : CountableInf E) (cc : DownCC p) :
    ∃ (W : Type uOct) (_ : OrderUnitSpace W)
      (i : E ≃ Set.Icc (0:W) (orderUnit W)) (S : RedC.Setting W),
      Fits (orderUnit W) (fun x => (i x).val) ∧
      (∀ x y, (i (p x y)).val = S.sp (i x).val (i y).val) ∧
      RedC.JB W ∧ RedC.MonotoneSigma W := by
  let H := ready sc
  let _ : OrderUnitSpace (V E) := H.ous
  have h : Fits (orderUnit (V E)) (V.emb (E:=E)) := (algebraic E).1
  let S := h.setting H.order_norm R sc cc
  exact ⟨V E,H.ous,h.equiv,S,h,fun x y => (h.product p x y).symm,Whole.jb_of_setting S⟩

/-- `jordan` without the assumption that `x ∘ ·` keeps infima of decreasing sequences. -/
theorem jordan_no_normal (E : Type uOct) [SequentialEffectAlgebra E] [Action E]
    (sc : CountableInf E) (cc : DownCC (seqProd (E:=E))) :
    ∃ (W : Type uOct) (_ : OrderUnitSpace W)
      (i : E ≃ Set.Icc (0:W) (orderUnit W)) (S : RedC.Setting W),
      Fits (orderUnit W) (fun x => (i x).val) ∧
      (∀ x y, (i (seqProd x y)).val = S.sp (i x).val (i y).val) ∧
      RedC.JB W ∧ RedC.MonotoneSigma W :=
  jordan_weak _ (printedRules E) sc cc

/-- **Every convex σ-sequential effect algebra is the interval `[0,1]` of a JB-algebra**, with the given
product. The assumptions are those of van de Wetering, arXiv:1803.08453, Definitions 2.1 to 2.4. -/
theorem jordan (E : Type uOct) [SequentialEffectAlgebra E] [Action E]
    (σ : Sigma (seqProd (E:=E))) :
    ∃ (W : Type uOct) (_ : OrderUnitSpace W)
      (i : E ≃ Set.Icc (0:W) (orderUnit W)) (S : RedC.Setting W),
      Fits (orderUnit W) (fun x => (i x).val) ∧
      (∀ x y, (i (seqProd x y)).val = S.sp (i x).val (i y).val) ∧
      RedC.JB W ∧ RedC.MonotoneSigma W :=
  jordan_no_normal E σ.infs σ.closed

end Bridge
