/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under the Apache License, Version 2.0, as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import OneRule.Basic
public import OneRule.Sandwich

/-!
# The textbook rule obeys the five laws

`Twist.textbook_laws`: this holds in every unital C⋆-algebra, so on every complex Hilbert space, in
every dimension.
-/

@[expose] public section

universe u v w

noncomputable section
namespace Twist
open OrderEffects CStarConverse
variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

def sa (x : Eff A) : selfAdjoint A := ⟨x.val, x.property.1.isSelfAdjoint⟩

lemma sa_eff (x : Eff A) : orderEffect (sa x) := ⟨x.property.1, x.property.2⟩
lemma sa_sum (x y w : Eff A) : sum x y = some w ↔ sa x + sa y = sa w :=
  by rw [sum_eq, Subtype.ext_iff]; rfl

/-- The textbook rule obeys the five laws on the effects of every unital C⋆-algebra. -/
theorem textbook_laws : Laws (A := A) textbook := by
  have hc (a b : Eff A) : Compatible textbook a b ↔ Commute a.val b.val :=
    Subtype.ext_iff.trans (criterion a.property.1 b.property.1)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y z w h
    refine sum_eq.mpr ?_
    change sandwich x.val y.val + sandwich x.val z.val = sandwich x.val w.val
    rw [← sum_eq.mp h]
    simp only [sandwich, mul_add, add_mul]
  · intro x
    apply Subtype.ext
    change sandwich (1 : A) x.val = x.val
    rw [sandwich, CFC.sqrt_one, one_mul, mul_one]
  · intro x y h
    exact Subtype.ext (reverseZero x.property.1 y.property.1 (congrArg Subtype.val h))
  · intro x y h
    exact ⟨(hc _ _).mpr ((Commute.one_right x.val).sub_right ((hc x y).mp h)), fun z =>
      Subtype.ext (assoc x.property.1 y.property.1 (congrArg Subtype.val h) z.val)⟩
  · intro z x y hx hy
    have k := (hc z x).mp hx
    have l := (hc z y).mp hy
    have m := (sqrtComm k.symm).symm
    refine ⟨(hc _ _).mpr ((m.mul_right l).mul_right m), fun w h => (hc _ _).mpr ?_⟩
    rw [← sum_eq.mp h]
    exact k.add_right l
end Twist
end
