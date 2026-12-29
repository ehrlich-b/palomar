/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under the Apache License, Version 2.0, as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Measure `a`, then `b`: five laws leave only one rule, `√a · b · √a`, in infinite dimension

A yes-or-no question about a quantum system with Hilbert space `H` is described by an *effect*: a
bounded operator `a` on `H` with `0 ≤ a ≤ 1`. In the state `v`, a unit vector, the answer is yes
with probability `⟪v, a v⟫`. "First `a`, then `b`, and yes both times" is again such a question, so
it has an effect `a ∘ b` too. The textbook takes `a ∘ b = √a · b · √a`. Which laws force this?

The theorem at the end takes five laws (the axioms of a *sequential product*, due to Gudder and
Greechie) and answers: they force it if `H` is infinite-dimensional or has dimension 0 or 1, and in
no other dimension. `H` is any complex Hilbert space, separable or not. Nothing else is assumed of
a rule, not even that it is continuous.
-/

@[expose] public section

noncomputable section

namespace SequentialProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An effect: a bounded complex-linear operator `a` on `H` with `0 ≤ a ≤ 1`, where `a ≤ b` means
that `b - a` is a positive operator. Below, `a.1` is the operator of the effect `a`. -/
abbrev Effect (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :=
  {a : H →L[ℂ] H // 0 ≤ a ∧ a ≤ 1}

/-- A rule gives an effect `r a b`, written `a ∘ b` in the comments, to all effects `a` and `b`. -/
abbrev Rule (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :=
  Effect H → Effect H → Effect H

/-- The order of `a` and `b` doesn't matter: `a ∘ b = b ∘ a`. -/
def Compatible (r : Rule H) (a b : Effect H) : Prop :=
  r a b = r b a

/-- The five laws for a rule. -/
structure FiveLaws (r : Rule H) : Prop where
  /-- **S1.** If `b + c` is an effect `s`, then `a ∘ b + a ∘ c = a ∘ (b + c)`. -/
  add : ∀ a b c s : Effect H, b.1 + c.1 = s.1 → (r a b).1 + (r a c).1 = (r a s).1
  /-- **S2.** A first question `e = 1` that always gets a yes changes nothing: `1 ∘ b = b`. -/
  one : ∀ e b : Effect H, e.1 = 1 → r e b = b
  /-- **S3.** If two yeses are impossible in one order, they are impossible in the other: if
  `a ∘ b = 0`, then `b ∘ a = 0`. -/
  zero : ∀ a b : Effect H, (r a b).1 = 0 → (r b a).1 = 0
  /-- **S4.** If the order of `a` and `b` doesn't matter, then neither does the order of `a` and
  `1 - b` (called `b'` here), and `a ∘ (b ∘ c) = (a ∘ b) ∘ c` for every `c`. -/
  compatible : ∀ a b : Effect H, Compatible r a b →
    (∀ b' : Effect H, b.1 + b'.1 = 1 → Compatible r a b') ∧
      ∀ c : Effect H, r a (r b c) = r (r a b) c
  /-- **S5.** If the order of `c` and `a` doesn't matter, nor that of `c` and `b`, then neither does
  the order of `c` and `a ∘ b`, nor that of `c` and `a + b` if `a + b` is an effect `s`. -/
  closed : ∀ c a b : Effect H, Compatible r c a → Compatible r c b →
    Compatible r c (r a b) ∧ ∀ s : Effect H, a.1 + b.1 = s.1 → Compatible r c s

/-- The textbook rule `a ∘ b = √a · b · √a`, where `√a` is the positive square root of `a`. The
last three lines prove that this is an effect again. -/
def squareRootRule : Rule H := fun a b =>
  ⟨CFC.sqrt a.1 * b.1 * CFC.sqrt a.1,
    (CFC.sqrt_nonneg a.1).isSelfAdjoint.conjugate_nonneg b.2.1,
    ((CFC.sqrt_nonneg a.1).isSelfAdjoint.conjugate_le_conjugate b.2.2).trans
      (by rw [mul_one, CFC.sqrt_mul_sqrt_self a.1 a.2.1]; exact a.2.2)⟩

/-- **The theorem.** On every complex Hilbert space `H` the textbook rule obeys the five laws. It is
the only rule that obeys them if and only if the dimension of `H` is infinite, 0 or 1. -/
theorem squareRootRule_only_iff :
    FiveLaws (squareRootRule : Rule H) ∧
      ((∀ r : Rule H, FiveLaws r → r = squareRootRule) ↔
        ¬ FiniteDimensional ℂ H ∨ Module.finrank ℂ H ≤ 1) :=
  sorry

end SequentialProduct
