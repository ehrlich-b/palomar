/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under the Apache License, Version 2.0, as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import OneRule.AllSpaces
import OneRule.FiniteSpace
import OneRule.Line

/-!
# Five laws leave only one rule, `√a · b · √a`, in infinite dimension: the proof

The definitions are those of `Challenge.lean`, word for word. The work is done in the library
`OneRule`. This file translates its results into those definitions and puts them together:

* `fiveLaws_iff_eq_squareRootRule`: infinite dimension;
* `eq_squareRootRule_of_three_laws`: there S1, S2 and S4 are enough;
* `exists_twisted_rule`: finite dimension at least 2;
* `eq_squareRootRule_of_finrank_le_one`: dimension 0 or 1;
* `squareRootRule_only_iff`: **the theorem**, the statement of `Challenge.lean`;
* `existsUnique_fiveLaws_iff`: the same with "exactly one rule".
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

/-! ## The link to the library

`OneRule` states the same five laws for the effects of any C⋆-algebra, with a sum of effects that
may be undefined (`Twist.Laws`). For bounded operators the two lists agree. -/

private theorem laws_iff (r : Rule H) : FiveLaws r ↔ Twist.Laws (A := H →L[ℂ] H) r := by
  constructor
  · intro h
    exact
      { S1 := fun x y z w k => Twist.sum_eq.mpr (h.add x y z w (Twist.sum_eq.mp k))
        S2 := fun x => h.one _ x rfl
        S3 := fun x y e => Subtype.ext (h.zero x y (congrArg Subtype.val e))
        S4 := fun x y c =>
          ⟨(h.compatible x y c).1 (Twist.compl y) (add_sub_cancel _ _), (h.compatible x y c).2⟩
        S5 := fun z x y c d =>
          ⟨(h.closed z x y c d).1, fun w k => (h.closed z x y c d).2 w (Twist.sum_eq.mp k)⟩ }
  · intro l
    exact
      { add := fun a b c s k => Twist.sum_eq.mp (l.S1 a b c s (Twist.sum_eq.mpr k))
        one := fun e b he => by
          have k : e = Twist.one (A := H →L[ℂ] H) := Subtype.ext he
          rw [k]
          exact l.S2 b
        zero := fun a b e => congrArg Subtype.val (l.S3 a b (Subtype.ext e))
        compatible := fun a b c => ⟨fun b' k => by
          have e : b' = Twist.compl (A := H →L[ℂ] H) b := Subtype.ext (eq_sub_of_add_eq' k)
          rw [e]
          exact (l.S4 a b c).1, (l.S4 a b c).2⟩
        closed := fun c a b d e =>
          ⟨(l.S5 c a b d e).1, fun s k => (l.S5 c a b d e).2 s (Twist.sum_eq.mpr k)⟩ }

private theorem squareRootRule_laws : FiveLaws (squareRootRule : Rule H) :=
  (laws_iff _).mpr Twist.textbook_laws

/-! ## Dimension by dimension -/

/-- **Infinite dimension.** A rule on a Hilbert space of infinite dimension obeys the five laws if
and only if it is the textbook rule. -/
theorem fiveLaws_iff_eq_squareRootRule (infinite : ¬ FiniteDimensional ℂ H) (r : Rule H) :
    FiveLaws r ↔ r = squareRootRule := by
  have : Fact (¬ FiniteDimensional ℂ H) := ⟨infinite⟩
  exact ⟨fun l => Twist.BH.unique_all ((laws_iff r).mp l), fun e => e ▸ squareRootRule_laws⟩

/-- **Infinite dimension, three laws.** There S1, S2 and S4 leave only the textbook rule, and S3 and
S5 follow from them. -/
theorem eq_squareRootRule_of_three_laws (infinite : ¬ FiniteDimensional ℂ H) (r : Rule H)
    (add : ∀ a b c s : Effect H, b.1 + c.1 = s.1 → (r a b).1 + (r a c).1 = (r a s).1)
    (one : ∀ e b : Effect H, e.1 = 1 → r e b = b)
    (compatible : ∀ a b : Effect H, Compatible r a b →
      (∀ b' : Effect H, b.1 + b'.1 = 1 → Compatible r a b') ∧
        ∀ c : Effect H, r a (r b c) = r (r a b) c) :
    r = squareRootRule := by
  have : Fact (¬ FiniteDimensional ℂ H) := ⟨infinite⟩
  have three : Twist.BH.Three (A := H →L[ℂ] H) r :=
    { S1 := fun x y z w k => Twist.sum_eq.mpr (add x y z w (Twist.sum_eq.mp k))
      S2 := fun x => one _ x rfl
      S4 := fun x y c =>
        ⟨(compatible x y c).1 (Twist.compl y) (add_sub_cancel _ _), (compatible x y c).2⟩ }
  exact Twist.BH.all_three three

/-- For positive `a`, apply `x ↦ xʷ` when it is continuous on the spectrum, as it is in
finite dimension or for `0 < w.re`. At zero the scalar value is zero for `w ≠ 0`.
Outside the domain of continuous functional calculus, `cfc` returns zero. -/
def power (a : H →L[ℂ] H) (w : ℂ) : H →L[ℂ] H :=
  cfc (fun x : ℂ => x ^ w) a

/-- **Finite dimension at least 2.** For every real number `t ≠ 0` the twisted rule
`a ∘ b = a^(1/2 + i t) · b · a^(1/2 - i t)` obeys the five laws, and it is not the textbook rule. -/
theorem exists_twisted_rule (finite : FiniteDimensional ℂ H) (two : 2 ≤ Module.finrank ℂ H)
    (t : ℝ) (ht : t ≠ 0) :
    ∃ r : Rule H, FiveLaws r ∧ r ≠ squareRootRule ∧ ∀ a b : Effect H,
      (r a b).1 = power a.1 (1 / 2 + t * Complex.I) * b.1 * power a.1 (1 / 2 - t * Complex.I) := by
  obtain ⟨laws, ne⟩ := Dimension.finite_witness H two t ht
  refine ⟨Twist.twist (A := H →L[ℂ] H) t, (laws_iff _).mpr laws, ne, fun a b => ?_⟩
  have e : star (Twist.z t) = 1 / 2 - t * Complex.I := by
    apply Complex.ext <;> simp [Twist.z]
  have k := Twist.conjugate_power (A := H →L[ℂ] H) t a.2.1
  rw [e] at k
  change Twist.power t a.1 * b.1 * star (Twist.power t a.1) = _
  rw [k]
  rfl

/-- **Dimension 0 or 1.** Only the textbook rule obeys the five laws. -/
theorem eq_squareRootRule_of_finrank_le_one (finite : FiniteDimensional ℂ H)
    (small : Module.finrank ℂ H ≤ 1) {r : Rule H} (laws : FiveLaws r) : r = squareRootRule :=
  Twist.BH.unique_line small ((laws_iff r).mp laws)

/-! ## The theorem -/

/-- **The theorem.** On every complex Hilbert space `H` the textbook rule obeys the five laws. It is
the only rule that obeys them if and only if the dimension of `H` is infinite, 0 or 1. -/
theorem squareRootRule_only_iff :
    FiveLaws (squareRootRule : Rule H) ∧
      ((∀ r : Rule H, FiveLaws r → r = squareRootRule) ↔
        ¬ FiniteDimensional ℂ H ∨ Module.finrank ℂ H ≤ 1) := by
  refine ⟨squareRootRule_laws, fun only => ?_, fun h r laws => ?_⟩
  · by_contra! h
    obtain ⟨r, laws, ne, _⟩ := exists_twisted_rule h.1 h.2 1 one_ne_zero
    exact ne (only r laws)
  · by_cases finite : FiniteDimensional ℂ H
    · exact eq_squareRootRule_of_finrank_le_one finite
        (h.resolve_left (not_not_intro finite)) laws
    · exact (fiveLaws_iff_eq_squareRootRule finite r).mp laws

/-- The same said with one symbol: exactly one rule obeys the five laws if and only if the dimension
of `H` is infinite, 0 or 1. -/
theorem existsUnique_fiveLaws_iff :
    (∃! r : Rule H, FiveLaws r) ↔ ¬ FiniteDimensional ℂ H ∨ Module.finrank ℂ H ≤ 1 := by
  rw [← (squareRootRule_only_iff (H := H)).2]
  constructor
  · rintro ⟨r, _, only⟩ s laws
    exact (only s laws).trans (only _ squareRootRule_laws).symm
  · exact fun only => ⟨squareRootRule, squareRootRule_laws, only⟩

end SequentialProduct
