/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under the Apache License, Version 2.0, as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import OneRule.Compatible

/-!
# Dimension 0 and 1

All operators commute, so a rule that obeys the laws is the product `a b` (`Twist.BH.unique_line`).
-/

@[expose] public section

universe u
noncomputable section
namespace Twist.BH

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- In dimension 0 or 1 every operator is a number, so any two commute. -/
lemma commute_line [FiniteDimensional ℂ H] (h : Module.finrank ℂ H ≤ 1) (a b : Op H) :
    Commute a b := by
  obtain ⟨v, hv⟩ := finrank_le_one_iff.mp h
  have scalar (c : Op H) : ∃ r : ℂ, ∀ w, c w = r • w := by
    obtain ⟨r, hr⟩ := hv (c v)
    refine ⟨r, fun w => ?_⟩
    obtain ⟨t, rfl⟩ := hv w
    rw [map_smul, ← hr, smul_comm]
  obtain ⟨r, hr⟩ := scalar a
  obtain ⟨t, ht⟩ := scalar b
  apply ContinuousLinearMap.ext
  intro w
  change a (b w) = b (a w)
  rw [ht w, map_smul, hr w, map_smul, ht w, smul_comm]

/-- In dimension 0 or 1 the laws leave only the product `a * b`, which is the textbook rule. -/
theorem unique_line [FiniteDimensional ℂ H] (h : Module.finrank ℂ H ≤ 1)
    {s : Eff (Op H) → Eff (Op H) → Eff (Op H)} (hs : Laws s) : s = textbook := by
  have product (r : Eff (Op H) → Eff (Op H) → Eff (Op H)) (l : Laws r) (a b : Eff (Op H)) :
      (r a b).val = a.val * b.val := by
    obtain ⟨X, _, e, _, k⟩ := shape l a
    rw [k b, mul_assoc, (commute_line h b.val (star X)).eq, ← mul_assoc, e]
  funext a b
  exact Subtype.ext ((product s hs a b).trans (product textbook (textbook_laws (A := Op H)) a b).symm)

end Twist.BH
end
