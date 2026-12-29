/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under the Apache License, Version 2.0, as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import OneRule.Pair
public import OneRule.Textbook
public import OneRule.Core

/-!
# In infinite dimension the twisted rules break the fourth law

By `Twist.pair` and `Twist.core`, no twisted rule with `t ≠ 0` obeys the laws on `ℓ² ⊕ ℓ²`
(`Twist.fails_S4`, `Twist.infinite`).
-/

@[expose] public section

universe u v w

noncomputable section
namespace Twist
open ComplexStarModule
variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

lemma extend {L R : A} (h : ∀ c : Eff A, L*c.val*star L = R*c.val*star R) :
    ∀ c : A, L*c*star L = R*c*star R := by
  have pos (c : A) (hc : 0 ≤ c) : L*c*star L = R*c*star R := by
    by_cases he : c = 0
    · simp [he]
    have hp := norm_pos_iff.mpr he
    have hu : ‖‖c‖⁻¹ • c‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
    have hk := smul_nonneg (inv_nonneg.mpr hp.le) hc
    have e := h ⟨_, hk, (CStarAlgebra.norm_le_one_iff_of_nonneg _ hk).mp hu⟩
    simp only [mul_smul_comm, smul_mul_assoc] at e
    exact smul_right_injective A (inv_ne_zero hp.ne') e
  have herm (c : A) (hc : IsSelfAdjoint c) : L*c*star L = R*c*star R := by
    have k := ((CStarConverse.normBounds hc (norm_nonneg _)).mp le_rfl).1
    have e := pos (‖c‖ • (1 : A) + c) (neg_le_iff_add_nonneg'.mp k)
    rw [mul_add, add_mul, mul_add, add_mul, pos _ (smul_nonneg (norm_nonneg _) zero_le_one)] at e
    exact add_left_cancel e
  intro c
  rw [← realPart_add_I_smul_imaginaryPart c, mul_add, add_mul, mul_add, add_mul,
    mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, herm _ (ℜ c).property,
    herm _ (ℑ c).property]

theorem from_pair {t : ℝ} (hp : HasPair t) :
    ¬ (∀ x y : Eff (Op Two), Compatible (twist t) x y →
      ∀ c, twist t x (twist t y c) = twist t (twist t x y) c) := by
  obtain ⟨a, b, ha, ua, hb, ub, normal, ne⟩ := hp
  let x : Eff (Op Two) := ⟨a, ha.nonneg, ua⟩
  let y : Eff (Op Two) := ⟨b, hb.nonneg, ub⟩
  have e : twist t x y = twist t y x :=
    Subtype.ext ((compat_iff t ha.nonneg hb.nonneg).mpr normal)
  intro s4
  apply ne
  apply core Two t ha hb
  apply extend
  intro c
  have k := (s4 x y e) c
  rw [e, ← (s4 y x e.symm) c] at k
  have eq : act t a (act t b c.val) = act t b (act t a c.val) :=
    congrArg (fun w : Eff (Op Two) => w.val) k
  simpa only [act, star_mul, mul_assoc] using eq
end Twist
end

namespace Twist

/-- In infinite dimension the twisted rule with `t ≠ 0` breaks the associative part of S4. -/
theorem fails_S4 (t : ℝ) (ht : t ≠ 0) :
    ¬ (∀ x y : Eff (Op Two), Compatible (twist t) x y →
      Compatible (twist t) x (compl y) ∧ ∀ c, twist t x (twist t y c) = twist t (twist t x y) c) :=
  fun h => from_pair (pair t ht) (fun x y e => (h x y e).2)

/-- In infinite dimension the twisted rule with `t ≠ 0` doesn't obey the five laws. -/
theorem infinite (t : ℝ) (ht : t ≠ 0) : ¬ Laws (A := Op Two) (twist t) :=
  fun h => fails_S4 t ht h.S4

end Twist
