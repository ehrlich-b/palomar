/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under the Apache License, Version 2.0, as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.Linarith

/-!
# Order unit spaces

A real vector space with a compatible partial order, a norm and a distinguished element, the unit,
such that every element lies below a multiple of the unit. The self-adjoint bounded operators with
the unit `1` are the example used here. The norm and the order are not linked by this definition.
-/

@[expose] public section

universe u

noncomputable section

/-- A real normed space with a compatible partial order and an order unit. -/
class OrderUnitSpace (V : Type*) extends
    NormedAddCommGroup V,
    NormedSpace ℝ V,
    PartialOrder V where
  /-- Addition respects order on the left. -/
  add_le_add_left : ∀ (a b : V), a ≤ b → ∀ c, c + a ≤ c + b
  /-- The order unit. -/
  ousUnit : V
  /-- Nonneg scalar mult is monotone. -/
  smul_nonneg_mono : ∀ (r : ℝ), 0 ≤ r → ∀ {a b : V}, a ≤ b → r • a ≤ r • b
  /-- The order unit is positive. -/
  ousUnit_nonneg : (0 : V) ≤ ousUnit
  /-- Every element lies below a nonnegative multiple of the unit. -/
  archimedean : ∀ a : V, ∃ r : ℝ, 0 ≤ r ∧ a ≤ r • ousUnit

namespace OrderUnitSpace

variable {V : Type*} [OrderUnitSpace V]

scoped notation "𝟙" => OrderUnitSpace.ousUnit (V := _)

theorem add_le_add_right' {a b : V} (h : a ≤ b) (c : V) : a + c ≤ b + c := by
  rw [add_comm a c, add_comm b c]
  exact add_le_add_left a b h c

theorem neg_le_neg {a b : V} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_right' h (-b)
  rw [add_neg_cancel] at h1
  have h2 := add_le_add_right' h1 (-a)
  simp [add_assoc] at h2
  exact h2

theorem sub_nonneg_of_le {a b : V} (h : a ≤ b) : (0 : V) ≤ b - a := by
  have h1 := add_le_add_right' h (-a)
  rw [add_neg_cancel] at h1
  rwa [sub_eq_add_neg]

theorem le_add_of_nonneg_right {a b : V} (h : (0 : V) ≤ b) : a ≤ a + b := by
  have h1 := add_le_add_left (0 : V) b h a
  rw [add_zero] at h1
  exact h1

/-- An effect is an element `a` with `0 ≤ a ≤ 𝟙`. -/
def IsEffect (a : V) : Prop := (0 : V) ≤ a ∧ a ≤ 𝟙

/-- The converse of `sub_nonneg_of_le`: a nonnegative difference gives an inequality. -/
theorem le_of_sub_nonneg {a b : V} (h : (0 : V) ≤ b - a) : a ≤ b := by
  have h1 := add_le_add_left 0 (b - a) h a
  rw [add_zero, add_sub_cancel] at h1
  exact h1

/-- On a nonnegative element, a larger scalar gives a larger multiple. -/
theorem smul_le_smul_of_le_of_nonneg {r s : ℝ} (hrs : r ≤ s) {a : V}
    (ha : (0 : V) ≤ a) : r • a ≤ s • a := by
  apply le_of_sub_nonneg
  rw [← sub_smul]
  have h := smul_nonneg_mono (s - r) (by linarith) ha
  rwa [smul_zero] at h

theorem isEffect_zero : IsEffect (0 : V) :=
  ⟨le_refl 0, ousUnit_nonneg⟩

theorem isEffect_unit : IsEffect (𝟙 : V) :=
  ⟨ousUnit_nonneg, le_refl 𝟙⟩

/-- Sum of nonneg elements is nonneg. -/
theorem add_nonneg {a b : V} (ha : (0 : V) ≤ a) (hb : (0 : V) ≤ b) :
    (0 : V) ≤ a + b :=
  le_trans ha (le_add_of_nonneg_right hb)

/-- Nonnegative scalars preserve nonnegativity. -/
theorem smul_nonneg' {r : ℝ} (hr : 0 ≤ r) {a : V} (ha : (0 : V) ≤ a) :
    (0 : V) ≤ r • a := by
  have h := smul_nonneg_mono r hr ha
  rwa [smul_zero] at h

end OrderUnitSpace

namespace OrderEffects
variable {V : Type u} [OrderUnitSpace V]

/-- An effect of an order unit space. -/
def orderEffect (a : V) : Prop := OrderUnitSpace.IsEffect a

/-- The unit, with the space as an explicit argument. -/
abbrev orderUnit (V : Type u) [OrderUnitSpace V] : V := OrderUnitSpace.ousUnit

/-- The norm is the one given by the order: the least `r` with `-r ≤ x ≤ r`. -/
def OrderNorm (V : Type u) [OrderUnitSpace V] : Prop :=
  ∀ x : V, ∀ r : ℝ, 0 ≤ r →
    (‖x‖ ≤ r ↔ -(r • orderUnit V) ≤ x ∧ x ≤ r • orderUnit V)

end OrderEffects

end
