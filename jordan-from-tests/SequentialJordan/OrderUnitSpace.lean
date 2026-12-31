/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Topology.Algebra.Order.Archimedean
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Topology.Order.Real

/-!
# Order unit spaces

A real normed space with a partial order, a positive unit, and a multiple of the unit above every element.
The class doesn't ask that the norm is the order unit norm. Where that is needed it is the separate
condition `OrderNorm` in `SequentialJordan.Product.Rules`.
-/

@[expose] public section

universe uOct

/-- An ordered real normed space with an order unit. -/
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
  /-- Every element lies below some multiple `r • 1` with `r ≥ 0`. This is weaker than the usual
  Archimedean condition, despite the name. -/
  archimedean : ∀ a : V, ∃ r : ℝ, 0 ≤ r ∧ a ≤ r • ousUnit

namespace OrderUnitSpace

variable {V : Type*} [OrderUnitSpace V]

scoped notation "𝟙" => OrderUnitSpace.ousUnit (V := _)

-- Ordered group lemmas derived from add_le_add_left

theorem add_le_add_right' {a b : V} (h : a ≤ b) (c : V) : a + c ≤ b + c := by
  rw [add_comm a c, add_comm b c]
  exact add_le_add_left a b h c

theorem neg_le_neg {a b : V} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_right' h (-b)
  rw [add_neg_cancel] at h1
  have h2 := add_le_add_right' h1 (-a)
  simp [add_assoc, zero_add] at h2
  exact h2

theorem neg_nonneg_of_nonpos {a : V} (h : a ≤ 0) : (0 : V) ≤ -a := by
  have := neg_le_neg h
  simp at this
  exact this

theorem neg_nonpos_of_nonneg {a : V} (h : (0 : V) ≤ a) : -a ≤ 0 := by
  have := neg_le_neg h
  simp at this
  exact this

theorem sub_nonneg_of_le {a b : V} (h : a ≤ b) : (0 : V) ≤ b - a := by
  have h1 := add_le_add_right' h (-a)
  rw [add_neg_cancel] at h1
  rwa [sub_eq_add_neg]

theorem sub_le_self_of_nonneg {b : V} {a : V} (h : (0 : V) ≤ a) : b - a ≤ b := by
  rw [sub_eq_add_neg]
  have h1 : -a ≤ 0 := neg_nonpos_of_nonneg h
  have h2 := add_le_add_left (-a) (0 : V) h1 b
  rwa [add_zero] at h2

theorem le_add_of_nonneg_right {a b : V} (h : (0 : V) ≤ b) : a ≤ a + b := by
  have h1 := add_le_add_left (0 : V) b h a
  rw [add_zero] at h1
  exact h1

-- Effect space

/-- An effect is an element `a` with `0 ≤ a ≤ 𝟙`. -/
def IsEffect (a : V) : Prop := (0 : V) ≤ a ∧ a ≤ 𝟙

/-- The converse of `sub_nonneg_of_le`: a nonnegative difference gives an inequality. -/
theorem le_of_sub_nonneg {a b : V} (h : (0 : V) ≤ b - a) : a ≤ b := by
  have h1 := add_le_add_left 0 (b - a) h a
  rw [add_zero, add_sub_cancel] at h1
  exact h1

/-- Subtracting a fixed element preserves order. -/
theorem sub_le_sub_right' {a b : V} (h : a ≤ b) (c : V) : a - c ≤ b - c := by
  refine le_of_sub_nonneg ?_
  have hrw : (b - c) - (a - c) = b - a := by abel
  rw [hrw]
  exact sub_nonneg_of_le h

/-- Subtracting from a fixed element reverses order. -/
theorem sub_le_sub_left' {a b : V} (h : a ≤ b) (c : V) : c - b ≤ c - a := by
  refine le_of_sub_nonneg ?_
  have hrw : (c - a) - (c - b) = b - a := by abel
  rw [hrw]
  exact sub_nonneg_of_le h

/-- A nonpositive difference gives an inequality. -/
theorem le_of_sub_nonpos {a b : V} (h : a - b ≤ 0) : a ≤ b := by
  refine le_of_sub_nonneg ?_
  have h1 : (0 : V) ≤ -(a - b) := neg_nonneg_of_nonpos h
  have hrw : -(a - b) = b - a := by abel
  rwa [hrw] at h1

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

/-- The orthocomplement `𝟙 - a` of an effect is an effect. -/
theorem IsEffect.ortho {a : V} (h : IsEffect a) :
    IsEffect (𝟙 - a) :=
  ⟨sub_nonneg_of_le h.2, sub_le_self_of_nonneg h.1⟩

/-- Two effects are orthogonal if `a + b ≤ 𝟙`. -/
def AreOrthogonal (a b : V) : Prop := a + b ≤ 𝟙

/-- A sharp effect (projective unit) is an effect `p` with no nonzero
    effect below both `p` and `𝟙 - p`. -/
def IsSharp (p : V) : Prop :=
  IsEffect p ∧ ∀ (a : V), IsEffect a → a ≤ p → a ≤ 𝟙 - p → a = 0

/-- Sum of nonneg elements is nonneg. -/
theorem add_nonneg {a b : V} (ha : (0 : V) ≤ a) (hb : (0 : V) ≤ b) :
    (0 : V) ≤ a + b :=
  le_trans ha (le_add_of_nonneg_right hb)

/-- Addition of effects whose sum is bounded. -/
theorem IsEffect.add_of_le_unit {a b : V} (ha : IsEffect a) (hb : IsEffect b)
    (hab : a + b ≤ 𝟙) : IsEffect (a + b) :=
  ⟨add_nonneg ha.1 hb.1, hab⟩

/-! ## The effects span, and linear maps are determined on them

Both follow from the bounds by multiples of the unit alone. The norm isn't used. -/

/-- Nonnegative scalars preserve nonnegativity. -/
theorem smul_nonneg' {r : ℝ} (hr : 0 ≤ r) {a : V} (ha : (0 : V) ≤ a) :
    (0 : V) ≤ r • a := by
  have h := smul_nonneg_mono r hr ha
  rwa [smul_zero] at h

/-- A scalar in `[0,1]` times an effect is an effect. -/
theorem isEffect_smul {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {a : V} (ha : IsEffect a) :
    IsEffect (r • a) := by
  refine ⟨smul_nonneg' hr0 ha.1, ?_⟩
  calc r • a ≤ (1 : ℝ) • a := smul_le_smul_of_le_of_nonneg hr1 ha.1
    _ = a := one_smul ℝ a
    _ ≤ 𝟙 := ha.2

/-- A scalar in `[0,1]` times the unit is an effect. -/
theorem isEffect_smul_unit {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    IsEffect (r • (𝟙 : V)) :=
  isEffect_smul hr0 hr1 isEffect_unit

/-- **The spanning clause.**  The effects span the whole space.  Proof from
order-unit boundedness only: bound `x` above by `r • 𝟙` and `-x` above by `s • 𝟙`, so
that `x + s • 𝟙` is nonnegative and below `(r+s) • 𝟙`; rescaling by
`c = r + s + 1 > 0` lands it in the effects, and `x = c • (that) - s • 𝟙` with `𝟙`
itself an effect. -/
theorem span_isEffect_eq_top :
    Submodule.span ℝ {a : V | IsEffect a} = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨r, hr0, hr⟩ := archimedean x
  obtain ⟨s, hs0, hs⟩ := archimedean (-x)
  set c : ℝ := r + s + 1 with hc
  have hcpos : (0 : ℝ) < c := by positivity
  -- `x + s • 𝟙` is nonnegative
  have hxs_nonneg : (0 : V) ≤ x + s • 𝟙 := by
    have h := add_le_add_left (-x) (s • 𝟙) hs x
    rwa [add_neg_cancel] at h
  -- and bounded by `c • 𝟙`
  have hxs_le : x + s • 𝟙 ≤ c • (𝟙 : V) := by
    calc x + s • 𝟙 ≤ r • 𝟙 + s • 𝟙 := add_le_add_right' hr _
      _ = (r + s) • (𝟙 : V) := (add_smul r s 𝟙).symm
      _ ≤ c • (𝟙 : V) :=
          smul_le_smul_of_le_of_nonneg (by rw [hc]; linarith) ousUnit_nonneg
  -- so its `c`-rescaling is an effect
  have hy : IsEffect (c⁻¹ • (x + s • 𝟙)) := by
    refine ⟨smul_nonneg' (le_of_lt (inv_pos.mpr hcpos)) hxs_nonneg, ?_⟩
    have h := smul_nonneg_mono c⁻¹ (le_of_lt (inv_pos.mpr hcpos)) hxs_le
    rwa [smul_smul, inv_mul_cancel₀ (ne_of_gt hcpos), one_smul] at h
  -- and `x` is a combination of it and the unit
  have hx : x = c • (c⁻¹ • (x + s • 𝟙)) - s • 𝟙 := by
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hcpos), one_smul]
    abel
  rw [hx]
  exact Submodule.sub_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span hy))
    (Submodule.smul_mem _ _ (Submodule.subset_span isEffect_unit))

/-- **The extensionality clause.**  Two linear maps agreeing on the effects are
equal.  This is what the spanning property is normally put to use for. -/
theorem linearMap_eq_of_eq_on_effects {W : Type*} [AddCommGroup W] [Module ℝ W]
    (f g : V →ₗ[ℝ] W) (h : ∀ a : V, IsEffect a → f a = g a) : f = g :=
  LinearMap.ext_on span_isEffect_eq_top (fun a ha => h a ha)

end OrderUnitSpace

namespace Sequential

variable {V : Type uOct} [OrderUnitSpace V]
def orderEffect (a : V) : Prop := OrderUnitSpace.IsEffect a
abbrev orderUnit (V : Type uOct) [OrderUnitSpace V] : V := OrderUnitSpace.ousUnit

end Sequential
