module

public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.TensorProduct.Basic
import TwoCopies.Focused

/-!
# When two independent copies force complex matrices

A test with a yes or no outcome is described by an effect. The sequential product
of two effects describes getting yes on the first test and then yes on the second.
The order of these tests can matter.

Suppose a finite-dimensional system admits a joint system of the same kind with
a copy of itself. Local tomography here means that the whole joint space is the
real algebraic tensor product. Local tests give joint tests, and doing two joint
tests in sequence on product inputs amounts to doing them separately on each copy.
The joint order, norm and product are allowed to vary.

Then the original observables can be represented exactly by tuples of Hermitian
complex matrices. The representation preserves the unit, positivity in both
directions and the square of every effect. Scalar blocks include classical outcomes.
This does not determine the sequential product of two different effects.

John van de Wetering, *Sequential Product Spaces are Jordan Algebras*,
arXiv:1803.11139v3, Theorem 3, with Definitions 1, 2 and 4.
-/

@[expose] public section

noncomputable section
open scoped TensorProduct

namespace LocalTomography

/-- A real Archimedean order-unit space with its order-unit norm.
Applying the bound to both `x` and `-x` gives a two-sided bound. -/
class SystemSpace (V : Type) extends NormedAddCommGroup V, NormedSpace ℝ V, PartialOrder V where
  unit : V
  add_le_add_left : ∀ a b : V, a ≤ b → ∀ c, c + a ≤ c + b
  smul_nonneg_mono : ∀ r : ℝ, 0 ≤ r → ∀ {a b : V}, a ≤ b → r • a ≤ r • b
  unit_nonneg : (0 : V) ≤ unit
  bounded : ∀ x : V, ∃ r : ℝ, 0 ≤ r ∧ x ≤ r • unit
  arch : ∀ x : V, (∀ ε : ℝ, 0 < ε → -(ε • unit) ≤ x) → 0 ≤ x
  balls : ∀ (x : V) (r : ℝ), 0 ≤ r → (‖x‖ ≤ r ↔ -(r • unit) ≤ x ∧ x ≤ r • unit)

/-- The test that always succeeds. -/
abbrev unit (V : Type) [SystemSpace V] : V := SystemSpace.unit

/-- An effect is any point in the interval between zero and the unit. -/
def Effect {V : Type} [SystemSpace V] (a : V) : Prop := 0 ≤ a ∧ a ≤ unit V

/-- Sequential composition on effects, with axioms S1 through S7.
Only values on pairs of effects are used. Compatibility means that reversing
the order gives the same effect. S6 covers complements and defined sums. -/
structure SequentialProduct (V : Type) [SystemSpace V] where
  sp : V → V → V
  closed : ∀ a b, Effect a → Effect b → Effect (sp a b)
  S1 : ∀ a b c, Effect a → Effect b → Effect c → Effect (b + c) →
    sp a (b + c) = sp a b + sp a c
  S2 : ∀ b, Effect b → ContinuousOn (fun a => sp a b) {a | Effect a}
  S3 : ∀ a, Effect a → sp (unit V) a = a
  S4 : ∀ a b, Effect a → Effect b → sp a b = 0 → sp b a = 0
  S5 : ∀ a b c, Effect a → Effect b → Effect c → sp a b = sp b a →
    sp a (sp b c) = sp (sp a b) c
  S6_compl : ∀ a b, Effect a → Effect b → sp a b = sp b a →
    sp a (unit V - b) = sp (unit V - b) a
  S6_sum : ∀ a b c, Effect a → Effect b → Effect c → Effect (b + c) →
    sp a b = sp b a → sp a c = sp c a → sp a (b + c) = sp (b + c) a
  S7 : ∀ a b c, Effect a → Effect b → Effect c →
    sp a b = sp b a → sp a c = sp c a → sp a (sp b c) = sp (sp b c) a

/-- A finite product of full complex matrix algebras. The empty product
represents the zero space. Multiplication and adjoints act block by block. -/
abbrev Blocks (k : ℕ) (n : Fin k → ℕ) := ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ

private abbrev toOrder (V : Type) [SystemSpace V] : OrderUnitSpace V where
  ousUnit := unit V
  add_le_add_left := SystemSpace.add_le_add_left
  smul_nonneg_mono := SystemSpace.smul_nonneg_mono
  ousUnit_nonneg := SystemSpace.unit_nonneg
  archimedean := SystemSpace.bounded

private def toProduct (V : Type) [SystemSpace V] (P : SequentialProduct V) :
    @TwoCopies.OrderProduct V (toOrder V) := by
  letI : OrderUnitSpace V := toOrder V
  exact ⟨P.sp, P.closed, P.S1, P.S2, P.S3, P.S4, P.S5, P.S6_compl, P.S6_sum, P.S7⟩

/-- If two copies compose on the full tensor square, the single system is the
self-adjoint part of a finite product of complex matrix algebras. A tuple is
positive exactly when it is the square of a Hermitian tuple. -/
theorem complex_of_self_composite (V T : Type) [SystemSpace V] [FiniteDimensional ℝ V]
    [SystemSpace T] (P : SequentialProduct V) (Q : SequentialProduct T)
    (e : (V ⊗[ℝ] V) ≃ₗ[ℝ] T)
    (effects : ∀ a b : V, Effect a → Effect b → Effect (e (a ⊗ₜ[ℝ] b)))
    (law : ∀ a b c d : V, Effect a → Effect b → Effect c → Effect d →
      Q.sp (e (a ⊗ₜ[ℝ] b)) (e (c ⊗ₜ[ℝ] d)) = e (P.sp a c ⊗ₜ[ℝ] P.sp b d)) :
    ∃ (k : ℕ) (n : Fin k → ℕ) (f : V ≃ₗ[ℝ] selfAdjoint (Blocks k n)),
      (∀ i, 0 < n i) ∧ (f (unit V) : Blocks k n) = 1 ∧
      (∀ x, Effect x → (f (P.sp x x) : Blocks k n) = f x * f x) ∧
      ∀ x, 0 ≤ x ↔ ∃ y, (f x : Blocks k n) = f y * f y := by
  have fd : FiniteDimensional ℝ V := inferInstance
  exact @TwoCopies.CompositeProof.with_squares V T (toOrder V) fd (toOrder T)
    (SystemSpace.arch (V := V)) (SystemSpace.balls (V := V)) (toProduct V P)
    (SystemSpace.arch (V := T)) (SystemSpace.balls (V := T)) (toProduct T Q) e effects law

end LocalTomography
