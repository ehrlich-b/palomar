module

public import SequentialRules.Lib.Established


@[expose] public section

noncomputable section
open EuclideanJordan
namespace SequentialRules.Spec.SpinNecessity

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

/-- A concrete normalization; no choice of a positive-cone extension is assumed. -/
def normalization (x : J) : ℝ := max 1 (ouNorm x)

/-- Extend using the normalization. Independence of this choice is a theorem below. -/
def coneLeft (P : SequentialProduct J) (x : J) : J →L[ℝ] J :=
  normalization x • leftMap P ((normalization x)⁻¹ • x)

/-- Comparison on the interior of the cone, using the original Jordan Q. -/
def coneTheta (P : SequentialProduct J) (x y : J) : J :=
  Q (inverseSqrt x) (coneLeft P x y)

/-- Diagonal data in a fixed spin frame; eigenvalues need not be ordered. -/
def frameElement {d : ℕ} (M : SpinModel J d) (v : Vec d) (lp lm : ℝ) : J :=
  M.equiv.symm (lp • spinAtom v + lm • spinAtom (-v))

/-- The scalar-normalized exponential path through μe. -/
def framePath {d : ℕ} (M : SpinModel J d) (v : Vec d) (μ t : ℝ) : J :=
  frameElement M v (μ * Real.exp (t/2)) (μ * Real.exp (-t/2))

/-- Tangent hyperplane, with its inherited Euclidean structure. -/
def tangent {d : ℕ} (v : Vec d) : Submodule ℝ (Vec d) :=
  (Submodule.span ℝ {v})ᗮ

/-- Algebraic and exponential characterization of a generator at one axis.
There is no continuity or oddness hypothesis on the axis parameter. -/
def IsGenerator {d : ℕ} (P : SequentialProduct J) (M : SpinModel J d)
    (v : Vec d) (B : Vec d →L[ℝ] Vec d) : Prop :=
  (∀ x y, inner ℝ x (B y) = -inner ℝ (B x) y) ∧ B v = 0 ∧
  ∀ lp lm : ℝ, 0 < lp → 0 < lm → ∀ y : J,
    M.equiv (coneTheta P (frameElement M v lp lm) y) =
      ((M.equiv y).1, NormedSpace.exp (Real.log (lp/lm) • B) (M.equiv y).2)

/-- The branch domain of the principal logarithm, in ambient operators. -/
def logDomain (d : ℕ) : Set (Vec d →L[ℝ] Vec d) :=
  {R | ∃ B : Vec d →L[ℝ] Vec d,
    (∀ x y, inner ℝ x (B y) = -inner ℝ (B x) y) ∧
    ‖B‖ < Real.pi ∧ NormedSpace.exp B = R}

end SequentialRules.Spec.SpinNecessity
