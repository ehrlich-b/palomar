module

public import TwoCopies.Lib.Established
public import Mathlib.RingTheory.Polynomial.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

/-! Order and cone data for the proof of reconstruction.

The G5 reconstruction and its G5R lemmas import TwoCopies.Claims. To prove the
claim itself we need the argument below that import. This namespace follows
Split/G5/vdw_reconstruction and the parts of Split/G5R used by that proof.
The spectral, rank-two and cone arguments meet in Selectors.Reconstruction.
The order norm is used for the extension at both the spectral and atomic steps. -/

noncomputable section
open scoped BigOperators Polynomial Topology
open Filter EuclideanJordan

namespace TwoCopies.Selectors.Reconstruction

variable {V : Type} [OrderUnitSpace V] [FiniteDimensional ℝ V]

def ArchimedeanCone (V : Type) [OrderUnitSpace V] : Prop :=
  ∀ x : V, (∀ ε : ℝ, 0 < ε → -(ε • orderUnit V) ≤ x) → 0 ≤ x

def OrderNorm (V : Type) [OrderUnitSpace V] : Prop :=
  ∀ x : V, ∀ r : ℝ, 0 ≤ r →
    (‖x‖ ≤ r ↔ -(r • orderUnit V) ≤ x ∧ x ≤ r • orderUnit V)

def strictlyPositive (x : V) : Prop := ∃ ε : ℝ, 0 < ε ∧ ε • orderUnit V ≤ x

def homogeneous (V : Type) [OrderUnitSpace V] : Prop :=
  ∀ x, strictlyPositive x → ∃ g : V ≃ₗ[ℝ] V,
    g (orderUnit V) = x ∧ ∀ y, 0 ≤ g y ↔ 0 ≤ y

def selfDual (V : Type) [OrderUnitSpace V] : Prop :=
  ∃ B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ,
    (∀ x y, B x y = B y x) ∧
    (∀ x, x ≠ 0 → 0 < B x x) ∧
    ∀ x, 0 ≤ x ↔ ∀ y, 0 ≤ y → 0 ≤ B x y

def atomicSharp (P : OrderProduct V) (p : V) : Prop :=
  orderEffect p ∧ P.sp p p = p ∧ p ≠ 0 ∧
    ∀ q : V, orderEffect q → P.sp q q = q → q ≤ p → q = 0 ∨ q = p

def atomicResolution (P : OrderProduct V) (x : V) : Prop :=
  ∃ (n : ℕ) (p : Fin n → V) (coefficients : Fin n → ℝ),
    (∀ i, atomicSharp P (p i)) ∧
    (∀ i j, i ≠ j → P.sp (p i) (p j) = 0) ∧
    (∑ i, p i) = orderUnit V ∧ x = ∑ i, coefficients i • p i ∧
    (0 ≤ x ↔ ∀ i, 0 ≤ coefficients i) ∧ (strictlyPositive x ↔ ∀ i, 0 < coefficients i)

abbrev HasLeftExtensions (P : OrderProduct V) :=
  ∀ a, orderEffect a → ∃ f : V →ₗ[ℝ] V,
    (∀ b, orderEffect b → f b = P.sp a b) ∧ (∀ b, 0 ≤ b → 0 ≤ f b)

def sharp (P : OrderProduct V) (p : V) : Prop := orderEffect p ∧ P.sp p p = p

def compatible (P : OrderProduct V) (a b : V) : Prop := P.sp a b = P.sp b a

structure SharpFrame (P : OrderProduct V) {n : ℕ} (p : Fin n → V) (u : V) : Prop where
  members : ∀ i, sharp P (p i) ∧ p i ≠ 0
  orthogonal : ∀ i j, i ≠ j → P.sp (p i) (p j) = 0
  total : (∑ i, p i) = u

structure LeftMaps (P : OrderProduct V) where
  map : V → V →ₗ[ℝ] V
  on_effects : ∀ a b, orderEffect a → orderEffect b → map a b = P.sp a b
  positive : ∀ a b, orderEffect a → 0 ≤ b → 0 ≤ map a b

structure CyclicProduct (P : OrderProduct V) (a : V) (T : Module.End ℝ V) : Prop where
  preserves_positive : ∀ x, 0 ≤ x → 0 ≤ T x
  complement_preserves_positive_on_cyclic : ∀ f : ℝ[X],
    0 ≤ Polynomial.aeval T f (orderUnit V) →
    0 ≤ Polynomial.aeval T ((1 - Polynomial.X) * f) (orderUnit V)
  eval_X : Polynomial.aeval T (Polynomial.X : ℝ[X]) (orderUnit V) = a
  agrees : ∀ f g : ℝ[X],
    orderEffect (Polynomial.aeval T f (orderUnit V)) →
    orderEffect (Polynomial.aeval T g (orderUnit V)) →
    P.sp (Polynomial.aeval T f (orderUnit V)) (Polynomial.aeval T g (orderUnit V)) =
      Polynomial.aeval T (f * g) (orderUnit V)

abbrev SharpEffect (P : OrderProduct V) := {p : V // sharp P p}
abbrev Atom (P : OrderProduct V) := {p : V // atomicSharp P p}

def sharpCeiling (P : OrderProduct V) (a p : V) : Prop :=
  sharp P p ∧ a ≤ p ∧ ∀ q, sharp P q → a ≤ q → p ≤ q

def extremeRay (a : V) : Prop :=
  0 ≤ a ∧ a ≠ 0 ∧ ∀ b, 0 ≤ b → b ≤ a → ∃ t : ℝ, 0 ≤ t ∧ b = t • a

structure OrderedCorner (V : Type) [OrderUnitSpace V] (p : V) where
  space : Submodule ℝ V
  membership : ∀ x, x ∈ space ↔ ∃ r : ℝ, 0 ≤ r ∧ -(r • p) ≤ x ∧ x ≤ r • p
  unit : space
  unit_eq : (unit : V) = p

abbrev ConeOn {E : Type} [AddCommGroup E] [Module ℝ E] (C : Set E) (g : E ≃ₗ[ℝ] E) :=
    ∀ x, g x ∈ C ↔ x ∈ C

structure FrameRescalings {E : Type} [AddCommGroup E] [Module ℝ E]
    (C : Set E) (p q : E) where
  act : ℝ → ℝ → E ≃ₗ[ℝ] E
  preserves : ∀ a b, 0 < a → 0 < b → ConeOn C (act a b)
  on_left : ∀ a b, 0 < a → 0 < b → act a b p = a • p
  on_right : ∀ a b, 0 < a → 0 < b → act a b q = b • q
  scalar : ∀ a, 0 < a → ∀ x, act a a x = a • x
  cont_det : Continuous (fun t : ℝ => LinearMap.det (act (Real.exp t) 1).toLinearMap)
  comp : ∀ a b c d, 0 < a → 0 < b → 0 < c → 0 < d →
    ∀ x, act a b (act c d x) = act (a * c) (b * d) x

structure RankTwoSpectra {E : Type} [AddCommGroup E] [Module ℝ E]
    (C : Set E) (u : E) where
  decompose : ∀ x : E, ∃ p q : E, ∃ a b : ℝ,
    p + q = u ∧ p ∈ C ∧ p ≠ 0 ∧ q ∈ C ∧ q ≠ 0 ∧
    x = a • p + b • q ∧ (∀ t : ℝ, t • u + x ∈ C ↔ 0 ≤ t + a ∧ 0 ≤ t + b) ∧
    Nonempty (FrameRescalings C p q)

structure TwoPointMoments {E : Type} [AddCommGroup E] [Module ℝ E] (C : Set E) (u : E) where
  mean : E →ₗ[ℝ] ℝ
  mean_unit : mean u = 1
  second : LinearMap.BilinForm ℝ (LinearMap.ker mean)
  second_symm : ∀ x y, second x y = second y x
  second_pos : ∀ x, x ≠ 0 → 0 < second x x
  third : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 3 => LinearMap.ker mean) ℝ
  fourth : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 4 => LinearMap.ker mean) ℝ
  moment_law : ∀ x : LinearMap.ker mean, ∃ a b w : ℝ,
    (∀ t : ℝ, t • u + (x : E) ∈ C ↔ 0 ≤ t + a ∧ 0 ≤ t + b) ∧
    w * a + (1 - w) * b = 0 ∧
    second x x = w * a^2 + (1 - w) * b^2 ∧
    third (fun _ => x) = w * a^3 + (1 - w) * b^3 ∧
    fourth (fun _ => x) = w * a^4 + (1 - w) * b^4

structure LorentzModel {E : Type} [AddCommGroup E] [Module ℝ E] (C : Set E) (u : E) where
  d : ℕ
  equiv : E ≃ₗ[ℝ] ℝ × Vec d
  unit : equiv u = (1, 0)
  cone : ∀ x, x ∈ C ↔ ‖(equiv x).2‖ ≤ (equiv x).1

abbrev AState (P : OrderProduct V) (p : Atom P) (ω : V →ₗ[ℝ] ℝ) :=
  (∀ x, 0 ≤ x → 0 ≤ ω x) ∧ ω (orderUnit V) = 1 ∧ ω p.val = 1

structure ProperCone {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (C : Set E) (u : E) : Prop where
  closed : IsClosed C
  zero_mem : 0 ∈ C
  add_mem : ∀ x ∈ C, ∀ y ∈ C, x + y ∈ C
  smul_mem : ∀ (t : ℝ), 0 ≤ t → ∀ x ∈ C, t • x ∈ C
  pointed : ∀ x ∈ C, -x ∈ C → x = 0
  unit_interior : u ∈ interior C

abbrev CornerCone {u : V} (K : OrderedCorner V u) : Set K.space := {x | 0 ≤ (x : V)}

abbrev AtomFrame (P : OrderProduct V) (u : V) {n : ℕ} (p : Fin n → V) :=
  SharpFrame P p u ∧ ∀ i, atomicSharp P (p i)

abbrev Covers {P : OrderProduct V} (p q : SharpEffect P) :=
  p.val < q.val ∧ ∀ r : SharpEffect P, p.val ≤ r.val → r.val ≤ q.val → r = p ∨ r = q

section LaplaceDefinitions

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open MeasureTheory

abbrev ConeDual (C : Set E) : Set (E →L[ℝ] ℝ) := {φ | ∀ x ∈ C, 0 ≤ φ x}

def coneDualMeasure (C : Set E) : Measure (E →L[ℝ] ℝ) :=
  (Module.finBasis ℝ (E →L[ℝ] ℝ)).addHaar.restrict (ConeDual C)

def coneLaplace (C : Set E) (x : E) : ℝ :=
  ∫ φ : E →L[ℝ] ℝ, Real.exp (-φ x) ∂(coneDualMeasure C)

def coneLaplaceMoment (C : Set E) (x v : E) (k : ℕ) : ℝ :=
  ∫ φ : E →L[ℝ] ℝ, (φ v) ^ k * Real.exp (-φ x) ∂(coneDualMeasure C)

end LaplaceDefinitions

section ConeOperators

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

abbrev ConeOp (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E

abbrev asOperator (g : E ≃ₗ[ℝ] E) : ConeOp E := g.toLinearMap.toContinuousLinearMap

def coneLifts (C : Set E) (u v : E) : Set (ConeOp E) :=
  {A | ∃ g : E ≃ₗ[ℝ] E, ConeOn C g ∧ asOperator g = A ∧ g u = v}

def coneGenerator (C : Set E) (A : ConeOp E) : Prop :=
  ∀ (t : ℝ) (x : E), NormedSpace.exp (t • A) x ∈ C ↔ x ∈ C

end ConeOperators

abbrev SymmetricOperator {d : ℕ} (A : ConeOp (Vec d)) : Prop := A.adjoint = A
abbrev opBracket {d : ℕ} (A B : ConeOp (Vec d)) := A * B - B * A

structure ConeCoordinates (V : Type) [OrderUnitSpace V] where
  d : ℕ
  equiv : V ≃ₗ[ℝ] Vec d
  cone : Set (Vec d)
  cone_iff : ∀ x, equiv x ∈ cone ↔ 0 ≤ x
  self_dual : ∀ x, x ∈ cone ↔ ∀ y ∈ cone, 0 ≤ inner ℝ x y

def bernsteinMonomialCoeff (n k m : ℕ) : ℝ :=
  (k.descFactorial m : ℝ) / (n.descFactorial m : ℝ)

end TwoCopies.Selectors.Reconstruction
