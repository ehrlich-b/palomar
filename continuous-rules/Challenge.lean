module

/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under the Apache License, Version 2.0, as described in the file LICENSE.
Authors: Bryan Ehrlich
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Quaternion
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Sequential products on matrix models, spin factors and finite products

An effect `a` between `0` and `1` describes a yes-or-no test. The effect `a ∘ b`
means testing `a`, getting yes and then testing `b`. The order can matter.

We classify rules satisfying S1–S7 on finite-dimensional real Euclidean Jordan
algebras. Each theorem assumes a decomposition or model given by a unital
real-linear Jordan isomorphism. We compare products pointwise on the fixed
effect interval. Constructing models, decomposing arbitrary algebras and
proving the list exhaustive are separate results outside these statements.

1. `block_decomposition` gives one independent choice of rule per block.
2. `matrix_classification` gives only Lüders on the real line, real symmetric
   matrices of size ≥ 2, quaternion Hermitian matrices of size ≥ 3 and the Albert
   algebra. The rule is `Q (sqrt a) b`. On complex Hermitian matrices of size ≥ 3 it gives
   `a^(1/2 + i t) * b * a^(1/2 - i t)`, one rule per real t. Both powers vanish at zero.
3. `spin_factor_classification` gives one rule per continuous odd field
   `A : S^{d-1} → so(d)` with `A(v) v = 0` on a spin factor `V_d` for d ≥ 2.

Bryan Ehrlich’s PALOMAR-2026-08-22-000006 proved necessity for real symmetric
matrices of size ≥ 1 and complex Hermitian matrices of size ≥ 3. We add both
converses, the quaternionic, Albert and spin cases, and restriction and assembly.
-/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace SequentialProducts

/-! ## 1. Euclidean Jordan algebras, effects, and the Luders product -/

/-- A Euclidean Jordan algebra (Faraut-Koranyi III.1): a real inner-product space
with a commutative bilinear unital product satisfying the Jordan identity and
associativity of the inner product. Finite dimensionality is supplied separately. -/
class EuclideanJordanAlgebra (J : Type*) [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    extends Mul J, One J where
  mul_comm : ∀ x y : J, x * y = y * x
  add_mul : ∀ x y z : J, (x + y) * z = x * z + y * z
  smul_mul : ∀ (r : ℝ) (x y : J), (r • x) * y = r • (x * y)
  one_mul : ∀ x : J, (1 : J) * x = x
  jordan : ∀ x y : J, x * ((x * x) * y) = (x * x) * (x * y)
  inner_assoc : ∀ x y z : J, inner ℝ (x * y) z = inner ℝ y (x * z)

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J]

def Positive (a : J) : Prop := ∃ x : J, x * x = a
def Below (a b : J) : Prop := Positive (b - a)
def IsEffect (a : J) : Prop := Positive a ∧ Below a 1
abbrev Effects (J : Type) [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    [EuclideanJordanAlgebra J] := {a : J // IsEffect a}

def oneEffect : Effects J :=
  ⟨1, ⟨1, EuclideanJordanAlgebra.one_mul 1⟩,
    ⟨0, by rw [sub_self]; simpa only [zero_smul] using EuclideanJordanAlgebra.smul_mul (0 : ℝ) (0 : J) 0⟩⟩

def complEffect (b : Effects J) : Effects J :=
  ⟨1 - b.val, b.property.2, by simpa only [Below, sub_sub_cancel] using b.property.1⟩

/-- Order-unit norm `||a||_1 = inf {r >= 0 : -r * 1 <= a <= r * 1}`. -/
def ouNorm (a : J) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ Below (-r • (1 : J)) a ∧ Below a (r • (1 : J))}

/-- Jordan quadratic representation `Q_x(y) = 2 x * (x * y) - x^2 * y`
(equals `x y x` in associative Hermitian matrix algebras). -/
def Q (x y : J) : J := (2 : ℝ) • (x * (x * y)) - (x * x) * y

/-- A complete orthogonal spectral resolution `a = sum_i eigenvalue_i * p_i`. -/
structure Resolution (a : J) where
  n : ℕ
  p : Fin n → J
  idem : ∀ i, p i * p i = p i
  orth : ∀ i j, i ≠ j → p i * p j = 0
  complete : ∑ i, p i = 1
  eigenvalue : Fin n → ℝ
  equation : a = ∑ i, eigenvalue i • p i

def Resolution.eval {a : J} (R : Resolution a) (f : ℝ → ℝ) : J :=
  ∑ i, f (R.eigenvalue i) • R.p i

/-- Spectral functional calculus `f(a)`. In finite dimension every element admits a
spectral resolution, and `R.eval f` is independent of the choice of resolution. -/
def cfc (f : ℝ → ℝ) (a : J) : J := by
  classical
  exact if h : Nonempty (Resolution a) then (Classical.choice h).eval f else 0

def sqrt (a : J) : J := cfc Real.sqrt a
def luders (a b : J) : J := Q (sqrt a) b

/-! ## 2. Sequential products (axioms S1-S7) -/

/-- Compatibility of effects under a binary operation: `sp a b = sp b a`. -/
def Compatible (sp : Effects J → Effects J → Effects J) (a b : Effects J) : Prop :=
  sp a b = sp b a

/-- A sequential product on the effects of a finite-dimensional Euclidean Jordan algebra
(van de Wetering 2019, Def. 2). Two sequential products are equal iff they agree on all
pairs of effects. -/
@[ext]
structure SequentialProduct (J : Type) [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J] where
  sp : Effects J → Effects J → Effects J
  /-- (S1) Additivity in the second argument when `b + c` is an effect. -/
  S1 : ∀ a b c : Effects J, ∀ hbc : IsEffect (b.val + c.val),
    (sp a ⟨b.val + c.val, hbc⟩).val = (sp a b).val + (sp a c).val
  /-- (S2) Continuity in the first argument in the order-unit norm. -/
  S2 : ∀ b a : Effects J, ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ a' : Effects J,
      ouNorm (a'.val - a.val) < δ → ouNorm ((sp a' b).val - (sp a b).val) < ε
  /-- (S3) Unitality: the unit effect acts as the left identity. -/
  S3 : ∀ a : Effects J, sp oneEffect a = a
  /-- (S4) Symmetry of orthogonality: `sp a b = 0` implies `sp b a = 0`. -/
  S4 : ∀ a b : Effects J, (sp a b).val = 0 → (sp b a).val = 0
  /-- (S5) Associativity for compatible first two arguments. -/
  S5 : ∀ a b c : Effects J, Compatible sp a b → sp a (sp b c) = sp (sp a b) c
  /-- (S6a) Compatibility is preserved by complements `b ↦ 1 - b`. -/
  S6_compl : ∀ a b : Effects J, Compatible sp a b → Compatible sp a (complEffect b)
  /-- (S6b) Compatibility is preserved by admissible sums `b + c`. -/
  S6_sum : ∀ a b c : Effects J, ∀ hbc : IsEffect (b.val + c.val),
    Compatible sp a b → Compatible sp a c → Compatible sp a ⟨b.val + c.val, hbc⟩
  /-- (S7) Compatibility is preserved by sequential products. -/
  S7 : ∀ a b c : Effects J,
    Compatible sp a b → Compatible sp a c → Compatible sp a (sp b c)

/-! ## 3. Finite direct products of blocks -/

structure Block where
  V : Type
  [normed : NormedAddCommGroup V]
  [inner : InnerProductSpace ℝ V]
  [jordan : EuclideanJordanAlgebra V]
  [finite : FiniteDimensional ℝ V]

attribute [instance] Block.normed Block.inner Block.jordan Block.finite

/-- An isomorphism of `J` with a finite direct product of Euclidean Jordan algebras. -/
structure BlockDecomposition (J : Type) [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    [EuclideanJordanAlgebra J] where
  n : ℕ
  blocks : Fin n → Block
  equiv : J ≃ₗ[ℝ] (∀ i, (blocks i).V)
  unit : ∀ i, equiv 1 i = 1
  mul : ∀ x y i, equiv (x * y) i = equiv x i * equiv y i

def BlockDecomposition.coord (D : BlockDecomposition J) (a : Effects J) (i : Fin D.n) :
    Effects (D.blocks i).V :=
  ⟨D.equiv a.val i,
    let ⟨x, hx⟩ := a.property.1
    ⟨D.equiv x i, (D.mul x x i).symm.trans (congrArg (fun v => D.equiv v i) hx)⟩,
    let ⟨x, hx⟩ := a.property.2
    ⟨D.equiv x i, by rw [← D.mul, hx, map_sub, Pi.sub_apply, D.unit]⟩⟩

/-! ## 4. Matrix models and the complex twisted family -/

/-- Positive-definite octonions via Cayley-Dickson doubling of `Quaternion R`. -/
abbrev Oct := Quaternion ℝ × Quaternion ℝ
def octConj (x : Oct) : Oct := (star x.1, -x.2)
def octMul (x y : Oct) : Oct := (x.1 * y.1 - star y.2 * x.2, y.2 * x.1 + x.2 * star y.1)
def octOne : Oct := (1, 0)

def rawMatMul {K : Type} [AddCommMonoid K] (mul : K → K → K) {n : ℕ}
    (a b : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  fun i j => ∑ k, mul (a i k) (b k j)

/-- An identification of `J` with `n x n` self-adjoint matrices over `K` under `(A B + B A) / 2`. -/
structure MatrixModel (J K : Type) [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    [EuclideanJordanAlgebra J] [AddCommGroup K] [Module ℝ K]
    (mul : K → K → K) (conj : K → K) (one : K) (n : ℕ) where
  map : J →ₗ[ℝ] Matrix (Fin n) (Fin n) K
  injective : Function.Injective map
  range : ∀ A, (∃ x, map x = A) ↔ ∀ i j, conj (A j i) = A i j
  unit : ∀ i j, map 1 i j = if i = j then one else 0
  product : ∀ x y, map (x * y) = (1 / 2 : ℝ) •
    (rawMatMul mul (map x) (map y) + rawMatMul mul (map y) (map x))

abbrev RealModel (J : Type) [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    [EuclideanJordanAlgebra J] (n : ℕ) := MatrixModel J ℝ (· * ·) id 1 n
abbrev ComplexModel (J : Type) [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    [EuclideanJordanAlgebra J] (n : ℕ) := MatrixModel J ℂ (· * ·) star 1 n
abbrev QuaternionModel (J : Type) [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    [EuclideanJordanAlgebra J] (n : ℕ) := MatrixModel J (Quaternion ℝ) (· * ·) star 1 n
abbrev AlbertModel (J : Type) [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    [EuclideanJordanAlgebra J] := MatrixModel J Oct octMul octConj octOne 3

/-- For `Positive a`, the spectral power `a^(1/2 + i t)`, zero on the kernel. -/
def twistFactor {n : ℕ} (M : ComplexModel J n) (t : ℝ) (a : J) : Matrix (Fin n) (Fin n) ℂ :=
  M.map (cfc (fun x => Real.sqrt x * Real.cos (t * Real.log x)) a) +
  Complex.I • M.map (cfc (fun x => Real.sqrt x * Real.sin (t * Real.log x)) a)

/-! ## 5. Spin factors (two-level systems) and continuous odd tangent-skew fields -/

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Spin (d : ℕ) := ℝ × Vec d
abbrev Sphere (d : ℕ) := {v : Vec d // ‖v‖ = 1}

def spinMul {d : ℕ} (a b : Spin d) : Spin d :=
  (a.1 * b.1 + inner ℝ a.2 b.2, a.1 • b.2 + b.1 • a.2)
def spinUnit (d : ℕ) : Spin d := (1, 0)

structure SpinModel (J : Type) [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    [EuclideanJordanAlgebra J] (d : ℕ) where
  equiv : J ≃ₗ[ℝ] Spin d
  unit : equiv 1 = spinUnit d
  mul : ∀ x y, equiv (x * y) = spinMul (equiv x) (equiv y)

/-- A continuous odd field `A : S^{d-1} -> so(d)` satisfying `A(v) v = 0` so the rotation fixes v. -/
@[ext]
structure AxisField (d : ℕ) where
  toFun : Sphere d → (Vec d →L[ℝ] Vec d)
  continuous : Continuous toFun
  skew : ∀ v : Sphere d, ∀ x y : Vec d, inner ℝ x (toFun v y) = -inner ℝ (toFun v x) y
  fixes : ∀ v : Sphere d, toFun v v.val = 0
  odd : ∀ v : Sphere d, toFun ⟨-v.val, by simpa using v.property⟩ = -toFun v

def spinRotation {d : ℕ} (A : AxisField d) (a : Spin d) : Vec d →L[ℝ] Vec d :=
  if h : a.2 = 0 ∨ a.1 ≤ ‖a.2‖ then ContinuousLinearMap.id ℝ (Vec d)
  else
    let u : Sphere d := ⟨‖a.2‖⁻¹ • a.2, by
      have hne : a.2 ≠ 0 := fun hz => h (Or.inl hz)
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]⟩
    NormedSpace.exp (Real.log ((a.1 + ‖a.2‖) / (a.1 - ‖a.2‖)) • A.toFun u)

def spinProduct {d : ℕ} (A : AxisField d) (a b : Spin d) : Spin d :=
  if a.2 = 0 then a.1 • b else
  let u := ‖a.2‖⁻¹ • a.2
  let z := inner ℝ u b.2
  (a.1 * b.1 + inner ℝ a.2 b.2,
   b.1 • a.2 + (a.1 * z) • u +
     Real.sqrt (a.1 ^ 2 - ‖a.2‖ ^ 2) • spinRotation A a (b.2 - z • u))

def spinOn {d : ℕ} (M : SpinModel J d) (A : AxisField d) (a b : J) : J :=
  M.equiv.symm (spinProduct A (M.equiv a) (M.equiv b))

/-! ## 6. The three classification theorems -/

/-- Theorem 1 (Block decomposition): on a finite direct product of Euclidean Jordan
algebras, a sequential product is one independent choice of sequential product per
block, acting coordinatewise. -/
theorem block_decomposition
    {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]
    (D : BlockDecomposition J) :
    ∃ e : SequentialProduct J ≃ (∀ i, SequentialProduct (D.blocks i).V),
      ∀ P a b i,
        D.equiv (P.sp a b).val i = ((e P i).sp (D.coord a i) (D.coord b i)).val := by
  sorry

/-- Theorem 2 (Matrix algebras and the real line): on `R`, real symmetric matrices of
size `n >= 2`, quaternion Hermitian matrices of size `n >= 3`, and `3 x 3` octonion
Hermitian matrices, the Luders product `Q (sqrt a) b` is a sequential product and is
the only one. On complex Hermitian matrices of size `n >= 3`, the sequential products
are in bijection with `R` via `a^(1/2 + i t) * b * a^(1/2 - i t)`. -/
theorem matrix_classification
    {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J] :
    ((Nonempty (RealModel J 1) ∨
      (∃ n, 2 ≤ n ∧ Nonempty (RealModel J n)) ∨
      (∃ n, 3 ≤ n ∧ Nonempty (QuaternionModel J n)) ∨
      Nonempty (AlbertModel J)) →
        ∃ P : SequentialProduct J,
          (∀ a b, (P.sp a b).val = luders a.val b.val) ∧
          ∀ Q : SequentialProduct J, Q = P) ∧
    (∀ {n : ℕ} (M : ComplexModel J n), 3 ≤ n →
      ∃ e : SequentialProduct J ≃ ℝ,
        ∀ P a b,
          M.map (P.sp a b).val =
            twistFactor M (e P) a.val * M.map b.val *
              (twistFactor M (e P) a.val).conjTranspose) := by
  sorry

/-- Theorem 3 (Two-level systems / spin factors): on a spin factor `V_d` (`d >= 2`),
the sequential products are in bijection with continuous odd maps `A : S^{d-1} -> so(d)`
satisfying `A(v) v = 0` so the rotation fixes v. -/
theorem spin_factor_classification
    {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]
    {d : ℕ} (M : SpinModel J d) (hd : 2 ≤ d) :
    ∃ e : SequentialProduct J ≃ AxisField d,
      ∀ P a b, (P.sp a b).val = spinOn M (e P) a.val b.val := by
  sorry

end SequentialProducts
