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

import SequentialRules.Omnibus.Assembly
import SequentialRules.RigidProof
import SequentialRules.ComplexProof
import SequentialRules.Omnibus.Spin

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


end SequentialProducts
end
end

section PrivateBridge
noncomputable section
open scoped BigOperators

@[instance_reducible]
private def toLibEJA {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    (h : SequentialProducts.EuclideanJordanAlgebra J) :
    EuclideanJordan.EuclideanJordanAlgebra J where
  toMul := h.toMul
  toOne := h.toOne
  mul_comm := h.mul_comm
  add_mul := h.add_mul
  smul_mul := h.smul_mul
  one_mul := h.one_mul
  jordan := h.jordan
  inner_assoc := h.inner_assoc

private def toLibSP {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    [FiniteDimensional ℝ J] (h : SequentialProducts.EuclideanJordanAlgebra J)
    (P : @SequentialProducts.SequentialProduct J _ _ h _) :
    @SequentialRules.SequentialProduct J _ _ (toLibEJA h) _ := by
  classical
  letI : EuclideanJordan.EuclideanJordanAlgebra J := toLibEJA h
  let f : J → J → J := fun a b =>
    if ha : @SequentialProducts.IsEffect J _ _ h a then
      if hb : @SequentialProducts.IsEffect J _ _ h b then (P.sp ⟨a, ha⟩ ⟨b, hb⟩).val else 0
    else 0
  have hf : ∀ {a b : J} (ha : @SequentialProducts.IsEffect J _ _ h a)
      (hb : @SequentialProducts.IsEffect J _ _ h b),
      f a b = (P.sp ⟨a, ha⟩ ⟨b, hb⟩).val := fun ha hb => by
    simp only [f, ha, hb, ↓reduceDIte]
  refine
    { sp := f
      closed := ?_
      S1 := ?_
      S2 := ?_
      S3 := ?_
      S4 := ?_
      S5 := ?_
      S6_compl := ?_
      S6_sum := ?_
      S7 := ?_ }
  · intro a b ha hb
    rw [hf ha hb]
    exact (P.sp ⟨a, ha⟩ ⟨b, hb⟩).property
  · intro a b c ha hb hc hbc
    rw [hf ha hbc, hf ha hb, hf ha hc]
    exact P.S1 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ hbc
  · intro b hb a ha ε hε
    obtain ⟨δ, hδ, hcont⟩ := P.S2 ⟨b, hb⟩ ⟨a, ha⟩ ε hε
    refine ⟨δ, hδ, fun a' ha' hlt => ?_⟩
    rw [hf ha' hb, hf ha hb]
    exact hcont ⟨a', ha'⟩ hlt
  · intro a ha
    have h1 : @SequentialProducts.IsEffect J _ _ h 1 :=
      (@SequentialProducts.oneEffect J _ _ h).property
    rw [hf h1 ha]
    exact congrArg Subtype.val (P.S3 ⟨a, ha⟩)
  · intro a b ha hb hzero
    rw [hf ha hb] at hzero
    rw [hf hb ha]
    exact P.S4 ⟨a, ha⟩ ⟨b, hb⟩ hzero
  · intro a b c ha hb hc hcomp
    have hcomp' : @SequentialProducts.Compatible J _ _ h P.sp ⟨a, ha⟩ ⟨b, hb⟩ := by
      apply Subtype.ext
      rw [← hf ha hb, ← hf hb ha]
      exact hcomp
    have hab : @SequentialProducts.IsEffect J _ _ h (P.sp ⟨a, ha⟩ ⟨b, hb⟩).val :=
      (P.sp ⟨a, ha⟩ ⟨b, hb⟩).property
    have hbc : @SequentialProducts.IsEffect J _ _ h (P.sp ⟨b, hb⟩ ⟨c, hc⟩).val :=
      (P.sp ⟨b, hb⟩ ⟨c, hc⟩).property
    rw [hf hb hc, hf ha hbc, hf ha hb, hf hab hc]
    exact congrArg Subtype.val (P.S5 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ hcomp')
  · intro a b ha hb hcomp
    have hcomp' : @SequentialProducts.Compatible J _ _ h P.sp ⟨a, ha⟩ ⟨b, hb⟩ := by
      apply Subtype.ext
      rw [← hf ha hb, ← hf hb ha]
      exact hcomp
    have h1b : @SequentialProducts.IsEffect J _ _ h (1 - b) :=
      (@SequentialProducts.complEffect J _ _ h ⟨b, hb⟩).property
    change f a (1 - b) = f (1 - b) a
    rw [hf ha h1b, hf h1b ha]
    exact congrArg Subtype.val (P.S6_compl ⟨a, ha⟩ ⟨b, hb⟩ hcomp')
  · intro a b c ha hb hc hbc hcab hcac
    have hcab' : @SequentialProducts.Compatible J _ _ h P.sp ⟨a, ha⟩ ⟨b, hb⟩ := by
      apply Subtype.ext
      rw [← hf ha hb, ← hf hb ha]
      exact hcab
    have hcac' : @SequentialProducts.Compatible J _ _ h P.sp ⟨a, ha⟩ ⟨c, hc⟩ := by
      apply Subtype.ext
      rw [← hf ha hc, ← hf hc ha]
      exact hcac
    change f a (b + c) = f (b + c) a
    rw [hf ha hbc, hf hbc ha]
    exact congrArg Subtype.val (P.S6_sum ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ hbc hcab' hcac')
  · intro a b c ha hb hc hcab hcac
    have hcab' : @SequentialProducts.Compatible J _ _ h P.sp ⟨a, ha⟩ ⟨b, hb⟩ := by
      apply Subtype.ext
      rw [← hf ha hb, ← hf hb ha]
      exact hcab
    have hcac' : @SequentialProducts.Compatible J _ _ h P.sp ⟨a, ha⟩ ⟨c, hc⟩ := by
      apply Subtype.ext
      rw [← hf ha hc, ← hf hc ha]
      exact hcac
    have hbc : @SequentialProducts.IsEffect J _ _ h (P.sp ⟨b, hb⟩ ⟨c, hc⟩).val :=
      (P.sp ⟨b, hb⟩ ⟨c, hc⟩).property
    change f a (f b c) = f (f b c) a
    rw [hf hb hc, hf ha hbc, hf hbc ha]
    exact congrArg Subtype.val (P.S7 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ hcab' hcac')

private theorem toLibSP_apply {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    [FiniteDimensional ℝ J] (h : SequentialProducts.EuclideanJordanAlgebra J)
    (P : @SequentialProducts.SequentialProduct J _ _ h _)
    (a b : @SequentialProducts.Effects J _ _ h) :
    @SequentialRules.SequentialProduct.sp J _ _ (toLibEJA h) _ (toLibSP h P) a.val b.val =
      (P.sp a b).val := by
  classical
  let _ : EuclideanJordan.EuclideanJordanAlgebra J := toLibEJA h
  change (if ha : _ then if hb : _ then (P.sp ⟨a.val, ha⟩ ⟨b.val, hb⟩).val else 0 else 0) = _
  simp only [a.property, b.property, ↓reduceDIte]

private def ofLibPS {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    [FiniteDimensional ℝ J] (h : SequentialProducts.EuclideanJordanAlgebra J)
    (Q : @SequentialRules.ProductSpace J _ _ (toLibEJA h) _) :
    @SequentialProducts.SequentialProduct J _ _ h _ := by
  letI : EuclideanJordan.EuclideanJordanAlgebra J := toLibEJA h
  let sp' : @SequentialProducts.Effects J _ _ h →
      @SequentialProducts.Effects J _ _ h → @SequentialProducts.Effects J _ _ h :=
    fun a b => ⟨(Q.val a b).val, (Q.val a b).property⟩
  have hQ : ∃ R : SequentialRules.SequentialProduct J,
      ∀ a b : @SequentialProducts.Effects J _ _ h, (sp' a b).val = R.sp a.val b.val := Q.property
  refine
    { sp := sp'
      S1 := fun a b c hbc => by
        obtain ⟨R, hR⟩ := hQ
        rw [hR a ⟨b.val + c.val, hbc⟩, hR a b, hR a c]
        exact R.S1 a.val b.val c.val a.property b.property c.property hbc
      S2 := fun b a ε hε => by
        obtain ⟨R, hR⟩ := hQ
        obtain ⟨δ, hδ, hc⟩ := R.S2 b.val b.property a.val a.property ε hε
        refine ⟨δ, hδ, fun a' hlt => ?_⟩
        rw [hR a' b, hR a b]
        exact hc a'.val a'.property hlt
      S3 := fun a => by
        obtain ⟨R, hR⟩ := hQ
        apply Subtype.ext
        rw [hR (@SequentialProducts.oneEffect J _ _ h) a]
        exact R.S3 a.val a.property
      S4 := fun a b hz => by
        obtain ⟨R, hR⟩ := hQ
        rw [hR a b] at hz
        rw [hR b a]
        exact R.S4 a.val b.val a.property b.property hz
      S5 := fun a b c hcomp => by
        obtain ⟨R, hR⟩ := hQ
        have hc : SequentialRules.Compatible R.sp a.val b.val := by
          rw [SequentialRules.Compatible, ← hR a b, ← hR b a]
          exact congrArg Subtype.val hcomp
        apply Subtype.ext
        rw [hR a (sp' b c), hR b c, hR (sp' a b) c, hR a b]
        exact R.S5 a.val b.val c.val a.property b.property c.property hc
      S6_compl := fun a b hcomp => by
        obtain ⟨R, hR⟩ := hQ
        have hc : SequentialRules.Compatible R.sp a.val b.val := by
          rw [SequentialRules.Compatible, ← hR a b, ← hR b a]
          exact congrArg Subtype.val hcomp
        apply Subtype.ext
        rw [hR a (@SequentialProducts.complEffect J _ _ h b),
          hR (@SequentialProducts.complEffect J _ _ h b) a]
        exact R.S6_compl a.val b.val a.property b.property hc
      S6_sum := fun a b c hbc hcab hcac => by
        obtain ⟨R, hR⟩ := hQ
        have h1 : SequentialRules.Compatible R.sp a.val b.val := by
          rw [SequentialRules.Compatible, ← hR a b, ← hR b a]
          exact congrArg Subtype.val hcab
        have h2 : SequentialRules.Compatible R.sp a.val c.val := by
          rw [SequentialRules.Compatible, ← hR a c, ← hR c a]
          exact congrArg Subtype.val hcac
        apply Subtype.ext
        rw [hR a ⟨b.val + c.val, hbc⟩, hR ⟨b.val + c.val, hbc⟩ a]
        exact R.S6_sum a.val b.val c.val a.property b.property c.property hbc h1 h2
      S7 := fun a b c hcab hcac => by
        obtain ⟨R, hR⟩ := hQ
        have h1 : SequentialRules.Compatible R.sp a.val b.val := by
          rw [SequentialRules.Compatible, ← hR a b, ← hR b a]
          exact congrArg Subtype.val hcab
        have h2 : SequentialRules.Compatible R.sp a.val c.val := by
          rw [SequentialRules.Compatible, ← hR a c, ← hR c a]
          exact congrArg Subtype.val hcac
        apply Subtype.ext
        rw [hR a (sp' b c), hR (sp' b c) a, hR b c]
        exact R.S7 a.val b.val c.val a.property b.property c.property h1 h2 }

private def spEquiv {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    [FiniteDimensional ℝ J] (h : SequentialProducts.EuclideanJordanAlgebra J) :
    @SequentialProducts.SequentialProduct J _ _ h _ ≃
      @SequentialRules.ProductSpace J _ _ (toLibEJA h) _ where
  toFun P := @SequentialRules.Omnibus.onEffects J _ _ (toLibEJA h) _ (toLibSP h P)
  invFun Q := ofLibPS h Q
  left_inv P := by
    let _ := h
    ext a b
    exact toLibSP_apply h P a b
  right_inv Q := by
    let _ : EuclideanJordan.EuclideanJordanAlgebra J := toLibEJA h
    apply SequentialRules.Omnibus.product_ext
    intro a b
    exact toLibSP_apply h (ofLibPS h Q) a b

private abbrev toLibBlock (B : SequentialProducts.Block) : SequentialRules.Object where
  V := B.V
  normed := B.normed
  inner := B.inner
  jordan := toLibEJA B.jordan
  finite := B.finite

private theorem block_decomposition_bridge
    {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    (h : SequentialProducts.EuclideanJordanAlgebra J) [FiniteDimensional ℝ J]
    (D : @SequentialProducts.BlockDecomposition J _ _ h) :
    ∃ e : @SequentialProducts.SequentialProduct J _ _ h _ ≃
        (∀ i, @SequentialProducts.SequentialProduct (D.blocks i).V _ _ (D.blocks i).jordan _),
      ∀ P a b i,
        D.equiv (P.sp a b).val i = ((e P i).sp (D.coord a i) (D.coord b i)).val := by
  let _ : EuclideanJordan.EuclideanJordanAlgebra J := toLibEJA h
  let D' : @SequentialRules.CentralDecomposition J _ _ (toLibEJA h) :=
    { n := D.n
      blocks := fun i => toLibBlock (D.blocks i)
      equiv := D.equiv
      unit := D.unit
      mul := D.mul }
  obtain ⟨e0, he0⟩ := SequentialRules.CentralDecomposition.componentwise D'
  let e : @SequentialProducts.SequentialProduct J _ _ h _ ≃
      (∀ i, @SequentialProducts.SequentialProduct (D.blocks i).V _ _ (D.blocks i).jordan _) :=
    (spEquiv h).trans (e0.trans (Equiv.piCongrRight fun i => (spEquiv (D.blocks i).jordan).symm))
  refine ⟨e, fun P a b i => ?_⟩
  have h1 := he0 (spEquiv h P) a b i
  have hlhs : ((spEquiv h P).val a b).val = (P.sp a b).val := toLibSP_apply h P a b
  rw [hlhs] at h1
  exact h1

private theorem res_mul_eval {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    (h : SequentialProducts.EuclideanJordanAlgebra J) {a : J}
    (R : @SequentialProducts.Resolution J _ _ h a) (f : ℝ → ℝ) (i : Fin R.n) :
    let _ : EuclideanJordan.EuclideanJordanAlgebra J := toLibEJA h
    R.p i * R.eval f = f (R.eigenvalue i) • R.p i := by
  classical
  let _ : EuclideanJordan.EuclideanJordanAlgebra J := toLibEJA h
  change R.p i * (∑ j, f (R.eigenvalue j) • R.p j) = f (R.eigenvalue i) • R.p i
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · rw [mul_smul_comm, R.idem]
  · intro j _ hji
    rw [mul_smul_comm, R.orth _ _ hji.symm, smul_zero]
  · simp

private theorem res_eigen {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    (h : SequentialProducts.EuclideanJordanAlgebra J) {a : J}
    (R : @SequentialProducts.Resolution J _ _ h a) (i : Fin R.n) :
    let _ : EuclideanJordan.EuclideanJordanAlgebra J := toLibEJA h
    a * R.p i = R.eigenvalue i • R.p i := by
  let _ : EuclideanJordan.EuclideanJordanAlgebra J := toLibEJA h
  calc
    a * R.p i = R.p i * a := h.mul_comm _ _
    _ = R.p i * R.eval id := congrArg (fun x => R.p i * x) R.equation
    _ = _ := res_mul_eval h R id i

private theorem res_inner_eval {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    (h : SequentialProducts.EuclideanJordanAlgebra J) {a : J}
    (R S : @SequentialProducts.Resolution J _ _ h a) (f : ℝ → ℝ) (j : Fin S.n) :
    inner ℝ (R.eval f) (S.p j) = f (S.eigenvalue j) * inner ℝ (1 : J) (S.p j) := by
  let _ : EuclideanJordan.EuclideanJordanAlgebra J := toLibEJA h
  change inner ℝ (∑ i, f (R.eigenvalue i) • R.p i) (S.p j) = _
  rw [← R.complete]
  simp only [sum_inner, real_inner_smul_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases heq : R.eigenvalue i = S.eigenvalue j
  · rw [heq]
  · have he := h.inner_assoc a (R.p i) (S.p j)
    rw [res_eigen h R i, res_eigen h S j, real_inner_smul_left, real_inner_smul_right] at he
    have hz : inner ℝ (R.p i) (S.p j) = 0 :=
      (mul_eq_zero.mp (show (R.eigenvalue i - S.eigenvalue j) *
        inner ℝ (R.p i) (S.p j) = 0 by rw [sub_mul, he, sub_self])).resolve_left
        (sub_ne_zero.mpr heq)
    simp only [hz, mul_zero]

private theorem res_eval_eq {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    (h : SequentialProducts.EuclideanJordanAlgebra J) {a : J}
    (R S : @SequentialProducts.Resolution J _ _ h a) (f : ℝ → ℝ) :
    R.eval f = S.eval f := by
  let w := R.eval f - S.eval f
  have hw (T : @SequentialProducts.Resolution J _ _ h a) (j : Fin T.n) :
      inner ℝ w (T.p j) = 0 := by
    change inner ℝ (R.eval f - S.eval f) (T.p j) = 0
    rw [inner_sub_left, res_inner_eval h R T, res_inner_eval h S T, sub_self]
  have he (T : @SequentialProducts.Resolution J _ _ h a) : inner ℝ w (T.eval f) = 0 := by
    simp [SequentialProducts.Resolution.eval, inner_sum, real_inner_smul_right, hw T]
  apply sub_eq_zero.mp
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp (by
    change inner ℝ w (R.eval f - S.eval f) = 0
    rw [inner_sub_right, he R, he S, sub_self])

private theorem cfc_eq_lib {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    [FiniteDimensional ℝ J] (h : SequentialProducts.EuclideanJordanAlgebra J)
    (f : ℝ → ℝ) (a : J) :
    @SequentialProducts.cfc J _ _ h f a = @SequentialRules.cfc J _ _ (toLibEJA h) _ f a := by
  classical
  let _ : EuclideanJordan.EuclideanJordanAlgebra J := toLibEJA h
  let R0 := SequentialRules.resolve a
  let R : @SequentialProducts.Resolution J _ _ h a :=
    ⟨R0.n, R0.frame.p, R0.frame.orthIdem.idem, R0.frame.orthIdem.orth,
      R0.frame.complete, R0.eigenvalue, R0.equation⟩
  have hne : Nonempty (@SequentialProducts.Resolution J _ _ h a) := ⟨R⟩
  change (if h' : Nonempty (@SequentialProducts.Resolution J _ _ h a) then
      (Classical.choice h').eval f else 0) = R.eval f
  rw [dite_eq_left hne]
  exact res_eval_eq h (Classical.choice hne) R f

private theorem luders_eq_lib {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    [FiniteDimensional ℝ J] (h : SequentialProducts.EuclideanJordanAlgebra J) (a b : J) :
    @SequentialProducts.luders J _ _ h a b = @SequentialRules.luders J _ _ (toLibEJA h) _ a b := by
  unfold SequentialProducts.luders SequentialProducts.sqrt SequentialRules.luders SequentialRules.sqrt
  rw [cfc_eq_lib h Real.sqrt a]
  rfl

private def toLibMatrixModel {J K : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    (h : SequentialProducts.EuclideanJordanAlgebra J) [AddCommGroup K] [Module ℝ K]
    {mul : K → K → K} {conj : K → K} {one : K} {n : ℕ}
    (M : @SequentialProducts.MatrixModel J K _ _ h _ _ mul conj one n) :
    @SequentialRules.MatrixModel J K _ _ (toLibEJA h) _ _ mul conj one n := by
  letI : EuclideanJordan.EuclideanJordanAlgebra J := toLibEJA h
  exact ⟨M.map, M.injective, M.range, M.unit, M.product⟩

private theorem matrix_rigid_bridge
    {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    (h : SequentialProducts.EuclideanJordanAlgebra J) [FiniteDimensional ℝ J]
    (hcase :
      Nonempty (@SequentialProducts.RealModel J _ _ h 1) ∨
      (∃ n, 2 ≤ n ∧ Nonempty (@SequentialProducts.RealModel J _ _ h n)) ∨
      (∃ n, 3 ≤ n ∧ Nonempty (@SequentialProducts.QuaternionModel J _ _ h n)) ∨
      Nonempty (@SequentialProducts.AlbertModel J _ _ h)) :
    ∃ P : @SequentialProducts.SequentialProduct J _ _ h _,
      (∀ a b, (P.sp a b).val = @SequentialProducts.luders J _ _ h a.val b.val) ∧
      ∀ Q : @SequentialProducts.SequentialProduct J _ _ h _, Q = P := by
  let _ : EuclideanJordan.EuclideanJordanAlgebra J := toLibEJA h
  obtain ⟨P0, hP0⟩ := SequentialRules.luders_sufficiency (J := J)
  let P : @SequentialProducts.SequentialProduct J _ _ h _ :=
    (spEquiv h).symm (SequentialRules.Omnibus.onEffects P0)
  have hP_luders : ∀ a b : @SequentialProducts.Effects J _ _ h,
      (P.sp a b).val = @SequentialProducts.luders J _ _ h a.val b.val := fun a b => by
    change P0.sp a.val b.val = _
    rw [hP0 a.val b.val a.property b.property, luders_eq_lib h]
  refine ⟨P, hP_luders, fun Q => ?_⟩
  have hrig : SequentialRules.Rigid (toLibSP h Q) := by
    rcases hcase with h1 | ⟨n, hn, h2⟩ | ⟨n, hn, h3⟩ | h4
    · obtain ⟨M⟩ := h1
      exact SequentialRules.rank_one (toLibSP h Q) (toLibMatrixModel h M)
    · obtain ⟨M⟩ := h2
      exact SequentialRules.rigid (toLibSP h Q) (Or.inl ⟨n, hn, ⟨toLibMatrixModel h M⟩⟩)
    · obtain ⟨M⟩ := h3
      exact SequentialRules.rigid (toLibSP h Q) (Or.inr (Or.inl ⟨n, hn, ⟨toLibMatrixModel h M⟩⟩))
    · obtain ⟨M⟩ := h4
      exact SequentialRules.rigid (toLibSP h Q) (Or.inr (Or.inr ⟨toLibMatrixModel h M⟩))
  let _ := h
  ext a b
  rw [hP_luders a b, luders_eq_lib h, ← toLibSP_apply h Q a b]
  exact hrig a.val b.val a.property b.property

private theorem twistFactor_eq_lib {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    [FiniteDimensional ℝ J] (h : SequentialProducts.EuclideanJordanAlgebra J)
    {n : ℕ} (M : @SequentialProducts.ComplexModel J _ _ h n) (t : ℝ) (a : J) :
    @SequentialProducts.twistFactor J _ _ h n M t a =
      @SequentialRules.twistFactor J _ _ (toLibEJA h) _ n (toLibMatrixModel h M) t a := by
  unfold SequentialProducts.twistFactor SequentialRules.twistFactor
  rw [cfc_eq_lib h, cfc_eq_lib h]
  rfl

private theorem matrix_complex_bridge
    {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    (h : SequentialProducts.EuclideanJordanAlgebra J) [FiniteDimensional ℝ J]
    {n : ℕ} (M : @SequentialProducts.ComplexModel J _ _ h n) (hn : 3 ≤ n) :
    ∃ e : @SequentialProducts.SequentialProduct J _ _ h _ ≃ ℝ,
      ∀ P a b,
        M.map (P.sp a b).val =
          @SequentialProducts.twistFactor J _ _ h n M (e P) a.val * M.map b.val *
            (@SequentialProducts.twistFactor J _ _ h n M (e P) a.val).conjTranspose := by
  let _ : EuclideanJordan.EuclideanJordanAlgebra J := toLibEJA h
  let M' := toLibMatrixModel h M
  obtain ⟨e0, he0⟩ := SequentialRules.Omnibus.complex_parameters M' hn
    (fun P => SequentialRules.complex_classification P M' hn)
    (fun t => SequentialRules.twist_sufficiency M' (by omega) t)
  refine ⟨(spEquiv h).trans e0, fun P a b => ?_⟩
  have h1 := he0 (spEquiv h P) a b
  have hlhs : ((spEquiv h P).val a b).val = (P.sp a b).val := toLibSP_apply h P a b
  rw [hlhs] at h1
  rw [twistFactor_eq_lib h M]
  exact h1

private def toLibSpinModel {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    (h : SequentialProducts.EuclideanJordanAlgebra J) {d : ℕ}
    (M : @SequentialProducts.SpinModel J _ _ h d) :
    @SequentialRules.SpinModel J _ _ (toLibEJA h) d := by
  letI : EuclideanJordan.EuclideanJordanAlgebra J := toLibEJA h
  exact ⟨M.equiv, M.unit, M.mul⟩

private def toLibAxisField {d : ℕ} (A : SequentialProducts.AxisField d) :
    SequentialRules.AxisField d where
  A := fun v => by classical exact if hv : ‖v‖ = 1 then A.toFun ⟨v, hv⟩ else 0
  continuous := by
    classical
    rw [continuousOn_iff_continuous_domRestrict]
    exact A.continuous.congr fun v => by
      change A.toFun v = if hv : ‖v.val‖ = 1 then A.toFun ⟨v.val, hv⟩ else 0
      simp only [v.property, ↓reduceDIte]
  skew := by
    classical
    intro v hv x y
    simp only [hv, ↓reduceDIte]
    exact A.skew ⟨v, hv⟩ x y
  fixes := by
    classical
    intro v hv
    simp only [hv, ↓reduceDIte]
    exact A.fixes ⟨v, hv⟩
  odd := by
    classical
    intro v hv
    have hneg : ‖-v‖ = 1 := by simpa using hv
    simp only [hv, hneg, ↓reduceDIte]
    exact A.odd ⟨v, hv⟩

private def fromLibAxisField {d : ℕ} (A : SequentialRules.AxisField d) :
    SequentialProducts.AxisField d where
  toFun := fun v => A.A v.val
  continuous := continuousOn_iff_continuous_domRestrict.mp A.continuous
  skew := fun v x y => A.skew v.val v.property x y
  fixes := fun v => A.fixes v.val v.property
  odd := fun v => A.odd v.val v.property

private theorem spinRotation_eq_to {d : ℕ} (A : SequentialProducts.AxisField d)
    (a : SequentialProducts.Spin d) :
    SequentialProducts.spinRotation A a = SequentialRules.spinRotation (toLibAxisField A) a := by
  classical
  unfold SequentialProducts.spinRotation SequentialRules.spinRotation
  split_ifs with h
  · rfl
  · have hne : a.2 ≠ 0 := fun hz => h (Or.inl hz)
    have hnorm : ‖‖a.2‖⁻¹ • a.2‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
    have hA : (toLibAxisField A).A (‖a.2‖⁻¹ • a.2) = A.toFun ⟨‖a.2‖⁻¹ • a.2, hnorm⟩ := by
      change (if hv : ‖‖a.2‖⁻¹ • a.2‖ = 1 then A.toFun ⟨‖a.2‖⁻¹ • a.2, hv⟩ else 0) = _
      simp only [hnorm, ↓reduceDIte]
    rw [hA]

private theorem spinRotation_eq_from {d : ℕ} (A : SequentialRules.AxisField d)
    (a : SequentialProducts.Spin d) :
    SequentialProducts.spinRotation (fromLibAxisField A) a = SequentialRules.spinRotation A a := by
  unfold SequentialProducts.spinRotation SequentialRules.spinRotation
  split_ifs with h
  · rfl
  · rfl

private theorem spinOn_eq_to {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    (h : SequentialProducts.EuclideanJordanAlgebra J) {d : ℕ}
    (M : @SequentialProducts.SpinModel J _ _ h d)
    (A : SequentialProducts.AxisField d) (a b : J) :
    @SequentialProducts.spinOn J _ _ h d M A a b =
      @SequentialRules.spinOn J _ _ (toLibEJA h) d (toLibSpinModel h M) (toLibAxisField A) a b := by
  change M.equiv.symm (SequentialProducts.spinProduct A (M.equiv a) (M.equiv b)) =
    M.equiv.symm (SequentialRules.spinProduct (toLibAxisField A) (M.equiv a) (M.equiv b))
  unfold SequentialProducts.spinProduct SequentialRules.spinProduct
  split_ifs
  · rfl
  · rw [spinRotation_eq_to]

private theorem spinOn_eq_from {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    (h : SequentialProducts.EuclideanJordanAlgebra J) {d : ℕ}
    (M : @SequentialProducts.SpinModel J _ _ h d)
    (A : SequentialRules.AxisField d) (a b : J) :
    @SequentialProducts.spinOn J _ _ h d M (fromLibAxisField A) a b =
      @SequentialRules.spinOn J _ _ (toLibEJA h) d (toLibSpinModel h M) A a b := by
  change M.equiv.symm (SequentialProducts.spinProduct (fromLibAxisField A) (M.equiv a) (M.equiv b)) =
    M.equiv.symm (SequentialRules.spinProduct A (M.equiv a) (M.equiv b))
  unfold SequentialProducts.spinProduct SequentialRules.spinProduct
  split_ifs
  · rfl
  · rw [spinRotation_eq_from]

private theorem spin_factor_bridge
    {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    (h : SequentialProducts.EuclideanJordanAlgebra J) [FiniteDimensional ℝ J]
    {d : ℕ} (M : @SequentialProducts.SpinModel J _ _ h d) (hd : 2 ≤ d) :
    ∃ e : @SequentialProducts.SequentialProduct J _ _ h _ ≃ SequentialProducts.AxisField d,
      ∀ P a b, (P.sp a b).val = @SequentialProducts.spinOn J _ _ h d M (e P) a.val b.val := by
  let _ : EuclideanJordan.EuclideanJordanAlgebra J := toLibEJA h
  let M' := toLibSpinModel h M
  let G (P : @SequentialProducts.SequentialProduct J _ _ h _)
      (A : SequentialProducts.AxisField d) : Prop :=
    ∀ a b, (P.sp a b).val = @SequentialProducts.spinOn J _ _ h d M A a.val b.val
  apply SequentialRules.Omnibus.graph_equiv G
  · intro P
    obtain ⟨A0, hA0, huniq⟩ := SequentialRules.ProofSupply.spin_classification (toLibSP h P) M' hd
    refine ⟨fromLibAxisField A0, ?_, ?_⟩
    · intro a b
      rw [← toLibSP_apply h P a b, hA0 a.val b.val a.property b.property, spinOn_eq_from]
    · intro B hB
      have hB' : SequentialRules.Agrees (toLibSP h P).sp (SequentialRules.spinOn M' (toLibAxisField B)) := by
        intro a b ha hb
        rw [toLibSP_apply h P ⟨a, ha⟩ ⟨b, hb⟩, hB ⟨a, ha⟩ ⟨b, hb⟩, spinOn_eq_to]
      have hfeq := huniq (toLibAxisField B) hB'
      apply SequentialProducts.AxisField.ext
      funext v
      have hv := hfeq v.val v.property
      have hval : (toLibAxisField B).A v.val = B.toFun v := by
        classical
        change (if h' : ‖v.val‖ = 1 then B.toFun ⟨v.val, h'⟩ else 0) = B.toFun v
        simp only [v.property, ↓reduceDIte]
      rw [hval] at hv
      exact hv
  · intro A
    obtain ⟨P0, hP0⟩ := SequentialRules.Omnibus.spin_realize M' hd (toLibAxisField A)
    refine ⟨(spEquiv h).symm (SequentialRules.Omnibus.onEffects P0), fun a b => ?_⟩
    change P0.sp a.val b.val = _
    rw [hP0 a.val b.val a.property b.property, spinOn_eq_to]
  · intro P Q A hP hQ
    let _ := h
    ext a b
    exact (hP a b).trans (hQ a b).symm

end
end PrivateBridge

@[expose] public section
noncomputable section
open scoped BigOperators
namespace SequentialProducts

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
        D.equiv (P.sp a b).val i = ((e P i).sp (D.coord a i) (D.coord b i)).val :=
  block_decomposition_bridge inferInstance D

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
              (twistFactor M (e P) a.val).conjTranspose) :=
  ⟨matrix_rigid_bridge inferInstance, fun M hn => matrix_complex_bridge inferInstance M hn⟩

/-- Theorem 3 (Two-level systems / spin factors): on a spin factor `V_d` (`d >= 2`),
the sequential products are in bijection with continuous odd maps `A : S^{d-1} -> so(d)`
satisfying `A(v) v = 0` so the rotation fixes v. -/
theorem spin_factor_classification
    {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]
    {d : ℕ} (M : SpinModel J d) (hd : 2 ≤ d) :
    ∃ e : SequentialProduct J ≃ AxisField d,
      ∀ P a b, (P.sp a b).val = spinOn M (e P) a.val b.val :=
  spin_factor_bridge inferInstance M hd

end SequentialProducts
