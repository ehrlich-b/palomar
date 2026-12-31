/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.UnitInterval

/-!
# Convex normal sequential effect algebras are unit intervals of JB-algebras

An *effect* is a yes/no measurement. Two effects may have a sum `x ⊕ y`, an effect can be scaled by a
number in `[0,1]`, and `x ◦ y` means "first `x`, then `y`". Definition 2.1 of Higuchi's October 2026
text collects the axioms for these three operations; `SEA` below states them on a bare type, with no
order, norm or vector space assumed.

* `order_representation` is the statement asked for in Open Problem 1.1 of that text: every such algebra
  is order isomorphic to the interval `[0,1]` of a real unital JB-algebra, in every dimension.
* `representation` says more. The same bijection keeps `0`, `1`, sums and scalars, `x ◦ x` becomes
  the Jordan square, and for a sharp `p` the map `x ↦ p ◦ x` becomes `2p(px) - px`.
* `compressible_and_quadratic` derives from the definition the two laws that Open Problem 2.1 asks about.
  They were extra axioms before.

The question is older than that text: van de Wetering asked it in 2018 for limits of sequences
(arXiv:1803.08453, last section), A. Westerbaan, B. Westerbaan and van de Wetering in 2020
(arXiv:2004.12749v2, p. 20), and van de Wetering again in a thesis of 2021 (arXiv:2101.03608, Remark
5.2.32).

The three theorems speak about the given product `◦` only where they say so. Two different products
can give the same JB-algebra, so `x ◦ y` isn't claimed to be the standard product for all `x` and `y`.
Everything the statements mention is defined in this file or in Mathlib.

## Reference

J. R. Higuchi, *Partial representation results and open problems for convex normal sequential effect
algebras*, 13 October 2026, doi:10.5281/zenodo.23338557, Definitions 2.1 and 2.2 (p. 3), Open Problems
1.1 (p. 2) and 2.1 (p. 3).
-/

@[expose] public section

namespace NormalSEA

universe u
variable {E : Type u}

/-! ## The algebra: a bare type with a partial sum, scalars and a product

`s x y = some w` means that the sum `x ⊕ y` exists and is `w`. -/

/-- `x ≤ y` when some `z` completes `x` to `y`. -/
def Below (s : E → E → Option E) (x y : E) : Prop := ∃ z, s x z = some y

/-- `x` and `y` commute for the product `m`. -/
def Compatible (m : E → E → E) (x y : E) : Prop := m x y = m y x

/-- A nonempty upward directed set, of any size. -/
def Up (s : E → E → Option E) (D : Set E) : Prop := D.Nonempty ∧ DirectedOn (Below s) D

/-- `b` is the least upper bound of `D`. -/
def Supremum (s : E → E → Option E) (D : Set E) (b : E) : Prop :=
  (∀ d ∈ D, Below s d b) ∧ ∀ c, (∀ d ∈ D, Below s d c) → Below s b c

/-- A **convex normal sequential effect algebra** (Definition 2.1). -/
structure SEA (E : Type u) where
  zero : E
  one : E
  /-- The complement, `x` with `compl x` sums to `one`. -/
  compl : E → E
  unit_eq : one = compl zero
  /-- The partial sum. `none` means that the sum isn't defined. -/
  sum : E → E → Option E
  swap : ∀ x y w, sum x y = some w → sum y x = some w
  add_zero : ∀ x, sum x zero = some x
  assoc : ∀ x y z w t, sum x y = some w → sum w z = some t →
    ∃ v, sum y z = some v ∧ sum x v = some t
  add_compl : ∀ x, sum x (compl x) = some one
  unique_compl : ∀ x y, sum x y = some one → y = compl x
  add_one : ∀ x w, sum x one = some w → x = zero
  /-- Scalars in `[0,1]`. -/
  act : unitInterval → E → E
  scale_scale : ∀ r s x, act r (act s x) = act (r * s) x
  scale_one : ∀ x, act 1 x = x
  scale_add : ∀ (r s : unitInterval) (x : E) (h : r.val + s.val ≤ 1),
    sum (act r x) (act s x) = some (act ⟨r.val + s.val, add_nonneg r.property.1 s.property.1, h⟩ x)
  scale_sum : ∀ r x y w, sum x y = some w → sum (act r x) (act r y) = some (act r w)
  /-- The sequential product `x ◦ y`, defined for all pairs. -/
  seq : E → E → E
  /-- S1: `x ◦ (y ⊕ z) = (x ◦ y) ⊕ (x ◦ z)`. -/
  S1 : ∀ x y z w, sum y z = some w → sum (seq x y) (seq x z) = some (seq x w)
  /-- S2: `1 ◦ x = x`. -/
  S2 : ∀ x, seq one x = x
  /-- S3: `x ◦ y = 0` gives `y ◦ x = 0`. -/
  S3 : ∀ x y, seq x y = zero → seq y x = zero
  /-- S4: if `x` and `y` commute, so do `x` and the complement of `y`, and
  `x ◦ (y ◦ z) = (x ◦ y) ◦ z` for every `z`. -/
  S4 : ∀ x y, Compatible seq x y → Compatible seq x (compl y) ∧
    ∀ z, seq x (seq y z) = seq (seq x y) z
  /-- S5: what commutes with `x` and `y` commutes with `x ◦ y`, and with `x ⊕ y` if it exists. -/
  S5 : ∀ z x y, Compatible seq z x → Compatible seq z y →
    Compatible seq z (seq x y) ∧ ∀ w, sum x y = some w → Compatible seq z w
  /-- N1: every nonempty directed set has a supremum. -/
  N1 : ∀ D, Up sum D → ∃ b, Supremum sum D b
  /-- N2: `x ◦ ·` keeps directed suprema. -/
  N2 : ∀ x D b, Up sum D → Supremum sum D b → Supremum sum (seq x '' D) (seq x b)
  /-- N3: what commutes with every member of a directed set commutes with its supremum. -/
  N3 : ∀ x D b, Up sum D → Supremum sum D b →
    (∀ d ∈ D, Compatible seq x d) → Compatible seq x b

/-- The order of the algebra. -/
def SEA.le (F : SEA E) : E → E → Prop := Below F.sum

/-- A sharp effect is an idempotent of the sequential product. -/
def Sharp (F : SEA E) (p : E) : Prop := F.seq p p = p

/-- A state: additive, homogeneous and normalized, with values in `[0,1]`. No normality. -/
structure State (F : SEA E) where
  value : E → unitInterval
  additive : ∀ x y z, F.sum x y = some z → (value z).val = (value x).val + (value y).val
  scalar : ∀ r x, (value (F.act r x)).val = r.val * (value x).val
  normalized : (value F.one).val = 1

/-- A state that is certain of the sharp effect `p` doesn't see that `p` was measured first. -/
def Compressible (F : SEA E) : Prop :=
  ∀ p, Sharp F p → ∀ (a : E) (ω : State F), (ω.value p).val = 1 → ω.value (F.seq p a) = ω.value a

/-- `q ◦ (p ◦ q) = (q ◦ p) ◦ (q ◦ p)` for sharp `p` and `q`. -/
def Quadratic (F : SEA E) : Prop :=
  ∀ p q, Sharp F p → Sharp F q → F.seq q (F.seq p q) = F.seq (F.seq q p) (F.seq q p)

/-! ## The target: real unital JB-algebras -/

/-- A real unital **JB-algebra** (Definition 2.2) on a real normed space, with product `star a b`.
Completeness is the instance `CompleteSpace A` in the theorems. No associative algebra is assumed
around it, so the exceptional ones are included, and so is the zero algebra. -/
structure JB (A : Type u) [NormedAddCommGroup A] [NormedSpace ℝ A] where
  star : A →ₗ[ℝ] A →ₗ[ℝ] A
  comm : ∀ a b, star a b = star b a
  unit : A
  left : ∀ a, star unit a = a
  jordan : ∀ a b, star (star (star a a) b) a = star (star a a) (star b a)
  bound : ∀ a b, ‖star a b‖ ≤ ‖a‖ * ‖b‖
  square : ∀ a, ‖star a a‖ = ‖a‖ ^ 2
  monotone : ∀ a b, ‖star a a‖ ≤ ‖star a a + star b b‖

variable {A : Type u} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- `a ≤ b` when `b - a` is a square. -/
def JB.le (J : JB A) (a b : A) : Prop := ∃ c, b - a = J.star c c

/-- The interval `[0,1]` of a JB-algebra. -/
def JB.interval (J : JB A) := {a : A // J.le 0 a ∧ J.le a J.unit}

/-- `f` is an isomorphism for everything but the product: zero, unit, order, sums and scalars. A sum
is defined in `E` exactly when the sum in `A` stays in the interval. -/
structure IsConvexIso (F : SEA E) (J : JB A) (f : E ≃ J.interval) : Prop where
  zero : (f F.zero).val = 0
  one : (f F.one).val = J.unit
  order : ∀ x y, F.le x y ↔ J.le (f x).val (f y).val
  sum : ∀ x y z, F.sum x y = some z ↔ (f x).val + (f y).val = (f z).val
  scalar : ∀ r x, (f (F.act r x)).val = r.val • (f x).val

/-! ## The theorems -/

/-- This is the statement asked for in Higuchi's Open Problem 1.1. Every convex normal sequential
effect algebra is order isomorphic to the unit interval of a real unital JB-algebra. -/
theorem order_representation (F : SEA E) :
    ∃ (A : Type u) (_ : NormedAddCommGroup A) (_ : NormedSpace ℝ A) (_ : CompleteSpace A)
      (J : JB A) (f : E ≃ J.interval), ∀ x y, F.le x y ↔ J.le (f x).val (f y).val := sorry

/-- **The full form.** The bijection also keeps zero, unit, sums and scalars. The product `x ◦ x` is
the Jordan square, and a sharp first factor acts as the quadratic map `x ↦ 2p(px) - px`. -/
theorem representation (F : SEA E) :
    ∃ (A : Type u) (_ : NormedAddCommGroup A) (_ : NormedSpace ℝ A) (_ : CompleteSpace A)
      (J : JB A) (f : E ≃ J.interval), IsConvexIso F J f ∧
      (∀ x, (f (F.seq x x)).val = J.star (f x).val (f x).val) ∧
      ∀ p, Sharp F p → ∀ x, (f (F.seq p x)).val =
        (2 : ℝ) • J.star (f p).val (J.star (f p).val (f x).val) - J.star (f p).val (f x).val := sorry

/-- Compressibility and quadraticity follow from the axioms. Higuchi's Open Problem 2.1 asks for this. -/
theorem compressible_and_quadratic (F : SEA E) : Compressible F ∧ Quadratic F := sorry

end NormalSEA
