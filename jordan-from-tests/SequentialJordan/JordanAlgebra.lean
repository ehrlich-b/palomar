/-
Copyright (c) 2026 Bryan Ehrlich and The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich, The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Algebra.Jordan.Basic
public import Mathlib.Algebra.Module.Submodule.Bilinear
public import Mathlib.Algebra.Regular.SMul
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination

/-!
# The fundamental formula of Jordan algebras

From the library Tau Ceti: parts of `Algebra/Regular/SMul.lean` and of `Basic.lean`, `Quadratic.lean`,
`PowerAssoc.lean` and `FundamentalFormula.lean` in `Algebra/Jordan`.
-/

@[expose] public section

namespace TauCeti
/-- Invertibility of `2` in the scalar ring makes doubling injective on the module. -/
theorem isSMulRegular_two (R J : Type*) [CommRing R] [AddCommGroup J] [Module R J]
    [Invertible (2 : R)] : IsSMulRegular J (2 : ℕ) := by
  intro x y h
  apply (isUnit_of_invertible (2 : R)).isSMulRegular J
  simpa only [← Nat.cast_smul_eq_nsmul R, Nat.cast_ofNat] using h
end TauCeti
namespace TauCeti.Jordan

/-- The evaluated four-variable linearized Jordan identity, with no `2`-torsion. -/
theorem mul_mul_mul_sub_add_add_eq_zero {J : Type*} [NonUnitalNonAssocCommRing J]
    [IsCommJordan J] (h2 : IsSMulRegular J (2 : ℕ)) (a b c d : J) :
    a * (b * c * d) - b * c * (a * d) + (b * (c * a * d) - c * a * (b * d)) +
      (c * (a * b * d) - a * b * (c * d)) = 0 := by
  apply h2
  have h := DFunLike.congr_fun (two_nsmul_lie_lmul_lmul_add_add_eq_zero a b c) d
  simp only [Ring.lie_def] at h
  -- Evaluation of AddMonoid.End respects its pointwise operations and composition by definition.
  exact h.trans (smul_zero _).symm
end TauCeti.Jordan

namespace TauCeti.Jordan

variable (R : Type*) {J : Type*} [CommSemiring R]
section NonUnital

variable [NonUnitalNonAssocRing J] [Module R J] [SMulCommClass R J J]

/-- The quadratic representation of a Jordan algebra, defined even without the Jordan identity. -/
def quadratic (x : J) : Module.End R J :=
  (2 : R) • (LinearMap.mulLeft R x ^ 2) - LinearMap.mulLeft R (x * x)

/-- The quadratic representation in terms of left multiplication operators. -/
theorem quadratic_def (x : J) :
    quadratic R x = (2 : R) • (LinearMap.mulLeft R x ^ 2) - LinearMap.mulLeft R (x * x) := (rfl)

/-- The action of the quadratic representation on a vector. -/
theorem quadratic_apply (x y : J) :
    quadratic R x y = (2 : R) • (x * (x * y)) - x * x * y := by
  simp only [quadratic_def, LinearMap.sub_apply, LinearMap.smul_apply, pow_two,
    mul_apply_eq_comp, LinearMap.mulLeft_apply]

end NonUnital

section Unital

variable [NonAssocRing J] [Module R J] [SMulCommClass R J J]

/-- The quadratic representation sends the unit to the identity operator. -/
@[simp]
theorem quadratic_one : quadratic R (1 : J) = 1 := by
  ext y
  simp [quadratic_apply, two_smul]

/-- Applying the quadratic representation of `x` to the unit gives the square of `x`. -/
@[simp]
theorem quadratic_apply_one (x : J) : quadratic R x 1 = x * x := by
  simp [quadratic_apply, two_smul]

end Unital

end TauCeti.Jordan

namespace TauCeti.Jordan

variable {J : Type*} [NonAssocCommRing J] [IsCommJordan J]

/-- The recursion for the multiplication operator of a power: multiplying by `x ^ (n + 2)` is
`2 L (x ^ (n + 1)) L x + L (x * x) L (x ^ n) - L (x ^ n) L x L x - L x L x L (x ^ n)`. -/
theorem npowRec_add_two_mul (h2 : IsSMulRegular J (2 : ℕ)) (x y : J) (n : ℕ) :
    npowRec (n + 2) x * y =
      2 • (npowRec (n + 1) x * (x * y)) + x * x * (npowRec n x * y) -
        npowRec n x * (x * (x * y)) - x * (x * (npowRec n x * y)) := by
  have h := mul_mul_mul_sub_add_add_eq_zero h2 (npowRec n x) x y x
  simp only [npowRec] at h ⊢
  -- Both sides are normalized by ordered commutativity rewriting; `abel` then matches terms.
  simp only [mul_comm] at h ⊢
  rw [← sub_eq_zero, ← h]
  abel

/-- An additive map commuting with multiplication by `x` and by `x * x` commutes with
multiplication by every power of `x`. -/
theorem map_npowRec_mul_of_map_mul {F : Type*} [FunLike F J J] [AddMonoidHomClass F J J]
    (h2 : IsSMulRegular J (2 : ℕ)) {x : J} {f : F} (h₁ : ∀ y, f (x * y) = x * f y)
    (h₂ : ∀ y, f (x * x * y) = x * x * f y) (n : ℕ) (y : J) :
    f (npowRec n x * y) = npowRec n x * f y := by
  induction n using Nat.twoStepInduction generalizing y with
  | zero => simp only [npowRec, one_mul]
  | one => simpa only [npowRec, one_mul] using h₁ y
  | more n ih₀ ih₁ =>
    simp only [npowRec_add_two_mul h2, map_sub, map_add, map_nsmul, h₁, h₂, ih₀, ih₁]

/-- Multiplication by `x` commutes with multiplication by a power of `x`. -/
private theorem mul_left_comm_self_npowRec (h2 : IsSMulRegular J (2 : ℕ)) (x : J) (n : ℕ)
    (y : J) : x * (npowRec n x * y) = npowRec n x * (x * y) :=
  map_npowRec_mul_of_map_mul (f := AddMonoidHom.mulLeft x) h2 (fun _ => rfl)
    (fun y => (IsJordan.lmul_lmul_comm_lmul x y).symm) n y

/-- Multiplication by `x * x` commutes with multiplication by a power of `x`. -/
private theorem mul_left_comm_mul_self_npowRec (h2 : IsSMulRegular J (2 : ℕ)) (x : J) (n : ℕ)
    (y : J) : x * x * (npowRec n x * y) = npowRec n x * (x * x * y) :=
  map_npowRec_mul_of_map_mul (f := AddMonoidHom.mulLeft (x * x)) h2
    (fun y => IsJordan.lmul_lmul_comm_lmul x y) (fun _ => rfl) n y

/-- Multiplications by two powers of the same element commute. -/
theorem mul_left_comm_npowRec (h2 : IsSMulRegular J (2 : ℕ)) (x : J) (m n : ℕ) (y : J) :
    npowRec m x * (npowRec n x * y) = npowRec n x * (npowRec m x * y) :=
  map_npowRec_mul_of_map_mul (f := AddMonoidHom.mulLeft (npowRec m x)) h2
    (fun y => (mul_left_comm_self_npowRec h2 x m y).symm)
    (fun y => (mul_left_comm_mul_self_npowRec h2 x m y).symm) n y

/-- Power-associativity: `x ^ (m + n) = x ^ m * x ^ n` for the recursive powers. -/
protected theorem npowRec_add (h2 : IsSMulRegular J (2 : ℕ)) (x : J) (m n : ℕ) :
    npowRec (m + n) x = npowRec m x * npowRec n x := by
  induction n with
  | zero => simp only [npowRec, add_zero, mul_one]
  | succ n ih =>
    rw [← add_assoc, npowRec, ih, npowRec, mul_comm _ x, mul_left_comm_self_npowRec h2,
      mul_comm x]

section Module

variable (R : Type*) [CommSemiring R] [Module R J] [SMulCommClass R J J]

/-- The multiplication operators of two powers of the same element commute. -/
theorem commute_mulLeft_npowRec (h2 : IsSMulRegular J (2 : ℕ)) (x : J) (m n : ℕ) :
    Commute (LinearMap.mulLeft R (npowRec m x)) (LinearMap.mulLeft R (npowRec n x)) :=
  LinearMap.ext (mul_left_comm_npowRec h2 x m n)

variable {R}

/-- The span of the powers of `x` is closed under the product. -/
theorem mul_mem_span_range_npowRec [IsScalarTower R J J] (h2 : IsSMulRegular J (2 : ℕ))
    {x u v : J}
    (hu : u ∈ Submodule.span R (Set.range fun n => npowRec n x))
    (hv : v ∈ Submodule.span R (Set.range fun n => npowRec n x)) :
    u * v ∈ Submodule.span R (Set.range fun n => npowRec n x) := by
  refine Submodule.map₂_le (f := LinearMap.mul R J).mp ?_ u hu v hv
  rw [Submodule.map₂_span_span, Submodule.span_le]
  rintro _ ⟨_, ⟨m, rfl⟩, _, ⟨n, rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨m + n, Jordan.npowRec_add h2 x m n⟩

/-- Multiplications by two elements of the span of the powers of `x` commute. -/
theorem mul_left_comm_of_mem_span_range_npowRec [IsScalarTower R J J]
    (h2 : IsSMulRegular J (2 : ℕ)) {x u v : J}
    (hu : u ∈ Submodule.span R (Set.range fun n => npowRec n x))
    (hv : v ∈ Submodule.span R (Set.range fun n => npowRec n x)) (y : J) :
    u * (v * y) = v * (u * y) := by
  induction hu using Submodule.span_induction generalizing y with
  | mem _ hu =>
    obtain ⟨m, rfl⟩ := hu
    induction hv using Submodule.span_induction generalizing y with
    | mem _ hv =>
      obtain ⟨n, rfl⟩ := hv
      exact mul_left_comm_npowRec h2 x m n y
    | zero => simp only [zero_mul, mul_zero]
    | add _ _ _ _ h h' => simp only [add_mul, mul_add, h, h']
    | smul _ _ _ h => simp only [smul_mul_assoc, mul_smul_comm, h]
  | zero => simp only [zero_mul, mul_zero]
  | add _ _ _ _ h h' => simp only [add_mul, mul_add, h, h']
  | smul _ _ _ h => simp only [smul_mul_assoc, mul_smul_comm, h]
end Module
end TauCeti.Jordan
namespace TauCeti.Jordan

variable {J : Type*}

private def triple [Mul J] [Add J] [Sub J] (x y z : J) : J :=
  x * (y * z) + x * y * z - y * (x * z)

private theorem triple_outer_comm [CommMagma J] [AddCommMagma J] [Sub J] (x y z : J) :
    triple x y z = triple z y x := by
  simp only [triple, mul_comm, add_comm]

variable (R : Type*) [CommSemiring R] [NonUnitalNonAssocCommRing J] [Module R J]
  [SMulCommClass R J J]

private theorem triple_self (x y : J) : triple x y x = quadratic R x y := by
  simp only [triple, quadratic_apply, two_smul, mul_comm]

variable [IsCommJordan J] (h₂ : IsSMulRegular J (2 : ℕ))

include h₂

-- The last two terms use commutation of left multiplication by x and by x * x.
private theorem triple_quadratic (x y z : J) :
    triple x y (quadratic R x z) = quadratic R x (triple y x z) := by
  have L := mul_mul_mul_sub_add_add_eq_zero h₂
  linear_combination (norm := skip)
    L x x y (x * z) - L (x * y) x x z - (2 : ℕ) • L (x * z) x y x +
      x * ((2 : ℕ) • L x y z x - L x x y z) -
      IsJordan.lmul_lmul_comm_lmul x (y * z) - y * IsJordan.lmul_lmul_comm_lmul x z
  simp only [triple, quadratic_apply, two_smul, mul_add, mul_sub, mul_zero, mul_comm]
  abel

-- Double both sides so the linearized identities have integral coefficients.
private theorem triple_quadratic_left (x y z : J) :
    triple (quadratic R x y) y z = triple x (quadratic R y x) z := by
  have L := mul_mul_mul_sub_add_add_eq_zero h₂
  apply h₂
  linear_combination (norm := skip)
    L (x * x) y y z + L (y * y) x x z - (2 : ℕ) • ((2 : ℕ) • L (x * y) x y z) +
      (2 : ℕ) • (z * (L x y y x - L x x y y))
  simp only [triple, quadratic_apply, two_smul, mul_add, add_mul, mul_sub, mul_zero, mul_comm]
  abel

-- Subtract the equations at x + w and x - w, then remove the cubic term in w.
-- Polarizing the equal-pair identity in y cancels the remaining mixed terms.
private theorem two_triple_triple (x y z w : J) :
    (2 : ℕ) • triple x y (triple x z w) =
      triple (quadratic R x y) z w + quadratic R x (triple y w z) := by
  apply h₂
  have h := triple_quadratic R h₂
  have k := triple_quadratic_left R h₂
  linear_combination (norm := skip)
    h (x + w) y z - h (x - w) y z -
      (2 : ℕ) • (h w y z + k x (y + z) w - k x y w - k x z w)
  simp only [triple, quadratic_apply, two_smul, mul_add, add_mul, mul_sub, mul_comm]
  abel

/-- **The fundamental formula.** In a Jordan algebra without `2`-torsion, the quadratic
representation satisfies `Q(Q(x)y) = Q(x) ∘ Q(y) ∘ Q(x)`. -/
theorem fundamentalFormula (x y : J) :
    quadratic R (quadratic R x y) = quadratic R x ∘ₗ quadratic R y ∘ₗ quadratic R x := by
  refine LinearMap.ext fun z ↦ ?_
  -- Move Q(x) out twice, then apply the polarized identity with x and y exchanged.
  have h := two_triple_triple R h₂ x y z (quadratic R x y)
  rw [triple_quadratic R h₂, triple_outer_comm z x y, triple_quadratic R h₂, triple_self R,
    ← triple_quadratic_left R h₂, ← map_nsmul] at h
  rw [two_triple_triple R h₂, triple_self R, map_add] at h
  exact (add_left_cancel (h.trans (add_comm _ _))).symm

end TauCeti.Jordan
