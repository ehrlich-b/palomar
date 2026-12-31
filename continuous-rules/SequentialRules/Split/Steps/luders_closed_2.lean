module

public import SequentialRules.Lib.Established

@[expose] public section


noncomputable section
open EuclideanJordan
open scoped BigOperators

namespace SequentialRules.Split.Steps.Core

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

theorem luders_closed_2 (a : J) (ha : Positive a) : Positive (sqrt a) ∧ Q (sqrt a) 1 = a := by
  classical
  let R := resolve a
  have hspec : a = ∑ i, R.eigenvalue i • R.frame.p i := R.equation
  have hp (i : Fin R.n) : Positive (R.frame.p i) :=
    ⟨R.frame.p i, R.frame.orthIdem.idem i⟩
  have horth (i j : Fin R.n) (hij : i ≠ j) :
      inner ℝ (R.frame.p i) (R.frame.p j) = 0 := by
    have hmul : R.frame.p j * R.frame.p i = 0 := R.frame.orthIdem.orth j i (Ne.symm hij)
    have hone : R.frame.p j * (1 : J) = R.frame.p j := by
      exact (EuclideanJordanAlgebra.mul_comm _ _).trans
        (EuclideanJordanAlgebra.one_mul _)
    have hassoc := EuclideanJordanAlgebra.inner_assoc (R.frame.p j) (R.frame.p i) (1 : J)
    rw [hone] at hassoc
    calc
      inner ℝ (R.frame.p i) (R.frame.p j) = inner ℝ (R.frame.p j * R.frame.p i) 1 := hassoc.symm
      _ = 0 := by rw [hmul]; simp
  have hcoef (i : Fin R.n) : 0 ≤ R.eigenvalue i := by
    have hdual := (SequentialRules.square_cone_selfdual a).mp ha (R.frame.p i) (hp i)
    have hinner : inner ℝ a (R.frame.p i) =
        R.eigenvalue i * inner ℝ (R.frame.p i) (R.frame.p i) := by
      calc
        inner ℝ a (R.frame.p i) =
            inner ℝ (∑ j, R.eigenvalue j • R.frame.p j) (R.frame.p i) :=
              congrArg (fun x : J => inner ℝ x (R.frame.p i)) hspec
        _ = R.eigenvalue i * inner ℝ (R.frame.p i) (R.frame.p i) := by
          rw [sum_inner, Finset.sum_eq_single i]
          · rw [real_inner_smul_left]
          · intro j hj hji
            rw [real_inner_smul_left, horth j i hji, mul_zero]
          · simp
    have hne : inner ℝ (R.frame.p i) (R.frame.p i) ≠ 0 := by
      intro h
      exact R.frame.primitive i |>.ne_zero (inner_self_eq_zero.mp h)
    have hpos : 0 < inner ℝ (R.frame.p i) (R.frame.p i) :=
      lt_of_le_of_ne real_inner_self_nonneg (Ne.symm hne)
    rw [hinner] at hdual
    nlinarith
  have hprod (u v : Fin R.n → ℝ) :
      (∑ i, u i • R.frame.p i) * (∑ i, v i • R.frame.p i) =
        ∑ i, (u i * v i) • R.frame.p i := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · simp [mul_smul_comm, R.frame.orthIdem.idem i, smul_smul,
        mul_comm]
    · intro j hj hji
      simp [smul_mul_assoc, mul_smul_comm,
        R.frame.orthIdem.orth i j (Ne.symm hji)]
    · simp
  have hsqrt : sqrt a = ∑ i, Real.sqrt (R.eigenvalue i) • R.frame.p i := by
    simp [sqrt, cfc, R]
  have hcoefSq (i : Fin R.n) :
      Real.sqrt (R.eigenvalue i) * Real.sqrt (R.eigenvalue i) = R.eigenvalue i := by
    simpa [pow_two] using Real.sq_sqrt (hcoef i)
  have hcoefSq' (i : Fin R.n) :
      Real.sqrt (Real.sqrt (R.eigenvalue i)) * Real.sqrt (Real.sqrt (R.eigenvalue i)) =
        Real.sqrt (R.eigenvalue i) := by
    rw [← pow_two]
    exact Real.sq_sqrt (Real.sqrt_nonneg _)
  have hsq : sqrt a * sqrt a = a := by
    rw [hsqrt, hprod]
    simp_rw [hcoefSq]
    exact hspec.symm
  have hpossqrt : Positive (sqrt a) := by
    refine ⟨∑ i, Real.sqrt (Real.sqrt (R.eigenvalue i)) • R.frame.p i, ?_⟩
    rw [hprod]
    simp_rw [hcoefSq']
    exact hsqrt.symm
  refine ⟨hpossqrt, ?_⟩
  change (2 : ℝ) • (sqrt a * (sqrt a * (1 : J))) -
    (sqrt a * sqrt a) * (1 : J) = a
  rw [EuclideanJordanAlgebra.mul_one', EuclideanJordanAlgebra.mul_one', hsq]
  module

end SequentialRules.Split.Steps.Core
