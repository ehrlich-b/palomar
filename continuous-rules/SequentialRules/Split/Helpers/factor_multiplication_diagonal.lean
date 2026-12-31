module

public import SequentialRules.PhysicsDefinitions


@[expose] public section

noncomputable section
open scoped BigOperators
open EuclideanJordan
open scoped ComplexOrder
namespace SequentialRules.Split.Helpers.Core

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

theorem factor_multiplication_diagonal {n : ℕ} (M : ComplexModel J n) (t : ℝ) {m : ℕ} (F : JordanFrame J m) (u v : Fin m → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    twistFactor M t ((∑ i, u i • F.p i) * (∑ i, v i • F.p i)) =
      twistFactor M t (∑ i, u i • F.p i) * twistFactor M t (∑ i, v i • F.p i) := by
  classical
  have hmodel (x y : J) : (2 : ℝ) • M.map (x * y) =
      M.map x * M.map y + M.map y * M.map x := by
    rw [M.product]
    change (2 : ℝ) • ((1 / 2 : ℝ) • (M.map x * M.map y + M.map y * M.map x)) = _
    norm_num [smul_smul]
  have two_ne : (2 : ℝ) ≠ 0 := by norm_num
  -- The matrix images of a Jordan frame are orthogonal idempotents.
  have hmatrix {k : ℕ} (G : JordanFrame J k) (i j : Fin k) :
      M.map (G.p i) * M.map (G.p j) = if i = j then M.map (G.p i) else 0 := by
    have hid (l : Fin k) : M.map (G.p l) * M.map (G.p l) = M.map (G.p l) := by
      apply smul_right_injective _ two_ne
      simpa only [G.orthIdem.idem l, two_smul] using (hmodel (G.p l) (G.p l)).symm
    by_cases hij : i = j
    · subst j
      simpa using hid i
    · rw [if_neg hij]
      let P := M.map (G.p i)
      let Q := M.map (G.p j)
      have hP : P * P = P := hid i
      have h0 : P * Q + Q * P = 0 := by
        simpa only [G.orthIdem.orth i j hij, map_zero, smul_zero] using
          (hmodel (G.p i) (G.p j)).symm
      have hL : P * Q + P * Q * P = 0 := by
        simpa only [mul_add, ← mul_assoc, hP, mul_zero] using
          congrArg (fun X => P * X) h0
      have hR : P * Q * P + Q * P = 0 := by
        simpa only [add_mul, mul_assoc, hP, zero_mul] using
          congrArg (fun X => X * P) h0
      have hcomm : P * Q = Q * P :=
        add_right_cancel ((hL.trans hR.symm).trans (add_comm _ _))
      apply (smul_eq_zero_iff_right two_ne).mp
      simpa only [← hcomm, two_smul] using h0
  have hdiag : (∑ i, u i • F.p i) * (∑ i, v i • F.p i) = ∑ i, (u i * v i) • F.p i := by
    simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [F.orthIdem.idem i]
    · intro j _ hji
      rw [F.orthIdem.orth i j (Ne.symm hji), smul_zero]
    · simp
  have hleft {k : ℕ} (G : JordanFrame J k) (r : Fin k → ℂ) (i : Fin k) :
      M.map (G.p i) * (∑ j, r j • M.map (G.p j)) = r i • M.map (G.p i) := by
    simp only [Finset.mul_sum, Matrix.mul_smul, hmatrix, smul_ite, smul_zero, Fintype.sum_ite_eq]
  have hright {k : ℕ} (G : JordanFrame J k) (r : Fin k → ℂ) (i : Fin k) :
      (∑ j, r j • M.map (G.p j)) * M.map (G.p i) = r i • M.map (G.p i) := by
    simp only [Finset.sum_mul, Matrix.smul_mul, hmatrix, smul_ite, smul_zero, Fintype.sum_ite_eq']
  have hcomp {k : ℕ} (G : JordanFrame J k) : (∑ i, M.map (G.p i)) = 1 := by
    rw [← map_sum, G.complete]
    apply Matrix.ext
    intro i j
    rw [M.unit, Matrix.one_apply]
  have hsmul (r : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) : r • A = (r : ℂ) • A := rfl
  have hmap {k : ℕ} (G : JordanFrame J k) (r : Fin k → ℝ) :
      M.map (∑ i, r i • G.p i) = ∑ i, (r i : ℂ) • M.map (G.p i) := by
    simp only [map_sum, map_smul, hsmul]
  let c (x : ℝ) : ℂ := (Real.sqrt x : ℂ) * Complex.exp (((t * Real.log x : ℝ) : ℂ) * Complex.I)
  have hc (x : ℝ) : c x = ((Real.sqrt x * Real.cos (t * Real.log x) : ℝ) : ℂ) +
      Complex.I * ((Real.sqrt x * Real.sin (t * Real.log x) : ℝ) : ℂ) := by
    dsimp only [c]
    rw [Complex.exp_ofReal_mul_I]
    push_cast
    ring
  have hresolved (a : J) : twistFactor M t a =
      ∑ j, c ((resolve a).eigenvalue j) • M.map ((resolve a).frame.p j) := by
    unfold twistFactor cfc
    rw [hmap, hmap, Finset.smul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [hc, add_smul, smul_smul]
  -- Compare the chosen resolution with F. Products of projections belonging to
  -- different eigenvalues vanish, so the two sums use the same coefficients on overlaps.
  have hframe (w : Fin m → ℝ) :
      twistFactor M t (∑ i, w i • F.p i) = ∑ i, c (w i) • M.map (F.p i) := by
    let a : J := ∑ i, w i • F.p i
    change twistFactor M t a = _
    rw [hresolved]
    let R := resolve a
    let P (i : Fin m) := M.map (F.p i)
    let Q (j : Fin R.n) := M.map (R.frame.p j)
    change (∑ j, c (R.eigenvalue j) • Q j) = ∑ i, c (w i) • P i
    have haF : M.map a = ∑ i, (w i : ℂ) • P i := hmap F w
    have haR : M.map a = ∑ j, (R.eigenvalue j : ℂ) • Q j :=
      (congrArg (fun x => M.map x) R.equation).trans (hmap R.frame R.eigenvalue)
    have hl (i : Fin m) : P i * M.map a = (w i : ℂ) • P i := by
      rw [haF]
      exact hleft F (fun j => (w j : ℂ)) i
    have hr (j : Fin R.n) : M.map a * Q j = (R.eigenvalue j : ℂ) • Q j := by
      rw [haR]
      exact hright R.frame (fun k => (R.eigenvalue k : ℂ)) j
    have hmix (i : Fin m) (j : Fin R.n) :
        c (R.eigenvalue j) • (P i * Q j) = c (w i) • (P i * Q j) := by
      by_cases hij : R.eigenvalue j = w i
      · rw [hij]
      have he : ((R.eigenvalue j : ℂ) - (w i : ℂ)) • (P i * Q j) = 0 := by
        rw [sub_smul, sub_eq_zero]
        calc
          _ = P i * (M.map a * Q j) := by rw [hr, Matrix.mul_smul]
          _ = (P i * M.map a) * Q j := (mul_assoc _ _ _).symm
          _ = _ := by rw [hl, Matrix.smul_mul]
      have hzero : P i * Q j = 0 :=
        (smul_eq_zero_iff_right (sub_ne_zero.mpr (Complex.ofReal_injective.ne hij))).mp he
      simp only [hzero, smul_zero]
    calc
      _ = (∑ i, P i) * (∑ j, c (R.eigenvalue j) • Q j) := by
        rw [show (∑ i, P i) = 1 from hcomp F, one_mul]
      _ = (∑ i, c (w i) • P i) * (∑ j, Q j) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, Matrix.mul_smul, Matrix.smul_mul]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hmix i j
      _ = _ := by rw [show (∑ j, Q j) = 1 from hcomp R.frame, mul_one]
  have hc_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : c (x * y) = c x * c y := by
    obtain rfl | hx := eq_or_lt_of_le hx
    · simp [c]
    obtain rfl | hy := eq_or_lt_of_le hy
    · simp [c]
    have hlog : ((t * Real.log (x * y) : ℝ) : ℂ) * Complex.I =
        ((t * Real.log x : ℝ) : ℂ) * Complex.I + ((t * Real.log y : ℝ) : ℂ) * Complex.I := by
      rw [Real.log_mul hx.ne' hy.ne', mul_add, Complex.ofReal_add, add_mul]
    dsimp only [c]
    rw [Real.sqrt_mul hx.le, hlog, Complex.exp_add, Complex.ofReal_mul]
    ring
  rw [hdiag, hframe (fun i => u i * v i), hframe u, hframe v, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.smul_mul, hleft F (fun j => c (v j)), smul_smul, hc_mul (hu i) (hv i)]

end SequentialRules.Split.Helpers.Core
