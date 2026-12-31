module

public import SequentialRules.Lib.Established
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.Matrix.Spectrum
public import EuclideanJordan.TraceForm


@[expose] public section

noncomputable section
open scoped BigOperators ComplexOrder
open EuclideanJordan

namespace SequentialRules.ProofSupply.principal_skew_log_helpers

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

abbrev End (d : ℕ) := Vec d →L[ℝ] Vec d

def skew {d : ℕ} (A : End d) : Prop :=
  ∀ x y, inner ℝ x (A y) = -inner ℝ (A x) y

def complexMatrix {d : ℕ} (A : End d) : Matrix (Fin d) (Fin d) ℂ :=
  (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis A.toLinearMap).map (algebraMap ℝ ℂ)

def phase (s : ℝ) : ℂ := Complex.exp (Complex.I * s)


/-- sec:spin-nec. Evaluate the real skew identity on pairs of
Euclidean basis vectors and conjugate the real entries after complexification. -/
theorem complexification_skew_adjoint {d : ℕ} (A : End d) (hA : skew A) :
    (complexMatrix A).conjTranspose = -complexMatrix A := by
  classical
  ext i j
  have h := hA (EuclideanSpace.basisFun (Fin d) ℝ j)
    (EuclideanSpace.basisFun (Fin d) ℝ i)
  have h' : (A (EuclideanSpace.basisFun (Fin d) ℝ i)) j =
      - (A (EuclideanSpace.basisFun (Fin d) ℝ j)) i := by
    simpa only [EuclideanSpace.basisFun_inner, EuclideanSpace.inner_basisFun_real] using h
  simpa [complexMatrix, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr] using
    congrArg (algebraMap ℝ ℂ) h'

/-- sec:spin-nec. Apply `Matrix.IsHermitian.spectral_theorem`
to `-I • M`, then multiply back by `I`. The eigenvector matrix is unitary. -/
theorem diagonalize_skew_adjoint {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ)
    (hM : M.conjTranspose = -M) :
    ∃ (U : Matrix (Fin d) (Fin d) ℂ) (θ : Fin d → ℝ),
      U.conjTranspose * U = 1 ∧ U * U.conjTranspose = 1 ∧
      M = U * Matrix.diagonal (fun i => Complex.I * θ i) * U.conjTranspose := by
  let H : Matrix (Fin d) (Fin d) ℂ := (-Complex.I) • M
  have hH : H.IsHermitian := by
    change H.conjTranspose = H
    simp [H, hM]
  let U := hH.eigenvectorUnitary
  have hspec : H = (U : Matrix (Fin d) (Fin d) ℂ) *
      Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
      (U : Matrix (Fin d) (Fin d) ℂ).conjTranspose := by
    simpa [U, Function.comp_def, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  have hback : M = Complex.I • H := by
    dsimp [H]
    rw [smul_smul]
    have hi : Complex.I * -Complex.I = 1 := by simp [Complex.I_mul_I]
    rw [hi, one_smul]
  refine ⟨U, hH.eigenvalues, ?_, ?_, ?_⟩
  · change (star (hH.eigenvectorUnitary) : Matrix (Fin d) (Fin d) ℂ) *
      (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) = 1
    exact Unitary.coe_star_mul_self (hH.eigenvectorUnitary)
  · change (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
      (star (hH.eigenvectorUnitary) : Matrix (Fin d) (Fin d) ℂ) = 1
    exact Unitary.coe_mul_star_self (hH.eigenvectorUnitary)
  · calc
      M = Complex.I • H := hback
      _ = (U : Matrix (Fin d) (Fin d) ℂ) *
            Matrix.diagonal (fun i => Complex.I * (hH.eigenvalues i : ℂ)) *
            (U : Matrix (Fin d) (Fin d) ℂ).conjTranspose := by
              have hs := congrArg (fun X : Matrix (Fin d) (Fin d) ℂ => Complex.I • X) hspec
              change Complex.I • H = _
              rw [hs]
              let D : Matrix (Fin d) (Fin d) ℂ :=
                Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))
              have hscalar : Complex.I • ((U : Matrix (Fin d) (Fin d) ℂ) * D *
                  (U : Matrix (Fin d) (Fin d) ℂ).conjTranspose) =
                  (U : Matrix (Fin d) (Fin d) ℂ) *
                    (Complex.I • (D * (U : Matrix (Fin d) (Fin d) ℂ).conjTranspose)) := by
                simpa only [mul_assoc] using
                  (Matrix.mul_smul (U : Matrix (Fin d) (Fin d) ℂ) Complex.I
                    (D * (U : Matrix (Fin d) (Fin d) ℂ).conjTranspose)).symm
              have hdist : (U : Matrix (Fin d) (Fin d) ℂ) *
                    (Complex.I • (D * (U : Matrix (Fin d) (Fin d) ℂ).conjTranspose)) =
                  (U : Matrix (Fin d) (Fin d) ℂ) *
                    ((Complex.I • D) * (U : Matrix (Fin d) (Fin d) ℂ).conjTranspose) := by
                exact congrArg (fun X : Matrix (Fin d) (Fin d) ℂ =>
                  (U : Matrix (Fin d) (Fin d) ℂ) * X)
                    (Matrix.smul_mul Complex.I D (U : Matrix (Fin d) (Fin d) ℂ).conjTranspose).symm
              have hdiag : Complex.I • D =
                  Matrix.diagonal (fun i => Complex.I * (hH.eigenvalues i : ℂ)) := by
                dsimp [D]
                ext i j
                by_cases hij : i = j <;> simp [hij]
              calc
                Complex.I • ((U : Matrix (Fin d) (Fin d) ℂ) * D *
                    (U : Matrix (Fin d) (Fin d) ℂ).conjTranspose) =
                    (U : Matrix (Fin d) (Fin d) ℂ) *
                      (Complex.I • (D * (U : Matrix (Fin d) (Fin d) ℂ).conjTranspose)) := hscalar
                _ = (U : Matrix (Fin d) (Fin d) ℂ) *
                      ((Complex.I • D) * (U : Matrix (Fin d) (Fin d) ℂ).conjTranspose) := hdist
                _ = (U : Matrix (Fin d) (Fin d) ℂ) *
                      Matrix.diagonal (fun i => Complex.I * (hH.eigenvalues i : ℂ)) *
                      (U : Matrix (Fin d) (Fin d) ℂ).conjTranspose := by
                        rw [hdiag, ← mul_assoc]

/-- sec:spin-nec. Take real and imaginary parts of the eigenvector
identity in the real Euclidean basis. The two real vectors cannot both vanish. -/
theorem skew_eigenvector_real_parts {d : ℕ} (A : End d) (θ : ℝ)
    (z : Fin d → ℂ) (hz : z ≠ 0)
    (heig : (complexMatrix A).mulVec z = (Complex.I * θ) • z) :
    ∃ x y : Vec d, (x ≠ 0 ∨ y ≠ 0) ∧ A x = -θ • y ∧ A y = θ • x := by
  classical
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let x : Vec d := WithLp.toLp 2 (fun i => (z i).re)
  let y : Vec d := WithLp.toLp 2 (fun i => (z i).im)
  have hxb (i : Fin d) : b.repr x i = (z i).re := by
    simp [b, x, EuclideanSpace.basisFun_repr]
  have hyb (i : Fin d) : b.repr y i = (z i).im := by
    simp [b, y, EuclideanSpace.basisFun_repr]
  have hmat := LinearMap.toMatrix_mulVec_repr b b A.toLinearMap x
  have hmaty := LinearMap.toMatrix_mulVec_repr b b A.toLinearMap y
  have hreal (i : Fin d) :
      (∑ j, (LinearMap.toMatrix b b A.toLinearMap) i j * (z j).re) =
        -θ * (z i).im := by
    have h := congrArg Complex.re (congrFun heig i)
    simpa [complexMatrix, Matrix.mulVec, dotProduct, b, Complex.re_sum,
      Complex.mul_re] using h
  have himag (i : Fin d) :
      (∑ j, (LinearMap.toMatrix b b A.toLinearMap) i j * (z j).im) =
        θ * (z i).re := by
    have h := congrArg Complex.im (congrFun heig i)
    simpa [complexMatrix, Matrix.mulVec, dotProduct, b, Complex.im_sum,
      Complex.mul_im] using h
  have hAx (i : Fin d) : b.repr (A x) i = -θ * (z i).im := by
    calc
      b.repr (A x) i = (LinearMap.toMatrix b b A.toLinearMap).mulVec (b.repr x) i :=
        (congrFun hmat i).symm
      _ = ∑ j, (LinearMap.toMatrix b b A.toLinearMap) i j * (z j).re := by
        simp [Matrix.mulVec, dotProduct, hxb]
      _ = -θ * (z i).im := hreal i
  have hAy (i : Fin d) : b.repr (A y) i = θ * (z i).re := by
    calc
      b.repr (A y) i = (LinearMap.toMatrix b b A.toLinearMap).mulVec (b.repr y) i :=
        (congrFun hmaty i).symm
      _ = ∑ j, (LinearMap.toMatrix b b A.toLinearMap) i j * (z j).im := by
        simp [Matrix.mulVec, dotProduct, hyb]
      _ = θ * (z i).re := himag i
  have hnonzero : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h
    push Not at h
    apply hz
    funext i
    apply Complex.ext
    · have hi := congrArg (fun v : Vec d => v i) h.1
      simpa [x] using hi
    · have hi := congrArg (fun v : Vec d => v i) h.2
      simpa [y] using hi
  refine ⟨x, y, hnonzero, ?_, ?_⟩
  · apply b.repr.injective
    ext i
    simpa [b, y, EuclideanSpace.basisFun_repr] using hAx i
  · apply b.repr.injective
    ext i
    simpa [b, x, EuclideanSpace.basisFun_repr] using hAy i

/-- sec:spin-nec. Square the two operator-norm inequalities,
add them, and cancel the positive squared norm of the pair. -/
theorem skew_eigenvalue_bound {d : ℕ} (A : End d) (θ : ℝ) (x y : Vec d)
    (hne : x ≠ 0 ∨ y ≠ 0) (hx : A x = -θ • y) (hy : A y = θ • x) :
    |θ| ≤ ‖A‖ := by
  have hnorm : 0 < ‖x‖ ∨ 0 < ‖y‖ := by
    rcases hne with hxne | hyne
    · exact Or.inl (norm_pos_iff.mpr hxne)
    · exact Or.inr (norm_pos_iff.mpr hyne)
  have hn₁ : ‖A x‖ = |θ| * ‖y‖ := by
    rw [hx, norm_smul, Real.norm_eq_abs, abs_neg]
  have hn₂ : ‖A y‖ = |θ| * ‖x‖ := by
    rw [hy, norm_smul, Real.norm_eq_abs]
  have h₁ : |θ| * ‖y‖ ≤ ‖A‖ * ‖x‖ := by
    calc
      |θ| * ‖y‖ = ‖A x‖ := hn₁.symm
      _ ≤ ‖A‖ * ‖x‖ := A.le_opNorm x
  have h₂ : |θ| * ‖x‖ ≤ ‖A‖ * ‖y‖ := by
    calc
      |θ| * ‖x‖ = ‖A y‖ := hn₂.symm
      _ ≤ ‖A‖ * ‖y‖ := A.le_opNorm y
  have h₁sq : (|θ| * ‖y‖) ^ 2 ≤ (‖A‖ * ‖x‖) ^ 2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).2 h₁
  have h₂sq : (|θ| * ‖x‖) ^ 2 ≤ (‖A‖ * ‖y‖) ^ 2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).2 h₂
  have hsum : |θ| ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) ≤
      ‖A‖ ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    nlinarith [h₁sq, h₂sq]
  have hnormsq : 0 < ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    rcases hnorm with hxpos | hypos <;> nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]
  have hsq : |θ| ^ 2 ≤ ‖A‖ ^ 2 :=
    le_of_mul_le_mul_right hsum hnormsq
  exact (sq_le_sq₀ (abs_nonneg θ) (norm_nonneg A)).mp hsq

/-- sec:spin-nec. A column of a unitary is nonzero and is an
eigenvector of its conjugated diagonal matrix. Read the diagonal of UᴴU. -/
theorem unitary_column_eigenvector {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : U.conjTranspose * U = 1) (eigenvalues : Fin d → ℂ) (i : Fin d) :
    Matrix.col U i ≠ 0 ∧
      (U * Matrix.diagonal eigenvalues * U.conjTranspose).mulVec (Matrix.col U i) =
        eigenvalues i • Matrix.col U i := by
  have hstar : U.conjTranspose.mulVec (Matrix.col U i) = Pi.single i (1 : ℂ) := by
    rw [← Matrix.mulVec_single_one, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  constructor
  · intro hcol
    have h := congrArg (fun v => U.conjTranspose.mulVec v) hcol
    rw [Matrix.mulVec_zero, hstar] at h
    have hi := congrFun h i
    simp at hi
  · calc
      (U * Matrix.diagonal eigenvalues * U.conjTranspose).mulVec (Matrix.col U i) =
          U.mulVec ((Matrix.diagonal eigenvalues).mulVec (Pi.single i (1 : ℂ))) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hstar]
      _ = U.mulVec (eigenvalues i • Pi.single i (1 : ℂ)) := by
        rw [Matrix.diagonal_mulVec_single, ← smul_eq_mul, Pi.single_smul']
      _ = eigenvalues i • Matrix.col U i := by
        rw [Matrix.mulVec_smul, Matrix.mulVec_single_one]

/-- sec:spin-nec. Complexify in the Euclidean basis.
The resulting matrix is skew-Hermitian and normal. Its eigenvalues
are imaginary and the operator norm bounds their absolute values. -/
theorem skew_diagonalization {d : ℕ} (A : End d) (hA : skew A) :
    ∃ (U : Matrix (Fin d) (Fin d) ℂ) (θ : Fin d → ℝ),
      U.conjTranspose * U = 1 ∧ U * U.conjTranspose = 1 ∧
      (∀ i, |θ i| ≤ ‖A‖) ∧
      complexMatrix A = U * Matrix.diagonal (fun i => Complex.I * θ i) * U.conjTranspose := by
  obtain ⟨U, θ, hU, hU', hmat⟩ := diagonalize_skew_adjoint _ (complexification_skew_adjoint A hA)
  refine ⟨U, θ, hU, hU', fun i => ?_, hmat⟩
  obtain ⟨hz, heig⟩ := unitary_column_eigenvector U hU (fun j => Complex.I * θ j) i
  obtain ⟨x, y, hne, hx, hy⟩ := skew_eigenvector_real_parts A (θ i) _ hz (hmat.symm ▸ heig)
  exact skew_eigenvalue_bound A (θ i) x y hne hx hy


/-- sec:spin-nec. The exponential series transports in a fixed
basis and exponentiates the diagonal coefficients. -/
theorem diagonalization_exp {d : ℕ} (A : End d) (U : Matrix (Fin d) (Fin d) ℂ)
    (θ : Fin d → ℝ) (hU : U.conjTranspose * U = 1)
    (hA : complexMatrix A = U * Matrix.diagonal (fun i => Complex.I * θ i) * U.conjTranspose) :
    complexMatrix (NormedSpace.exp A) =
      U * Matrix.diagonal (fun i => phase (θ i)) * U.conjTranspose := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let F : End d →ₐ[ℝ] Matrix (Fin d) (Fin d) ℂ :=
    (Algebra.ofId ℝ ℂ).mapMatrix.comp ((LinearMap.toMatrixAlgEquiv b).toAlgHom.comp
      (Module.End.toContinuousLinearMap (𝕜 := ℝ) (Vec d)).symm.toAlgHom)
  have hF : Continuous F := F.toLinearMap.continuous_of_finiteDimensional
  let u : unitary (Matrix (Fin d) (Fin d) ℂ) := ⟨U, hU, mul_eq_one_comm.mp hU⟩
  let G : (Fin d → ℂ) →ₐ[ℝ] Matrix (Fin d) (Fin d) ℂ :=
    (Unitary.conjStarAlgAut ℝ _ u).toAlgEquiv.toAlgHom.comp (Matrix.diagonalAlgHom ℝ)
  have hG : Continuous G := (continuous_const.mul continuous_id.matrix_diagonal).mul continuous_const
  let v : Fin d → ℂ := fun i => Complex.I * θ i
  have hFG : F A = G v := hA
  -- Both exponential series have the same image term by term.
  have hLeft := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).map F hF
  have hRight := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) v).map G hG
  simp only [Function.comp_def, map_smul, map_pow, hFG] at hLeft hRight
  simpa only [Pi.exp_def, ← Complex.exp_eq_exp_ℂ] using! hLeft.unique hRight

/-- sec:spin-nec. In the mixed basis UᴴV, equality of the
exponentials makes every entry between distinct phase eigenspaces zero.
The strict bound on one spectrum rules out the ±π ambiguity even if the
other is in the closed interval. Use the same entries for the generators. -/
theorem recover_generator {d : ℕ}
    (U V : Matrix (Fin d) (Fin d) ℂ) (θ η : Fin d → ℝ)
    (hU : U.conjTranspose * U = 1) (hU' : U * U.conjTranspose = 1)
    (hV : V.conjTranspose * V = 1) (hV' : V * V.conjTranspose = 1)
    (hθ : ∀ i, |θ i| < Real.pi) (hη : ∀ i, |η i| ≤ Real.pi)
    (h : U * Matrix.diagonal (fun i => phase (θ i)) * U.conjTranspose =
      V * Matrix.diagonal (fun i => phase (η i)) * V.conjTranspose) :
    U * Matrix.diagonal (fun i => Complex.I * θ i) * U.conjTranspose =
      V * Matrix.diagonal (fun i => Complex.I * η i) * V.conjTranspose := by
  let W : Matrix (Fin d) (Fin d) ℂ := U.conjTranspose * V
  let Dθ : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun i => phase (θ i))
  let Dη : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun i => phase (η i))
  have hW₁ : W.conjTranspose * W = 1 := by
    dsimp [W]
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.conjTranspose_conjTranspose]
    calc
      (V.conjTranspose * U) * (U.conjTranspose * V) =
          V.conjTranspose * (U * U.conjTranspose) * V := by simp [Matrix.mul_assoc]
      _ = V.conjTranspose * V := by rw [hU']; simp
      _ = 1 := hV
  have hW₂ : W * W.conjTranspose = 1 := by
    dsimp [W]
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.conjTranspose_conjTranspose]
    calc
      (U.conjTranspose * V) * (V.conjTranspose * U) =
          U.conjTranspose * (V * V.conjTranspose) * U := by simp [Matrix.mul_assoc]
      _ = U.conjTranspose * U := by rw [hV']; simp
      _ = 1 := hU
  have hdiag : Dθ = W * Dη * W.conjTranspose := by
    calc
      Dθ = (U.conjTranspose * U) * Dθ * (U.conjTranspose * U) := by
        rw [hU]
        simp
      _ = U.conjTranspose * (U * Dθ * U.conjTranspose) * U := by
        simp [Matrix.mul_assoc]
      _ = U.conjTranspose * (V * Dη * V.conjTranspose) * U := by
        rw [h]
      _ = W * Dη * W.conjTranspose := by
        dsimp [W, Dθ, Dη]
        simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hmix : Dθ * W = W * Dη := by
    calc
      Dθ * W = (W * Dη * W.conjTranspose) * W := by rw [hdiag]
      _ = W * Dη := by simp [Matrix.mul_assoc, hW₁]
  have hphaseEntry (i j : Fin d) : phase (θ i) * W i j = W i j * phase (η j) := by
    have hij := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M i j) hmix
    simpa [Dθ, Dη, Matrix.mul_apply, Matrix.diagonal_apply] using hij
  have angle_eq {a b : ℝ} (ha : |a| < Real.pi) (hb : |b| ≤ Real.pi)
      (hp : phase a = phase b) : a = b := by
    have heq : Complex.exp (Complex.I * a) = Complex.exp (Complex.I * b) := by
      simpa [phase] using hp
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
    have hnR : a = b + (n : ℝ) * (2 * Real.pi) := by
      have him := congrArg Complex.im hn
      simpa [mul_assoc] using him
    have hlo : -2 * Real.pi < a - b := by
      have ha' := (abs_lt.mp ha).1
      have hb' := (abs_le.mp hb).2
      linarith
    have hhi : a - b < 2 * Real.pi := by
      have ha' := (abs_lt.mp ha).2
      have hb' := (abs_le.mp hb).1
      linarith
    have hc : 0 < 2 * Real.pi := by positivity
    have hnloR : -1 < (n : ℝ) := by
      by_contra hnlo
      have hnlo : (n : ℝ) ≤ -1 := le_of_not_gt hnlo
      have hm := mul_le_mul_of_nonneg_right hnlo hc.le
      linarith [hnR]
    have hnhiR : (n : ℝ) < 1 := by
      by_contra hnhi
      have hnhi : (1 : ℝ) ≤ (n : ℝ) := le_of_not_gt hnhi
      have hm := mul_le_mul_of_nonneg_right hnhi hc.le
      linarith [hnR]
    have hnlo : (-1 : ℤ) < n := by exact_mod_cast hnloR
    have hnhi : n < (1 : ℤ) := by exact_mod_cast hnhiR
    have hnzero : n = 0 := by omega
    simpa [hnzero] using hnR
  have hgenEntry (i j : Fin d) :
      (Complex.I * θ i) * W i j = W i j * (Complex.I * η j) := by
    by_cases hw : W i j = 0
    · simp [hw]
    · have hcancel : phase (θ i) * W i j = phase (η j) * W i j := by
        calc
          phase (θ i) * W i j = W i j * phase (η j) := hphaseEntry i j
          _ = phase (η j) * W i j := mul_comm _ _
      have hp : phase (θ i) = phase (η j) :=
        (mul_eq_mul_right_iff.mp hcancel).resolve_right hw
      rw [angle_eq (hθ i) (hη j) hp]
      ring
  have hgenmix :
      Matrix.diagonal (fun i => Complex.I * θ i) * W =
        W * Matrix.diagonal (fun i => Complex.I * η i) := by
    ext i j
    simpa [Matrix.mul_apply, Matrix.diagonal_apply] using hgenEntry i j
  have hgend : Matrix.diagonal (fun i => Complex.I * θ i) =
      W * Matrix.diagonal (fun i => Complex.I * η i) * W.conjTranspose := by
    calc
      Matrix.diagonal (fun i => Complex.I * θ i) =
          Matrix.diagonal (fun i => Complex.I * θ i) * (W * W.conjTranspose) := by
        rw [hW₂]
        simp
      _ = (Matrix.diagonal (fun i => Complex.I * θ i) * W) * W.conjTranspose := by
        simp [Matrix.mul_assoc]
      _ = (W * Matrix.diagonal (fun i => Complex.I * η i)) * W.conjTranspose := by
        rw [hgenmix]
      _ = W * Matrix.diagonal (fun i => Complex.I * η i) * W.conjTranspose := by
        simp [Matrix.mul_assoc]
  calc
    U * Matrix.diagonal (fun i => Complex.I * θ i) * U.conjTranspose =
        U * (W * Matrix.diagonal (fun i => Complex.I * η i) * W.conjTranspose) * U.conjTranspose := by
      rw [hgend]
    _ = V * Matrix.diagonal (fun i => Complex.I * η i) * V.conjTranspose := by
      dsimp [W]
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U U.conjTranspose]
      rw [hU']
      simp

/-- sec:spin-nec. The skew constraint is an intersection of
closed scalar equations in the finite-dimensional closed norm ball. -/
theorem compact_closed_skew_ball (d : ℕ) :
    IsCompact {A : End d | skew A ∧ ‖A‖ ≤ Real.pi} := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let f : End d →ₗ[ℝ] (Fin d → Vec d) :=
    { toFun := fun A i => A (b i)
      map_add' := by intro A B; funext i; simp
      map_smul' := by intro r A; funext i; simp }
  have hf : Function.Injective f := by
    intro A B h
    have hlin : A.toLinearMap = B.toLinearMap :=
      b.ext (fun i => congrFun h i)
    apply ContinuousLinearMap.ext
    intro x
    exact congrArg (fun g : Vec d →ₗ[ℝ] Vec d => g x) hlin
  have hproper : ProperSpace (End d) :=
    @FiniteDimensional.proper_real (End d) _ _ (FiniteDimensional.of_injective f hf)
  have hskew : IsClosed {A : End d | skew A} := by
    have heq : {A : End d | skew A} =
        ⋂ x : Vec d, ⋂ y : Vec d,
          {A : End d | inner ℝ x (A y) = -inner ℝ (A x) y} := by
      ext A
      simp [skew]
    rw [heq]
    apply isClosed_iInter
    intro x
    apply isClosed_iInter
    intro y
    apply isClosed_eq
    · exact continuous_const.inner
        (ContinuousLinearMap.apply ℝ (Vec d) y).continuous
    · exact ((ContinuousLinearMap.apply ℝ (Vec d) x).continuous.inner
        continuous_const).neg
  have hnorm : IsClosed {A : End d | ‖A‖ ≤ Real.pi} := by
    simpa [Metric.closedBall, dist_zero_right] using
      (Metric.isClosed_closedBall (x := (0 : End d)) (ε := Real.pi))
  have hclosed : IsClosed {A : End d | skew A ∧ ‖A‖ ≤ Real.pi} := by
    have heq : {A : End d | skew A ∧ ‖A‖ ≤ Real.pi} =
        {A : End d | skew A} ∩ {A : End d | ‖A‖ ≤ Real.pi} := by
      ext A
      simp
    rw [heq]
    exact hskew.inter hnorm
  have hbounded : Bornology.IsBounded {A : End d | skew A ∧ ‖A‖ ≤ Real.pi} := by
    exact (Metric.isBounded_closedBall (x := (0 : End d)) (r := Real.pi)).subset
      (fun A hA => by simpa [Metric.closedBall, dist_zero_right] using hA.2)
  exact (@Metric.isCompact_iff_isClosed_bounded (End d)
    {A : End d | skew A ∧ ‖A‖ ≤ Real.pi} inferInstance hproper).2 ⟨hclosed, hbounded⟩

/-- sec:spin-nec. Apply the compact-to-Hausdorff argument to
the inverse on the open image. For a closed set C in the source, the
preimage relative to that image is the intersection with exp(K ∩ C),
where K is the compact closed ball and the open-image fibers in K are singletons. -/
theorem continuous_inverse_from_compact_fibers
    {X Y : Type} [TopologicalSpace X] [Nonempty X] [TopologicalSpace Y] [T2Space Y]
    {S K : Set X} (hSK : S ⊆ K) (hK : IsCompact K) {f : X → Y} (hf : Continuous f)
    (h : ∀ x ∈ S, ∀ y ∈ K, f x = f y → x = y) :
    ∃ L : Y → X, ContinuousOn L (f '' S) ∧ ∀ x ∈ S, L (f x) = x := by
  classical
  let L : Y → X := fun y => if hy : y ∈ f '' S then Classical.choose hy else Classical.choice ‹Nonempty X›
  have hL (y : Y) (hy : y ∈ f '' S) : L y ∈ S ∧ f (L y) = y := by
    dsimp [L]
    rw [dif_pos hy]
    exact Classical.choose_spec hy
  have hcont : ContinuousOn L (f '' S) := by
    rw [continuousOn_iff_isClosed]
    intro t ht
    let u : Set Y := f '' (K ∩ t)
    have hu : IsCompact u := (hK.inter_right ht).image hf
    refine ⟨u, hu.isClosed, ?_⟩
    ext y
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨hyt, hyS⟩
      have hLy := hL y hyS
      refine ⟨?_, hyS⟩
      exact ⟨L y, ⟨hSK hLy.1, hyt⟩, hLy.2⟩
    · rintro ⟨hyu, hyS⟩
      rcases (Set.mem_image f (K ∩ t) y).mp hyu with ⟨z, ⟨hzK, hzt⟩, hzy⟩
      rcases (Set.mem_image f S y).mp hyS with ⟨x, hx, hxy⟩
      have hxz : x = z := h x hx z hzK (hxy.trans hzy.symm)
      have hLx : x = L y := h x hx (L y) (hSK (hL y hyS).1)
        (hxy.trans (hL y hyS).2.symm)
      have hLyzt : L y ∈ t := by rw [hLx.symm, hxz]; exact hzt
      exact ⟨hLyzt, hyS⟩
  refine ⟨L, hcont, ?_⟩
  intro x hx
  have hLf := hL (f x) ⟨x, hx, rfl⟩
  have heq : x = L (f x) := h x hx (L (f x)) (hSK hLf.1) hLf.2.symm
  exact heq.symm

/-- sec:spin-nec. Recover the unique generator and apply the
compact inverse argument in the fixed ambient operator space. -/
theorem principal_skew_log (d : ℕ) : ∃ L : (Vec d →L[ℝ] Vec d) → (Vec d →L[ℝ] Vec d), ContinuousOn L {R | ∃ A : Vec d →L[ℝ] Vec d, (∀ x y, inner ℝ x (A y) = -inner ℝ (A x) y) ∧ ‖A‖ < Real.pi ∧ NormedSpace.exp A = R} ∧ ∀ A : Vec d →L[ℝ] Vec d, (∀ x y, inner ℝ x (A y) = -inner ℝ (A x) y) → ‖A‖ < Real.pi → L (NormedSpace.exp A) = A := by
  let S : Set (End d) := {A | skew A ∧ ‖A‖ < Real.pi}
  let K : Set (End d) := {A | skew A ∧ ‖A‖ ≤ Real.pi}
  have hinj : ∀ x ∈ S, ∀ y ∈ K, NormedSpace.exp x = NormedSpace.exp y → x = y := by
    intro x hx y hy h
    obtain ⟨U, θ, hU, hU', hθ, hxmat⟩ := skew_diagonalization x hx.1
    obtain ⟨V, η, hV, hV', hη, hymat⟩ := skew_diagonalization y hy.1
    have he := congrArg complexMatrix h
    rw [diagonalization_exp x U θ hU hxmat, diagonalization_exp y V η hV hymat] at he
    have hm : complexMatrix x = complexMatrix y := hxmat.trans
      ((recover_generator U V θ η hU hU' hV hV'
        (fun i => (hθ i).trans_lt hx.2) (fun i => (hη i).trans hy.2) he).trans hymat.symm)
    apply ContinuousLinearMap.coe_injective
    apply (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis).injective
    ext i j
    exact Complex.ofReal_injective (congrArg (fun M => M i j) hm)
  have hSK : S ⊆ K := fun _ h => ⟨h.1, h.2.le⟩
  let : NormedAlgebra ℚ (End d) := NormedAlgebra.restrictScalars ℚ ℝ (End d)
  obtain ⟨L, hL, hleft⟩ := continuous_inverse_from_compact_fibers hSK
    (compact_closed_skew_ball d) NormedSpace.exp_continuous hinj
  refine ⟨L, hL.mono ?_, fun A hs hn => hleft A ⟨hs, hn⟩⟩
  rintro R ⟨A, hs, hn, rfl⟩
  exact ⟨A, ⟨hs, hn⟩, rfl⟩


end SequentialRules.ProofSupply.principal_skew_log_helpers
