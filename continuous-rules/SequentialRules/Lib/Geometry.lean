module

public import SequentialRules.PhysicsDefinitions
public import EuclideanJordan.FramePeirce


@[expose] public section

/-!
Spectral evaluation and Peirce directness for finite-dimensional Euclidean
Jordan algebras, and the ordered axes and rank-two models of spin factors.
-/
noncomputable section
open scoped BigOperators
open EuclideanJordan
namespace SequentialRules

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

/-- A zero sum of components in the three distinct Peirce eigenspaces is termwise zero. -/
theorem peirce_sum_unique (p x₁ xh x₀ : J)
    (h₁ : x₁ ∈ Peirce p 1) (hh : xh ∈ Peirce p (1/2))
    (h₀ : x₀ ∈ Peirce p 0) (hs : x₁+xh+x₀ = 0) :
    x₁ = 0 ∧ xh = 0 ∧ x₀ = 0 := by
  apply EuclideanJordan.peirce_eq_zero_of_add_eq_zero
    (c := p) (y₁ := x₁) (yₕ := xh) (y₀ := x₀)
  · simpa [Peirce] using h₁
  · simpa [Peirce, one_div] using hh
  · simpa [Peirce] using h₀
  · exact hs

/-- The frame blocks form an internal direct sum. -/
theorem frame_blocks_internal {n : ℕ} (F : JordanFrame J n) :
    DirectSum.IsInternal (EuclideanJordan.frameBlock F) := by
  exact EuclideanJordan.frameBlock_isInternal F

/-- Evaluate any function on a supplied resolution; no regularity is needed in finite spectrum. -/
def resolutionValue {a : J} (R : Resolution a) (f : ℝ → ℝ) : J :=
  ∑ i, f (R.eigenvalue i) • R.frame.p i

private lemma resolution_atom_mul {a : J} (R : Resolution a) (i : Fin R.n) :
    a * R.frame.p i = R.eigenvalue i • R.frame.p i := by
  calc
    _ = (∑ k, R.eigenvalue k • R.frame.p k) * R.frame.p i :=
      congrArg (fun x : J => x * R.frame.p i) R.equation
    _ = _ := by
      rw [Finset.sum_mul]
      simp_rw [smul_mul_assoc]
      rw [Finset.sum_eq_single i]
      · rw [R.frame.orthIdem.idem]
      · intro j _ hji
        rw [R.frame.orthIdem.orth j i hji, smul_zero]
      · simp

private lemma resolution_inner_transfer {a : J} (R S : Resolution a) (f : ℝ → ℝ)
    (i : Fin R.n) (j : Fin S.n) :
    f (R.eigenvalue i) * inner ℝ (R.frame.p i) (S.frame.p j) =
      f (S.eigenvalue j) * inner ℝ (R.frame.p i) (S.frame.p j) := by
  have h := EuclideanJordanAlgebra.inner_assoc a (R.frame.p i) (S.frame.p j)
  rw [resolution_atom_mul R i, resolution_atom_mul S j,
    real_inner_smul_left, real_inner_smul_right] at h
  by_cases he : R.eigenvalue i = S.eigenvalue j
  · rw [he]
  · have hz : inner ℝ (R.frame.p i) (S.frame.p j) = 0 := by
      apply (mul_eq_zero.mp (show (R.eigenvalue i - S.eigenvalue j) *
        inner ℝ (R.frame.p i) (S.frame.p j) = 0 by nlinarith)).resolve_left
      exact sub_ne_zero.mpr he
    simp [hz]

private lemma resolution_value_inner_atom {a : J} (R S : Resolution a) (f : ℝ → ℝ)
    (j : Fin S.n) :
    inner ℝ (resolutionValue R f) (S.frame.p j) =
      f (S.eigenvalue j) * inner ℝ (1 : J) (S.frame.p j) := by
  rw [resolutionValue, sum_inner]
  simp_rw [real_inner_smul_left]
  calc
    _ = ∑ i, f (S.eigenvalue j) * inner ℝ (R.frame.p i) (S.frame.p j) :=
      Finset.sum_congr rfl fun i _ => resolution_inner_transfer R S f i j
    _ = _ := by rw [← Finset.mul_sum, ← sum_inner, R.frame.complete]

/-- Arbitrary frames, permutations, degeneracies and repeated eigenvalues are allowed. -/
theorem spectral_choice_independent (a : J) (R S : Resolution a) (f : ℝ → ℝ) :
    resolutionValue R f = resolutionValue S f := by
  have h (R S : Resolution a) :
      inner ℝ (resolutionValue R f) (resolutionValue S f) =
        inner ℝ (resolutionValue S f) (resolutionValue S f) := by
    change inner ℝ (resolutionValue R f) (∑ j, f (S.eigenvalue j) • S.frame.p j) =
      inner ℝ (resolutionValue S f) (∑ j, f (S.eigenvalue j) • S.frame.p j)
    rw [inner_sum, inner_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [real_inner_smul_right, real_inner_smul_right,
      resolution_value_inner_atom R S f j, resolution_value_inner_atom S S f j]
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  linarith [h R S, h S R, real_inner_comm (resolutionValue R f) (resolutionValue S f)]

/-- Compatibility with the existing choice-based SequentialRules cfc. -/
theorem cfc_eq_resolution (a : J) (R : Resolution a) (f : ℝ → ℝ) :
    cfc f a = resolutionValue R f := by
  change resolutionValue (resolve a) f = resolutionValue R f
  exact spectral_choice_independent a (resolve a) R f

private lemma projection_eigen {n : ℕ} (A P : Matrix (Fin n) (Fin n) ℝ)
    (r : ℝ) (hp : P * P = P)
    (h : (1/2 : ℝ) • (A * P + P * A) = r • P) : A * P = r • P := by
  have hleft := congrArg (fun X => P * X) h
  have hright := congrArg (fun X => X * P) h
  simp only [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul,
    ← mul_assoc, hp] at hleft hright
  rw [mul_assoc A P P, hp] at hright
  have hc : A * P = P * A := by
    have he := congrArg (fun X => (2 : ℝ) • X) (hright.trans hleft.symm)
    norm_num [smul_smul] at he
    exact add_right_cancel (he.trans (add_comm _ _))
  rw [← hc] at h
  calc
    A * P = (1/2 : ℝ) • (A * P + A * P) := by module
    _ = r • P := h

private lemma diagonal_eigen_transfer {n : ℕ} (lam : Fin n → ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (r : ℝ)
    (h : Matrix.diagonal lam * B = r • B) (f : ℝ → ℝ) :
    Matrix.diagonal (fun i => f (lam i)) * B = f r • B := by
  ext i j
  have hij := congrFun (congrFun h i) j
  simp only [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul] at hij ⊢
  by_cases he : lam i = r
  · rw [he]
  · have hz : B i j = 0 := by
      apply (mul_eq_zero.mp (show (lam i - r) * B i j = 0 by nlinarith)).resolve_left
      exact sub_ne_zero.mpr he
    simp [hz]

/-- A real symmetric diagonalization computes the same functional calculus. -/
theorem cfc_real_model {n : ℕ} (M : RealModel J n) (a : J)
    (U : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (hl : U.transpose*U = 1) (hr : U*U.transpose = 1)
    (ha : M.map a = U * Matrix.diagonal lam * U.transpose) (f : ℝ → ℝ) :
    M.map (cfc f a) = U * Matrix.diagonal (fun i => f (lam i)) * U.transpose := by
  classical
  let R := resolve a
  have hunit : M.map (1 : J) = 1 := by
    ext i j
    exact M.unit i j
  have heigen (i : Fin R.n) :
      M.map a * M.map (R.frame.p i) = R.eigenvalue i • M.map (R.frame.p i) := by
    have hp : M.map (R.frame.p i) * M.map (R.frame.p i) = M.map (R.frame.p i) := by
      have hh := M.product (R.frame.p i) (R.frame.p i)
      rw [R.frame.orthIdem.idem] at hh
      change M.map (R.frame.p i) = (1/2 : ℝ) •
        (M.map (R.frame.p i) * M.map (R.frame.p i) +
          M.map (R.frame.p i) * M.map (R.frame.p i)) at hh
      calc
        _ = (1/2 : ℝ) • (M.map (R.frame.p i) * M.map (R.frame.p i) +
            M.map (R.frame.p i) * M.map (R.frame.p i)) := by module
        _ = _ := hh.symm
    apply projection_eigen _ _ _ hp
    have hh := congrArg M.map (resolution_atom_mul R i)
    rw [M.product, map_smul] at hh
    exact hh
  have hdiag (i : Fin R.n) :
      Matrix.diagonal lam * (U.transpose * M.map (R.frame.p i)) =
        R.eigenvalue i • (U.transpose * M.map (R.frame.p i)) := by
    have hh := congrArg (fun X => U.transpose * X) (heigen i)
    rw [ha] at hh
    simpa only [← mul_assoc, hl, one_mul, Matrix.mul_smul] using hh
  have hfun (i : Fin R.n) := diagonal_eigen_transfer lam
    (U.transpose * M.map (R.frame.p i)) (R.eigenvalue i) (hdiag i) f
  have hsum : ∑ i, M.map (R.frame.p i) = 1 := by
    rw [← map_sum, R.frame.complete, hunit]
  have hcalc : Matrix.diagonal (fun i => f (lam i)) * U.transpose =
      U.transpose * M.map (cfc f a) := by
    rw [cfc_eq_resolution a R f, resolutionValue, map_sum]
    simp only [map_smul]
    calc
      _ = Matrix.diagonal (fun i => f (lam i)) * (U.transpose *
          ∑ i, M.map (R.frame.p i)) := by rw [hsum, mul_one]
      _ = ∑ i, Matrix.diagonal (fun i => f (lam i)) *
          (U.transpose * M.map (R.frame.p i)) := by rw [Finset.mul_sum, Finset.mul_sum]
      _ = ∑ i, f (R.eigenvalue i) • (U.transpose * M.map (R.frame.p i)) :=
        Finset.sum_congr rfl fun i _ => hfun i
      _ = _ := by rw [Finset.mul_sum]; simp only [Matrix.mul_smul]
  calc
    _ = U * (U.transpose * M.map (cfc f a)) := by rw [← mul_assoc, hr, one_mul]
    _ = U * (Matrix.diagonal (fun i => f (lam i)) * U.transpose) := by rw [hcalc]
    _ = _ := (mul_assoc _ _ _).symm

private lemma complex_model_product {n : ℕ} (M : ComplexModel J n) (x y : J) :
    M.map (x*y) = (1/2 : ℝ) • (M.map x * M.map y + M.map y * M.map x) := by
  exact M.product x y

private lemma complex_conjugate_linear {n : ℕ} (M : ComplexModel J n)
    (U : Matrix (Fin n) (Fin n) ℂ) :
    ∃ B : J →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ,
      ∀ x, B x = U.conjTranspose * M.map x * U := by
  exact ⟨{
    toFun := fun x => U.conjTranspose * M.map x * U
    map_add' := fun x y => by simp [mul_add, add_mul]
    map_smul' := fun r x => by simp
  }, fun _ => rfl⟩

private lemma complex_conjugate_product {n : ℕ} (M : ComplexModel J n)
    (U : Matrix (Fin n) (Fin n) ℂ) (hr : U*U.conjTranspose = 1) (x y : J) :
    U.conjTranspose * M.map (x*y) * U = (1/2 : ℝ) •
      ((U.conjTranspose * M.map x * U) * (U.conjTranspose * M.map y * U) +
       (U.conjTranspose * M.map y * U) * (U.conjTranspose * M.map x * U)) := by
  simp only [complex_model_product, Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul]
  congr 1
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U, hr, one_mul]

private lemma resolution_square_atom {a : J} (R : Resolution a) (i : Fin R.n) :
    (a*a) * R.frame.p i = (R.eigenvalue i)^2 • R.frame.p i := by
  have hs : a*a = ∑ j, (R.eigenvalue j)^2 • R.frame.p j := by
    conv_lhs => rhs; rw [R.equation]
    rw [Finset.mul_sum]
    simp_rw [mul_smul_comm, resolution_atom_mul R, smul_smul, ← pow_two]
  rw [hs, Finset.sum_mul]
  simp_rw [smul_mul_assoc]
  rw [Finset.sum_eq_single i]
  · rw [R.frame.orthIdem.idem]
  · intro j _ hji
    rw [R.frame.orthIdem.orth j i hji, smul_zero]
  · simp

private lemma complex_spectral_entry (x y t : ℝ) (z : ℂ)
    (h₁ : (x : ℂ)*z + z*(y : ℂ) = 2*(t : ℂ)*z)
    (h₂ : (x : ℂ)^2*z + z*(y : ℂ)^2 = 2*(t : ℂ)^2*z)
    (f : ℝ → ℝ) : (f t : ℂ)*z = (f x : ℂ)*z := by
  by_cases hxt : x = t
  · rw [hxt]
  · have hn : (x-t)^2 + (y-t)^2 ≠ 0 := by
      intro h
      have hx : x-t = 0 := by nlinarith [sq_nonneg (x-t), sq_nonneg (y-t)]
      exact hxt (sub_eq_zero.mp hx)
    -- The two spectral equations give a sum of real squares times the entry.
    have hz : (((x-t)^2 + (y-t)^2 : ℝ) : ℂ)*z = 0 := by
      push_cast
      calc
        _ = ((x : ℂ)^2*z + z*(y : ℂ)^2 - 2*(t : ℂ)^2*z) -
            2*(t : ℂ)*((x : ℂ)*z + z*(y : ℂ) - 2*(t : ℂ)*z) := by ring
        _ = 0 := by rw [h₁, h₂]; ring
    have : z = 0 := (mul_eq_zero.mp hz).resolve_left (Complex.ofReal_ne_zero.mpr hn)
    simp [this]

/-- A complex Hermitian diagonalization computes the same functional calculus, including zero. -/
theorem cfc_complex_model {n : ℕ} (M : ComplexModel J n) (a : J)
    (U : Matrix (Fin n) (Fin n) ℂ) (lam : Fin n → ℝ)
    (hl : U.conjTranspose*U = 1) (hr : U*U.conjTranspose = 1)
    (ha : M.map a = U * Matrix.diagonal (fun i => (lam i : ℂ)) * U.conjTranspose)
    (f : ℝ → ℝ) :
    M.map (cfc f a) = U * Matrix.diagonal (fun i => (f (lam i) : ℂ)) * U.conjTranspose := by
  classical
  obtain ⟨B, hBdef⟩ := complex_conjugate_linear M U
  have hprod (x y : J) : B (x*y) = (1/2 : ℝ) • (B x * B y + B y * B x) := by
    simp only [hBdef]
    exact complex_conjugate_product M U hr x y
  have hB : B a = Matrix.diagonal (fun i => (lam i : ℂ)) := by
    rw [hBdef, ha]
    simp only [← Matrix.mul_assoc, hl, one_mul]
    simp only [Matrix.mul_assoc, hl, mul_one]
  have hB₂ : B (a*a) = Matrix.diagonal (fun i => (lam i : ℂ)^2) := by
    rw [show B (a*a) = _ from hprod a a, hB]
    ext i j
    simp only [Matrix.diagonal_mul_diagonal, Matrix.smul_apply, Matrix.add_apply,
      Matrix.diagonal_apply, Complex.real_smul]
    split_ifs <;> norm_num
    ring
  let R := resolve a
  -- Each conjugated atom is supported only on rows with its eigenvalue.
  have hentry (k : Fin R.n) (i j : Fin n) :
      (f (R.eigenvalue k) : ℂ) * B (R.frame.p k) i j =
        (f (lam i) : ℂ) * B (R.frame.p k) i j := by
    have h₁ := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A i j)
      (hprod a (R.frame.p k))
    have h₂ := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A i j)
      (hprod (a*a) (R.frame.p k))
    change B (a * R.frame.p k) i j = _ at h₁
    change B ((a*a) * R.frame.p k) i j = _ at h₂
    rw [resolution_atom_mul R, map_smul] at h₁
    rw [resolution_square_atom R, map_smul] at h₂
    change _ = ((1/2 : ℝ) • (B a * B (R.frame.p k) + B (R.frame.p k) * B a)) i j at h₁
    change _ = ((1/2 : ℝ) • (B (a*a) * B (R.frame.p k) +
      B (R.frame.p k) * B (a*a))) i j at h₂
    rw [hB] at h₁
    rw [hB₂] at h₂
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Complex.real_smul, Complex.ofReal_pow] at h₁ h₂
    apply complex_spectral_entry (lam i) (lam j) (R.eigenvalue k) (B (R.frame.p k) i j) _ _ f
    · have h := congrArg (fun z : ℂ => 2*z) h₁
      norm_num [← mul_assoc] at h
      exact h.symm
    · have h := congrArg (fun z : ℂ => 2*z) h₂
      norm_num [← mul_assoc] at h
      exact h.symm
  have hunit : B (1 : J) = 1 := by
    have hu : M.map (1 : J) = 1 := by ext i j; exact M.unit i j
    rw [hBdef, hu, mul_one, hl]
  have hcalc : B (cfc f a) = Matrix.diagonal (fun i => (f (lam i) : ℂ)) := by
    rw [cfc_eq_resolution a R f, resolutionValue, map_sum]
    simp_rw [map_smul]
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul]
    simp_rw [hentry]
    rw [← Finset.mul_sum]
    have hc := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A i j)
      (show (∑ k, B (R.frame.p k)) = 1 by rw [← map_sum, R.frame.complete, hunit])
    simp only [Matrix.sum_apply] at hc
    rw [hc]
    simp [Matrix.one_apply, Matrix.diagonal_apply]
  calc
    M.map (cfc f a) = U * B (cfc f a) * U.conjTranspose := by
      rw [hBdef]
      simp only [← Matrix.mul_assoc, hr, one_mul]
      simp only [Matrix.mul_assoc, hr, mul_one]
    _ = _ := by rw [hcalc]

/-- Any ordered presentation has exactly the canonical axis and eigenvalues. -/
theorem spin_ordered_axis_unique {d : ℕ} (hd : 2 ≤ d) (a : Spin d)
    (hn : a.2 ≠ 0) (v : sphere d) (lp lm : ℝ) (hlt : lm < lp)
    (ha : a = lp • spinAtom v.val + lm • spinAtom (-v.val)) :
    v.val = ‖a.2‖⁻¹ • a.2 ∧ lp = a.1+‖a.2‖ ∧ lm = a.1-‖a.2‖ := by
  have hs : a.1 = lp * (1 / 2) + lm * (1 / 2) := by
    simpa [spinAtom] using congrArg Prod.fst ha
  have hx : a.2 = ((lp - lm) / 2) • v.val := by
    calc
      a.2 = lp • ((1 / 2 : ℝ) • v.val) +
          lm • ((1 / 2 : ℝ) • (-v.val)) := by
        simpa [spinAtom] using congrArg Prod.snd ha
      _ = ((lp - lm) / 2) • v.val := by
        simp only [smul_smul, smul_neg]
        module
  have hp : 0 < (lp - lm) / 2 := by linarith
  have hr : ‖a.2‖ = (lp - lm) / 2 := by
    rw [hx, norm_smul, Real.norm_eq_abs, abs_of_pos hp, v.property, mul_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [hr, hx, smul_smul, inv_mul_cancel₀ (ne_of_gt hp), one_smul]
  · linarith
  · linarith

/-- The Pauli map is injective and its range is the full Hermitian carrier. -/
theorem pauli_bijection : Function.Injective pauli ∧
    ∀ A : Matrix (Fin 2) (Fin 2) ℂ, A.conjTranspose = A ↔ ∃ a : Spin 3, pauli a = A := by
  constructor
  · intro a b h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).re) h
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 1 1).re) h
    have h10r := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 1 0).re) h
    have h10i := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 1 0).im) h
    simp [pauli] at h00 h11 h10r h10i
    apply Prod.ext
    · linarith
    · ext i
      fin_cases i <;> simp_all <;> linarith
  · intro A
    constructor
    · intro h
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).im) h
      have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 1 1).im) h
      have h01r := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 1).re) h
      have h01i := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 1).im) h
      simp [Matrix.conjTranspose_apply] at h00 h11 h01r h01i
      refine ⟨(((A 0 0).re + (A 1 1).re) / 2,
        WithLp.toLp 2 ![(A 1 0).re, (A 1 0).im, ((A 0 0).re - (A 1 1).re) / 2]), ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [pauli] <;> linarith
    · rintro ⟨a, rfl⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.conjTranspose_apply, sub_eq_add_neg]

private lemma spin_real_coordinates :
    ∃ f : Spin 2 →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ,
    ∃ g : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Spin 2,
      (∀ a, g (f a) = a) ∧
      (∀ A, (∀ i j, A j i = A i j) → f (g A) = A) ∧
      (∀ a i j, f a j i = f a i j) ∧
      f (spinUnit 2) = 1 ∧
      (∀ a b, f (spinMul a b) = (1/2 : ℝ) •
        (rawMatMul (·*·) (f a) (f b) + rawMatMul (·*·) (f b) (f a))) := by
  let f : Spin 2 →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    { toFun := fun a => !![a.1 + a.2 0, a.2 1; a.2 1, a.1 - a.2 0]
      map_add' := by
        intro a b
        ext i j
        fin_cases i <;> fin_cases j <;> simp <;> ring
      map_smul' := by
        intro r a
        ext i j
        fin_cases i <;> fin_cases j <;> simp <;> ring }
  let g : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Spin 2 :=
    { toFun := fun A => ((A 0 0 + A 1 1) / 2,
        WithLp.toLp 2 ![(A 0 0 - A 1 1) / 2, A 0 1])
      map_add' := by
        intro A B
        apply Prod.ext
        · simp; ring
        · ext i
          fin_cases i <;> simp <;> ring
      map_smul' := by
        intro r A
        apply Prod.ext
        · simp; ring
        · ext i
          fin_cases i <;> simp <;> ring }
  refine ⟨f, g, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    apply Prod.ext
    · dsimp [f, g]; ring
    · ext i
      fin_cases i <;> dsimp [f, g] <;> ring
  · intro A hA
    ext i j
    fin_cases i <;> fin_cases j <;> dsimp [f, g] <;>
      first | ring | exact (hA 0 1).symm
  · intro a i j
    fin_cases i <;> fin_cases j <;> rfl
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [f, spinUnit]
  · intro a b
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [f, spinMul, rawMatMul, PiLp.inner_apply, Fin.sum_univ_two,
        Matrix.add_apply, Matrix.smul_apply] <;> ring

/-- Separate rank-two real interface: vector dimension 2, matrix size 2. -/
theorem spin_real_rank_two : Nonempty (SpinModel J 2) ↔ Nonempty (RealModel J 2) := by
  obtain ⟨f, g, hgf, hfg, hsym, hone, hmul⟩ := spin_real_coordinates
  have hf : Function.Injective f := Function.LeftInverse.injective hgf
  constructor
  · rintro ⟨M⟩
    refine ⟨{ map := f.comp M.equiv.toLinearMap
              injective := hf.comp M.equiv.injective
              range := ?_
              unit := ?_
              product := ?_ }⟩
    · intro A
      constructor
      · rintro ⟨x, rfl⟩
        exact hsym (M.equiv x)
      · intro hA
        refine ⟨M.equiv.symm (g A), ?_⟩
        change f (M.equiv (M.equiv.symm (g A))) = A
        rw [M.equiv.apply_symm_apply]
        exact hfg A hA
    · intro i j
      change f (M.equiv 1) i j = _
      rw [M.unit, hone]
      simp [Matrix.one_apply]
    · intro x y
      change f (M.equiv (x*y)) = _
      rw [M.mul]
      exact hmul (M.equiv x) (M.equiv y)
  · rintro ⟨M⟩
    have hM (x : J) : f (g (M.map x)) = M.map x :=
      hfg (M.map x) ((M.range (M.map x)).mp ⟨x, rfl⟩)
    let e : J →ₗ[ℝ] Spin 2 := g.comp M.map
    have he : Function.Bijective e := by
      constructor
      · intro x y h
        apply M.injective
        rw [← hM x, ← hM y]
        exact congrArg f h
      · intro a
        obtain ⟨x, hx⟩ := (M.range (f a)).mpr (hsym a)
        refine ⟨x, ?_⟩
        change g (M.map x) = a
        rw [hx, hgf]
    refine ⟨{ equiv := LinearEquiv.ofBijective e he
              unit := ?_
              mul := ?_ }⟩
    · apply hf
      change f (g (M.map 1)) = f (spinUnit 2)
      rw [hM, hone]
      ext i j
      simpa [Matrix.one_apply] using M.unit i j
    · intro x y
      apply hf
      change f (g (M.map (x*y))) = f (spinMul (g (M.map x)) (g (M.map y)))
      rw [hM, hmul, hM, hM]
      exact M.product x y

/-- Separate rank-two complex interface: vector dimension 3, matrix size 2. -/
theorem spin_complex_rank_two : Nonempty (SpinModel J 3) ↔ Nonempty (ComplexModel J 2) := by
  let f : Spin 3 →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := pauli
      map_add' := by
        intro a b
        ext i j
        fin_cases i <;> fin_cases j <;> simp [pauli] <;> ring
      map_smul' := by
        intro r a
        ext i j
        fin_cases i <;> fin_cases j <;> simp [pauli, Complex.real_smul] <;> ring }
  have hf : Function.Injective f := pauli_bijection.1
  have hr (A : Matrix (Fin 2) (Fin 2) ℂ) :
      (∃ a, f a = A) ↔ ∀ i j, star (A j i) = A i j := by
    change (∃ a, pauli a = A) ↔ _
    rw [← pauli_bijection.2 A]
    exact ⟨fun h i j => congrFun (congrFun h i) j, fun h => Matrix.ext h⟩
  have hu : f (spinUnit 3) = 1 := by
    change pauli (spinUnit 3) = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauli, spinUnit]
  have hm (a b : Spin 3) : f (spinMul a b) = (1/2 : ℝ) •
      (rawMatMul (·*·) (f a) (f b) + rawMatMul (·*·) (f b) (f a)) := by
    change pauli (spinMul a b) = (1/2 : ℝ) •
      (pauli a * pauli b + pauli b * pauli a)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauli, spinMul, Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_fin_eq_sum_range,
        Complex.ext_iff] <;> ring_nf <;> simp
  constructor
  · rintro ⟨M⟩
    refine ⟨{ map := f.comp M.equiv.toLinearMap
              injective := hf.comp M.equiv.injective
              range := ?_
              unit := ?_
              product := ?_ }⟩
    · intro A
      rw [← hr A]
      constructor
      · rintro ⟨x, hx⟩
        exact ⟨M.equiv x, hx⟩
      · rintro ⟨a, ha⟩
        exact ⟨M.equiv.symm a, by simpa using ha⟩
    · intro i j
      change f (M.equiv 1) i j = _
      rw [M.unit, hu]
      simp [Matrix.one_apply]
    · intro x y
      change f (M.equiv (x*y)) = _
      rw [M.mul]
      exact hm (M.equiv x) (M.equiv y)
  · rintro ⟨M⟩
    let E := LinearEquiv.ofInjective f hf
    let m : J →ₗ[ℝ] LinearMap.range f := M.map.codRestrict f.range (fun x =>
      (hr (M.map x)).mpr ((M.range (M.map x)).mp ⟨x, rfl⟩))
    let e : J →ₗ[ℝ] Spin 3 := E.symm.toLinearMap.comp m
    have hemap (x : J) : f (e x) = M.map x :=
      congrArg Subtype.val (E.apply_symm_apply (m x))
    have he : Function.Bijective e := by
      constructor
      · intro x y h
        apply M.injective
        rw [← hemap x, ← hemap y, h]
      · intro a
        obtain ⟨x, hx⟩ := (M.range (f a)).mpr ((hr (f a)).mp ⟨a, rfl⟩)
        exact ⟨x, hf ((hemap x).trans hx)⟩
    refine ⟨{ equiv := LinearEquiv.ofBijective e he
              unit := ?_
              mul := ?_ }⟩
    · apply hf
      change f (e 1) = f (spinUnit 3)
      rw [hemap, hu]
      ext i j
      simpa [Matrix.one_apply] using M.unit i j
    · intro x y
      apply hf
      change f (e (x*y)) = f (spinMul (e x) (e y))
      rw [hemap, hm, hemap, hemap]
      exact M.product x y

-- The proof expands the quaternionic matrix product entry by entry.
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private lemma spin_quaternion_coordinates :
    ∃ f : Spin 5 →ₗ[ℝ] Matrix (Fin 2) (Fin 2) (Quaternion ℝ),
    ∃ g : Matrix (Fin 2) (Fin 2) (Quaternion ℝ) →ₗ[ℝ] Spin 5,
      (∀ a, g (f a) = a) ∧
      (∀ A, (∀ i j, star (A j i) = A i j) → f (g A) = A) ∧
      (∀ a i j, star (f a j i) = f a i j) ∧
      f (spinUnit 5) = 1 ∧
      (∀ a b, f (spinMul a b) = (1/2 : ℝ) •
        (rawMatMul (·*·) (f a) (f b) + rawMatMul (·*·) (f b) (f a))) := by
  let f : Spin 5 →ₗ[ℝ] Matrix (Fin 2) (Fin 2) (Quaternion ℝ) :=
    { toFun := fun a =>
        !![(a.1 + a.2 0 : ℝ), ⟨a.2 1, a.2 2, a.2 3, a.2 4⟩;
           ⟨a.2 1, -a.2 2, -a.2 3, -a.2 4⟩, (a.1 - a.2 0 : ℝ)]
      map_add' := by
        intro a b
        apply Matrix.ext
        intro i j
        fin_cases i <;> fin_cases j <;> apply Quaternion.ext <;>
          simp <;> ring
      map_smul' := by
        intro r a
        apply Matrix.ext
        intro i j
        fin_cases i <;> fin_cases j <;> apply Quaternion.ext <;>
          simp <;> ring }
  let g : Matrix (Fin 2) (Fin 2) (Quaternion ℝ) →ₗ[ℝ] Spin 5 :=
    { toFun := fun A => (((A 0 0).re + (A 1 1).re) / 2,
        WithLp.toLp 2 ![((A 0 0).re - (A 1 1).re) / 2,
          (A 0 1).re, (A 0 1).imI, (A 0 1).imJ, (A 0 1).imK])
      map_add' := by
        intro A B
        apply Prod.ext
        · simp; ring
        · ext i
          fin_cases i <;> simp <;> ring
      map_smul' := by
        intro r A
        apply Prod.ext
        · simp; ring
        · ext i
          fin_cases i <;> simp <;> ring }
  refine ⟨f, g, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    apply Prod.ext
    · dsimp [f, g]; ring
    · ext i
      fin_cases i <;> dsimp [f, g] <;> ring
  · intro A hA
    have h00 := (Quaternion.star_eq_self.mp (hA 0 0))
    have h11 := (Quaternion.star_eq_self.mp (hA 1 1))
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j
    · dsimp [f, g]
      have hr : ((A 0 0).re + (A 1 1).re) / 2 +
          ((A 0 0).re - (A 1 1).re) / 2 = (A 0 0).re := by ring
      rw [hr]
      exact h00.symm
    · rfl
    · dsimp [f, g]
      calc
        _ = star (A 0 1) := by apply Quaternion.ext <;> simp
        _ = _ := hA 1 0
    · dsimp [f, g]
      have hr : ((A 0 0).re + (A 1 1).re) / 2 -
          ((A 0 0).re - (A 1 1).re) / 2 = (A 1 1).re := by ring
      rw [hr]
      exact h11.symm
  · intro a i j
    fin_cases i <;> fin_cases j <;> apply Quaternion.ext <;> simp [f]
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> apply Quaternion.ext <;>
      norm_num [f, spinUnit]
  · intro a b
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> apply Quaternion.ext <;>
      simp [f, spinMul, rawMatMul, PiLp.inner_apply, Fin.sum_univ_succ,
        Matrix.add_apply, Matrix.smul_apply, Quaternion.re_mul,
        Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

/-- Separate rank-two quaternionic interface: vector dimension 5, matrix size 2. -/
theorem spin_quaternion_rank_two : Nonempty (SpinModel J 5) ↔ Nonempty (QuaternionModel J 2) := by
  obtain ⟨f, g, hgf, hfg, hsym, hone, hmul⟩ := spin_quaternion_coordinates
  have hf : Function.Injective f := Function.LeftInverse.injective hgf
  constructor
  · rintro ⟨M⟩
    refine ⟨{ map := f.comp M.equiv.toLinearMap
              injective := hf.comp M.equiv.injective
              range := ?_
              unit := ?_
              product := ?_ }⟩
    · intro A
      constructor
      · rintro ⟨x, rfl⟩
        exact hsym (M.equiv x)
      · intro hA
        refine ⟨M.equiv.symm (g A), ?_⟩
        change f (M.equiv (M.equiv.symm (g A))) = A
        rw [M.equiv.apply_symm_apply]
        exact hfg A hA
    · intro i j
      change f (M.equiv 1) i j = _
      rw [M.unit, hone]
      simp [Matrix.one_apply]
    · intro x y
      change f (M.equiv (x*y)) = _
      rw [M.mul]
      exact hmul (M.equiv x) (M.equiv y)
  · rintro ⟨M⟩
    have hM (x : J) : f (g (M.map x)) = M.map x :=
      hfg (M.map x) ((M.range (M.map x)).mp ⟨x, rfl⟩)
    let e : J →ₗ[ℝ] Spin 5 := g.comp M.map
    have he : Function.Bijective e := by
      constructor
      · intro x y h
        apply M.injective
        rw [← hM x, ← hM y]
        exact congrArg f h
      · intro a
        obtain ⟨x, hx⟩ := (M.range (f a)).mpr (hsym a)
        refine ⟨x, ?_⟩
        change g (M.map x) = a
        rw [hx, hgf]
    refine ⟨{ equiv := LinearEquiv.ofBijective e he
              unit := ?_
              mul := ?_ }⟩
    · apply hf
      change f (g (M.map 1)) = f (spinUnit 5)
      rw [hM, hone]
      apply Matrix.ext
      intro i j
      simpa [Matrix.one_apply] using M.unit i j
    · intro x y
      apply hf
      change f (g (M.map (x*y))) = f (spinMul (g (M.map x)) (g (M.map y)))
      rw [hM, hmul, hM, hM]
      exact M.product x y

-- The coordinate expansion of the octonionic product uses both quaternion components.
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
private lemma spin_octonion_coordinates :
    ∃ f : Spin 9 →ₗ[ℝ] Matrix (Fin 2) (Fin 2) Oct,
    ∃ g : Matrix (Fin 2) (Fin 2) Oct →ₗ[ℝ] Spin 9,
      (∀ a, g (f a) = a) ∧
      (∀ A, (∀ i j, octConj (A j i) = A i j) → f (g A) = A) ∧
      (∀ a i j, octConj (f a j i) = f a i j) ∧
      (∀ i j, f (spinUnit 9) i j = if i = j then octOne else 0) ∧
      (∀ a b, f (spinMul a b) = (1/2 : ℝ) •
        (rawMatMul octMul (f a) (f b) + rawMatMul octMul (f b) (f a))) := by
  let f : Spin 9 →ₗ[ℝ] Matrix (Fin 2) (Fin 2) Oct :=
    { toFun := fun a =>
        let z : Oct := (⟨a.2 1, a.2 2, a.2 3, a.2 4⟩,
          ⟨a.2 5, a.2 6, a.2 7, a.2 8⟩)
        !![(((a.1 + a.2 0 : ℝ) : Quaternion ℝ), 0), z;
          octConj z, (((a.1 - a.2 0 : ℝ) : Quaternion ℝ), 0)]
      map_add' := by
        intro a b
        ext i j <;> fin_cases i <;> fin_cases j <;> simp [octConj] <;> ring
      map_smul' := by
        intro r a
        ext i j <;> fin_cases i <;> fin_cases j <;> simp [octConj] <;> ring }
  let g : Matrix (Fin 2) (Fin 2) Oct →ₗ[ℝ] Spin 9 :=
    { toFun := fun A => (((A 0 0).1.re + (A 1 1).1.re) / 2,
        WithLp.toLp 2 ![((A 0 0).1.re - (A 1 1).1.re) / 2,
          (A 0 1).1.re, (A 0 1).1.imI, (A 0 1).1.imJ, (A 0 1).1.imK,
          (A 0 1).2.re, (A 0 1).2.imI, (A 0 1).2.imJ, (A 0 1).2.imK])
      map_add' := by
        intro A B
        apply Prod.ext
        · simp; ring
        · ext i
          fin_cases i <;> simp <;> ring
      map_smul' := by
        intro r A
        apply Prod.ext
        · simp; ring
        · ext i
          fin_cases i <;> simp <;> ring }
  have hf (a : Spin 9) : f a =
      let z : Oct := (⟨a.2 1, a.2 2, a.2 3, a.2 4⟩,
        ⟨a.2 5, a.2 6, a.2 7, a.2 8⟩)
      !![(((a.1 + a.2 0 : ℝ) : Quaternion ℝ), 0), z;
        octConj z, (((a.1 - a.2 0 : ℝ) : Quaternion ℝ), 0)] := rfl
  have hg (A : Matrix (Fin 2) (Fin 2) Oct) : g A =
      (((A 0 0).1.re + (A 1 1).1.re) / 2,
        WithLp.toLp 2 ![((A 0 0).1.re - (A 1 1).1.re) / 2,
          (A 0 1).1.re, (A 0 1).1.imI, (A 0 1).1.imJ, (A 0 1).1.imK,
          (A 0 1).2.re, (A 0 1).2.imI, (A 0 1).2.imJ, (A 0 1).2.imK]) := rfl
  clear_value f g
  refine ⟨f, g, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    apply Prod.ext
    · simp [hf, hg]
    · ext i
      fin_cases i <;> simp [hf, hg]
  · intro A hA
    have h00 := hA 0 0
    have h11 := hA 1 1
    have h10 := hA 0 1
    simp [octConj, Prod.ext_iff, Quaternion.ext_iff] at h00 h11 h10
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      apply Prod.ext <;> apply Quaternion.ext <;>
      simp [hf, hg, octConj, -Quaternion.coe_div] <;> linarith
  · intro a i j
    fin_cases i <;> fin_cases j <;> ext <;> simp [hf, octConj]
  · intro i j
    fin_cases i <;> fin_cases j <;> ext <;> norm_num [hf, spinUnit, octOne, octConj]
  · intro a b
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [hf, spinMul, rawMatMul, octMul, octConj, PiLp.inner_apply,
        Fin.sum_univ_succ, Matrix.add_apply, Matrix.smul_apply] <;> ring

/-- The nine-dimensional spin vector space gives the octonionic matrix model of size two. -/
theorem spin_octonion_rank_two : Nonempty (SpinModel J 9) ↔
    Nonempty (MatrixModel J Oct octMul octConj octOne 2) := by
  obtain ⟨f, g, hgf, hfg, hsym, hone, hmul⟩ := spin_octonion_coordinates
  have hf : Function.Injective f := Function.LeftInverse.injective hgf
  constructor
  · rintro ⟨M⟩
    refine ⟨{ map := f.comp M.equiv.toLinearMap
              injective := hf.comp M.equiv.injective
              range := ?_
              unit := ?_
              product := ?_ }⟩
    · intro A
      constructor
      · rintro ⟨x, rfl⟩
        exact hsym (M.equiv x)
      · intro hA
        refine ⟨M.equiv.symm (g A), ?_⟩
        change f (M.equiv (M.equiv.symm (g A))) = A
        rw [M.equiv.apply_symm_apply]
        exact hfg A hA
    · intro i j
      change f (M.equiv 1) i j = _
      rw [M.unit]
      exact hone i j
    · intro x y
      change f (M.equiv (x*y)) = _
      rw [M.mul]
      exact hmul (M.equiv x) (M.equiv y)
  · rintro ⟨M⟩
    have hM (x : J) : f (g (M.map x)) = M.map x :=
      hfg (M.map x) ((M.range (M.map x)).mp ⟨x, rfl⟩)
    let e : J →ₗ[ℝ] Spin 9 := g.comp M.map
    have he : Function.Bijective e := by
      constructor
      · intro x y h
        apply M.injective
        rw [← hM x, ← hM y]
        exact congrArg f h
      · intro a
        obtain ⟨x, hx⟩ := (M.range (f a)).mpr (hsym a)
        refine ⟨x, ?_⟩
        change g (M.map x) = a
        rw [hx, hgf]
    refine ⟨{ equiv := LinearEquiv.ofBijective e he
              unit := ?_
              mul := ?_ }⟩
    · apply hf
      change f (g (M.map 1)) = f (spinUnit 9)
      rw [hM]
      apply Matrix.ext
      intro i j
      rw [hone]
      exact M.unit i j
    · intro x y
      apply hf
      change f (g (M.map (x*y))) = f (spinMul (g (M.map x)) (g (M.map y)))
      rw [hM, hmul, hM, hM]
      exact M.product x y

end SequentialRules

end
