module

public import SequentialRules.Lib.Established


@[expose] public section

noncomputable section
open EuclideanJordan
namespace SequentialRules.ProofSupply

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]


-- sec:spin-nec.
-- Reduce inverse-square-root scaling to the scalar spectral function and cancel the two Q factors.
theorem spin_cone_normalization_3 (x : J) (hx : StrictPositive x) (c : ℝ) (hc : 0 < c) (y : J) :
    Q (inverseSqrt (c • x)) (c • y) = Q (inverseSqrt x) y := by
  classical
  let eval {a : J} (R : Resolution a) (f : ℝ → ℝ) : J :=
    ∑ i, f (R.eigenvalue i) • R.frame.p i
  have eigen {a : J} (R : Resolution a) (i : Fin R.n) :
      a * R.frame.p i = R.eigenvalue i • R.frame.p i := by
    calc
      a * R.frame.p i = R.frame.p i * a := EuclideanJordanAlgebra.mul_comm _ _
      _ = R.frame.p i * (∑ k, R.eigenvalue k • R.frame.p k) :=
        congrArg (fun z => R.frame.p i * z) R.equation
      _ = ∑ k, R.eigenvalue k • (R.frame.p k * R.frame.p i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        rw [mul_comm (R.frame.p i) (R.eigenvalue k • R.frame.p k), smul_mul_assoc]
      _ = R.eigenvalue i • R.frame.p i := by
        rw [Finset.sum_eq_single i]
        · simp [R.frame.orthIdem.idem i]
        · intro j hj hji
          rw [R.frame.orthIdem.orth j i hji, smul_zero]
        · simp
  have inner_eval {a : J} (R S : Resolution a) (f : ℝ → ℝ) (j : Fin S.n) :
      inner ℝ (eval R f) (S.frame.p j) =
        f (S.eigenvalue j) * inner ℝ (1 : J) (S.frame.p j) := by
    change inner ℝ (∑ i, f (R.eigenvalue i) • R.frame.p i) (S.frame.p j) = _
    rw [← R.frame.complete]
    simp only [sum_inner, real_inner_smul_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : R.eigenvalue i = S.eigenvalue j
    · rw [h]
    · have he := EuclideanJordanAlgebra.inner_assoc a (R.frame.p i) (S.frame.p j)
      rw [eigen R i, eigen S j, real_inner_smul_left, real_inner_smul_right] at he
      have hz : inner ℝ (R.frame.p i) (S.frame.p j) = 0 :=
        (mul_eq_zero.mp (show (R.eigenvalue i - S.eigenvalue j) *
          inner ℝ (R.frame.p i) (S.frame.p j) = 0 by rw [sub_mul, he, sub_self])).resolve_left
          (sub_ne_zero.mpr h)
      simp only [hz, mul_zero]
  have eval_unique {a : J} (R S : Resolution a) (f : ℝ → ℝ) : eval R f = eval S f := by
    let w : J := eval R f - eval S f
    have h (T : Resolution a) (j : Fin T.n) : inner ℝ w (T.frame.p j) = 0 := by
      change inner ℝ (eval R f - eval S f) (T.frame.p j) = 0
      rw [inner_sub_left, inner_eval R T f j, inner_eval S T f j, sub_self]
    have he (T : Resolution a) : inner ℝ w (eval T f) = 0 := by
      simp [eval, inner_sum, real_inner_smul_right, h T]
    apply sub_eq_zero.mp
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp (by
      change inner ℝ w (eval R f - eval S f) = 0
      rw [inner_sub_right, he R, he S, sub_self])
  have cfc_eval {a : J} (R : Resolution a) (f : ℝ → ℝ) : cfc f a = eval R f := by
    change eval (resolve a) f = eval R f
    exact eval_unique (resolve a) R f
  let R := resolve x
  obtain ⟨ε, hε, hbelow⟩ := hx
  have hcone (a : J) : Positive a ↔ IsSoS (jmulₗ J) a := by
    have h := isSoS_iff_exists_sq (jmulₗ_comm (J := J)) jmulₗ_jordan
      jmulₗ_formallyReal jmulₗ_inner_assoc (1 : J) jmulₗ_one_mul a
    constructor
    · rintro ⟨z, hz⟩
      exact h.mpr ⟨z, hz.symm⟩
    · intro ha
      obtain ⟨z, hz⟩ := h.mp ha
      exact ⟨z, hz.symm⟩
  have hSos : IsSoS (jmulₗ J) (x - ε • (1 : J)) :=
    (hcone _).mp hbelow
  have hShift : x - ε • (1 : J) =
      ∑ i, (R.eigenvalue i - ε) • R.frame.p i := by
    calc
      x - ε • (1 : J) = (∑ i, R.eigenvalue i • R.frame.p i) - ε • (1 : J) :=
        congrArg (fun z => z - ε • (1 : J)) R.equation
      _ = (∑ i, R.eigenvalue i • R.frame.p i) - ε • (∑ i, R.frame.p i) := by
        rw [R.frame.complete]
      _ = ∑ i, (R.eigenvalue i • R.frame.p i - ε • R.frame.p i) := by
        rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      _ = ∑ i, (R.eigenvalue i - ε) • R.frame.p i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [← sub_smul]
  have hidem : ∀ i, jmulₗ J (R.frame.p i) (R.frame.p i) = R.frame.p i :=
    fun i => R.frame.orthIdem.idem i
  have horth : ∀ i j, i ≠ j → jmulₗ J (R.frame.p i) (R.frame.p j) = 0 :=
    fun i j hij => R.frame.orthIdem.orth i j hij
  have hevpos (i : Fin R.n) : 0 < R.eigenvalue i := by
    have hnonneg : 0 ≤ R.eigenvalue i - ε :=
      nonneg_coeff_of_isSoS (jmulₗ_comm (J := J)) jmulₗ_jordan
        jmulₗ_inner_assoc hidem horth hShift hSos (R.frame.primitive i |>.ne_zero)
    linarith [hnonneg]
  let T : Resolution (c • x) := {
    n := R.n
    frame := R.frame
    eigenvalue := fun i => c * R.eigenvalue i
    equation := by
      calc
        c • x = c • (∑ i, R.eigenvalue i • R.frame.p i) :=
          congrArg (fun z => c • z) R.equation
        _ = ∑ i, (c * R.eigenvalue i) • R.frame.p i := by
          simp only [Finset.smul_sum, smul_smul]
  }
  let s : ℝ := (Real.sqrt c)⁻¹
  have hsqrt : Real.sqrt c ≠ 0 := (Real.sqrt_pos.2 hc).ne'
  have hfunc (t : ℝ) (ht : 0 ≤ t) :
      (Real.sqrt (c * t))⁻¹ = s * (Real.sqrt t)⁻¹ := by
    rw [Real.sqrt_mul' c ht, mul_inv]
  have hinv : inverseSqrt (c • x) = s • inverseSqrt x := by
    change cfc (fun t => (Real.sqrt t)⁻¹) (c • x) =
      s • cfc (fun t => (Real.sqrt t)⁻¹) x
    rw [cfc_eval T (fun t => (Real.sqrt t)⁻¹), cfc_eval R (fun t => (Real.sqrt t)⁻¹)]
    dsimp [eval]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hfunc (R.eigenvalue i) (le_of_lt (hevpos i)), smul_smul]
  have hs : s ^ 2 * c = 1 := by
    dsimp [s]
    field_simp [hsqrt]
    rw [Real.sq_sqrt (le_of_lt hc)]
  have hsc : c * s * s = 1 ∧ c * (s * s) = 1 := by
    constructor <;> nlinarith [hs]
  rw [hinv]
  simp [Q, smul_mul_assoc, mul_smul_comm, smul_smul, hsc.1, hsc.2]


end SequentialRules.ProofSupply
