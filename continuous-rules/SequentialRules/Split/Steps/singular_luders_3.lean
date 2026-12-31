module

public import SequentialRules.Lib.Established

@[expose] public section


noncomputable section
open EuclideanJordan
namespace SequentialRules.ProofSupply

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]


-- prop:singular.
-- Compose the positive-cone square-root limit with the quadratic representation.
theorem singular_luders_3 (b a : J) (x : ℕ → J) (hx : ∀ n, Positive (x n)) (ha : Positive a)
    (ht : Filter.Tendsto x Filter.atTop (nhds a)) :
    Filter.Tendsto (fun n => luders (x n) b) Filter.atTop (nhds (luders a b)) := by
  let B : J →L[ℝ] J →L[ℝ] J :=
    ((LinearMap.toContinuousLinearMap : (J →ₗ[ℝ] J) ≃ₗ[ℝ] (J →L[ℝ] J)).toLinearMap.comp
      (jmulₗ J)).toContinuousLinearMap
  have hmul : Continuous (fun p : J × J => p.1 * p.2) := by
    change Continuous (fun p : J × J => B p.1 p.2)
    exact (B.continuous.comp continuous_fst).clm_apply continuous_snd
  have hQ : Continuous (fun y : J => Q y b) := by
    have hright : Continuous (fun y : J => y * b) :=
      hmul.comp (continuous_id.prodMk continuous_const)
    have hsq : Continuous (fun y : J => y * y) :=
      hmul.comp (continuous_id.prodMk continuous_id)
    exact (continuous_const.smul (hmul.comp (continuous_id.prodMk hright))).sub
      (hright.comp hsq)
  have hsqrt : Filter.Tendsto (fun n => sqrt (x n)) Filter.atTop (nhds (sqrt a)) := by
    classical
    have hdiag {m : ℕ} (F : JordanFrame J m) (s : Fin m → ℝ) (i : Fin m) :
        inner ℝ (F.p i) (∑ j, s j • F.p j) = s i * inner ℝ (F.p i) (1 : J) := by
      have heig : (∑ j, s j • F.p j) * F.p i = s i • F.p i := by
        rw [Finset.sum_mul, Finset.sum_eq_single i]
        · rw [smul_mul_assoc, F.orthIdem.idem i]
        · intro j _ hji
          rw [smul_mul_assoc, F.orthIdem.orth j i hji, smul_zero]
        · simp
      calc
        inner ℝ (F.p i) (∑ j, s j • F.p j) =
            inner ℝ ((∑ j, s j • F.p j) * F.p i) (1 : J) := by
          rw [EuclideanJordanAlgebra.inner_assoc,
            EuclideanJordanAlgebra.mul_comm _ (1 : J), EuclideanJordanAlgebra.one_mul]
        _ = _ := by rw [heig, real_inner_smul_left]
    have hself {m : ℕ} (F : JordanFrame J m) (s : Fin m → ℝ) :
        inner ℝ (∑ i, s i • F.p i) (∑ i, s i • F.p i) =
          inner ℝ (∑ i, s i ^ 2 • F.p i) (1 : J) := by
      simp_rw [sum_inner, real_inner_smul_left, hdiag, pow_two, mul_assoc]
    -- Expand the squared distance in the two complete frames.
    have hdist {k l : ℕ} (F : JordanFrame J k) (G : JordanFrame J l)
        (s : Fin k → ℝ) (t : Fin l → ℝ) :
        ‖(∑ i, s i • F.p i) - ∑ j, t j • G.p j‖ ^ 2 =
          ∑ ij : Fin k × Fin l, (s ij.1 - t ij.2) ^ 2 * inner ℝ (F.p ij.1) (G.p ij.2) := by
      have hcross (u : Fin k → ℝ) (v : Fin l → ℝ) :
          inner ℝ (∑ i, u i • F.p i) (∑ j, v j • G.p j) =
            ∑ ij : Fin k × Fin l, (u ij.1 * v ij.2) * inner ℝ (F.p ij.1) (G.p ij.2) := by
        rw [Fintype.sum_prod_type, sum_inner]
        simp_rw [real_inner_smul_left, inner_sum, real_inner_smul_right, Finset.mul_sum, mul_assoc]
      have hleft : inner ℝ (∑ i, s i ^ 2 • F.p i) (1 : J) =
          ∑ ij : Fin k × Fin l, s ij.1 ^ 2 * inner ℝ (F.p ij.1) (G.p ij.2) := by
        simpa only [one_smul, G.complete, mul_one] using hcross (fun i => s i ^ 2) (fun _ => 1)
      have hright : inner ℝ (∑ j, t j ^ 2 • G.p j) (1 : J) =
          ∑ ij : Fin k × Fin l, t ij.2 ^ 2 * inner ℝ (F.p ij.1) (G.p ij.2) := by
        rw [real_inner_comm (1 : J)]
        simpa only [one_smul, F.complete, one_mul] using hcross (fun _ => 1) (fun j => t j ^ 2)
      simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
        hself, hleft, hright]
      rw [real_inner_comm (∑ i, s i • F.p i) (∑ j, t j • G.p j)]
      simp only [hcross, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ij _ => ?_
      ring
    have hcoeff (y : J) (hy : Positive y) (i : Fin (resolve y).n) :
        0 ≤ (resolve y).eigenvalue i := by
      let r := resolve y
      exact nonneg_coeff_of_inner_nonneg jmulₗ_inner_assoc r.frame.orthIdem.idem
        r.frame.orthIdem.orth r.equation (r.frame.primitive i).ne_zero
        (by rw [real_inner_comm]; exact (square_cone_selfdual y).1 hy _ ⟨_, r.frame.orthIdem.idem i⟩)
    -- The nonnegative cross-frame inner products are weights for a scalar estimate.
    have hbound (y : J) (hy : Positive y) :
        ‖sqrt y - sqrt a‖ ≤ Real.sqrt (‖(1 : J)‖ * ‖y - a‖) := by
      let r := resolve y
      let s := resolve a
      let I := Fin r.n × Fin s.n
      let w (ij : I) := inner ℝ (r.frame.p ij.1) (s.frame.p ij.2)
      let d (ij : I) := r.eigenvalue ij.1 - s.eigenvalue ij.2
      let e (ij : I) := Real.sqrt (r.eigenvalue ij.1) - Real.sqrt (s.eigenvalue ij.2)
      have hw (ij : I) : 0 ≤ w ij :=
        (square_cone_selfdual _).1 ⟨_, r.frame.orthIdem.idem ij.1⟩ _ ⟨_, s.frame.orthIdem.idem ij.2⟩
      have hmass : (∑ ij, w ij) = ‖(1 : J)‖ ^ 2 := by
        rw [Fintype.sum_prod_type, ← real_inner_self_eq_norm_sq]
        simp only [w, ← inner_sum, s.frame.complete, ← sum_inner, r.frame.complete]
      have hydist : ‖y - a‖ ^ 2 = ∑ ij, d ij ^ 2 * w ij :=
        (congrArg₂ (fun u v : J => ‖u - v‖ ^ 2) r.equation s.equation).trans
          (hdist r.frame s.frame r.eigenvalue s.eigenvalue)
      have hsdist : ‖sqrt y - sqrt a‖ ^ 2 = ∑ ij, e ij ^ 2 * w ij :=
        hdist r.frame s.frame (fun i => Real.sqrt (r.eigenvalue i)) (fun j => Real.sqrt (s.eigenvalue j))
      have hscalar (ij : I) : (e ij ^ 2)^2 ≤ d ij ^ 2 := by
        let u := r.eigenvalue ij.1
        let v := s.eigenvalue ij.2
        calc
          _ ≤ ((Real.sqrt u)^2 - (Real.sqrt v)^2)^2 := by
            change ((Real.sqrt u - Real.sqrt v)^2)^2 ≤ _
            nlinarith only [mul_nonneg (sq_nonneg (Real.sqrt u - Real.sqrt v))
              (mul_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v))]
          _ = _ := by rw [Real.sq_sqrt (hcoeff y hy ij.1), Real.sq_sqrt (hcoeff a ha ij.2)]
      have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset I)
        (r := fun ij => e ij ^ 2 * w ij) (f := w) (g := fun ij => d ij ^ 2 * w ij)
        (fun ij _ => hw ij) (fun ij _ => mul_nonneg (sq_nonneg _) (hw ij))
        (fun ij _ => by
          rw [mul_pow]
          calc
            _ ≤ d ij ^ 2 * (w ij)^2 := mul_le_mul_of_nonneg_right (hscalar ij) (sq_nonneg _)
            _ = _ := by ring)
      rw [← hsdist, hmass, ← hydist, ← mul_pow] at hcs
      exact Real.le_sqrt_of_sq_le (le_of_pow_le_pow_left₀ two_ne_zero
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hcs)
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => hbound (x n) (hx n)) ?_
    have hn := tendsto_iff_norm_sub_tendsto_zero.mp ht
    simpa only [mul_zero, Real.sqrt_zero] using (hn.const_mul ‖(1 : J)‖).sqrt
  exact (hQ.tendsto (sqrt a)).comp hsqrt

end SequentialRules.ProofSupply
