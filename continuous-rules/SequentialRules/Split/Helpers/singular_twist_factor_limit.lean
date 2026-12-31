module

public import Mathlib.Topology.ContinuousMap.Weierstrass
public import SequentialRules.PhysicsDefinitions


@[expose] public section

noncomputable section
open scoped BigOperators
open EuclideanJordan
open scoped ComplexOrder
namespace SequentialRules.Split.Helpers.Core

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

theorem singular_twist_factor_limit {n : ℕ} (M : ComplexModel J n) (t : ℝ) (a b : J) (ha : IsEffect a)
    (x : ℕ → J) (hx : ∀ k, IsEffect (x k)) (hl : Filter.Tendsto x Filter.atTop (nhds a)) :
    Filter.Tendsto (fun k => twistFactor M t (x k) * M.map b * (twistFactor M t (x k)).conjTranspose)
      Filter.atTop (nhds (twistFactor M t a * M.map b * (twistFactor M t a).conjTranspose)) := by
  classical
  let L : J →L[ℝ] J →L[ℝ] J :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (jmulₗ J)).toContinuousLinearMap
  let : ContinuousMul J :=
    ⟨show Continuous (fun p : J × J => L p.1 p.2) from
      (L.continuous.comp continuous_fst).clm_apply continuous_snd⟩
  -- Multiplication within a frame is pointwise multiplication of coefficients.
  have hmul {m : ℕ} (F : JordanFrame J m) (u v : Fin m → ℝ) :
      (∑ i, u i • F.p i) * (∑ i, v i • F.p i) = ∑ i, (u i * v i) • F.p i := by
    have hentry (j i : Fin m) : F.p j * F.p i = if j = i then F.p i else 0 := by
      split_ifs with h
      · subst j; exact F.orthIdem.idem i
      · exact F.orthIdem.orth j i h
    have hact (i : Fin m) : (∑ j, u j • F.p j) * F.p i = u i • F.p i := by
      simp [Finset.sum_mul, smul_mul_assoc, hentry]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [mul_smul_comm, hact, smul_smul, mul_comm (v i)]
  have hpoly (p : Polynomial ℝ) : Continuous (SequentialRules.cfc (fun s => p.eval s) : J → J) := by
    induction p using Polynomial.induction_on with
    | C r =>
      refine (continuous_const : Continuous fun _ : J => r • (1 : J)).congr fun y => ?_
      simp only [SequentialRules.cfc, Polynomial.eval_C, ← Finset.smul_sum, JordanFrame.complete]
    | add p q hp hq =>
      refine (hp.add hq).congr fun y => ?_
      simp only [Pi.add_apply, SequentialRules.cfc, Polynomial.eval_add, add_smul, Finset.sum_add_distrib]
    | monomial k r ih =>
      refine (ih.mul continuous_id).congr fun y => ?_
      change SequentialRules.cfc (fun s => (Polynomial.C r * Polynomial.X ^ k).eval s) y * y = _
      conv_lhs => arg 2; rw [(resolve y).equation]
      simp only [SequentialRules.cfc, hmul, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, pow_succ, mul_assoc]
  have hspec (y : J) (hy : IsEffect y) (i : Fin (resolve y).n) :
      (resolve y).eigenvalue i ∈ Set.Icc (0 : ℝ) 1 := by
    let r := resolve y
    have hnonneg {z : J} {u : Fin r.n → ℝ} (hz : z = ∑ j, u j • r.frame.p j)
        (hp : Positive z) : 0 ≤ u i := by
      obtain ⟨v, hv⟩ := hp
      have hs : IsSoS (jmulₗ J) z :=
        (isSoS_iff_exists_sq jmulₗ_comm jmulₗ_jordan jmulₗ_formallyReal
          jmulₗ_inner_assoc (1 : J) jmulₗ_one_mul z).mpr ⟨v, hv.symm⟩
      exact nonneg_coeff_of_isSoS jmulₗ_comm jmulₗ_jordan jmulₗ_inner_assoc
        r.frame.orthIdem.idem r.frame.orthIdem.orth hz hs (r.frame.primitive i).ne_zero
    have hcompl : 1 - y = ∑ j, (1 - r.eigenvalue j) • r.frame.p j := by
      simp only [sub_smul, Finset.sum_sub_distrib, one_smul, r.frame.complete, ← r.equation]
    exact ⟨hnonneg r.equation hy.1, sub_nonneg.mp (hnonneg hcompl hy.2)⟩
  -- A uniform bound on the scalar coefficients gives a uniform norm bound.
  have hnorm {m : ℕ} (F : JordanFrame J m) (u : Fin m → ℝ) :
      ‖∑ i, u i • F.p i‖ ^ 2 = ∑ i, (u i)^2 * ‖F.p i‖ ^ 2 := by
    have hinner (z : J) : inner ℝ (z * z) (1 : J) = ‖z‖ ^ 2 := by
      rw [EuclideanJordanAlgebra.inner_assoc, EuclideanJordanAlgebra.mul_comm z (1 : J),
        EuclideanJordanAlgebra.one_mul, real_inner_self_eq_norm_sq]
    have hunit (i : Fin m) : inner ℝ (F.p i) (1 : J) = ‖F.p i‖ ^ 2 := by
      simpa only [F.orthIdem.idem i] using hinner (F.p i)
    rw [← hinner, hmul, sum_inner]
    simp only [real_inner_smul_left, hunit, pow_two]
  have hbound {m : ℕ} (F : JordanFrame J m) (u : Fin m → ℝ) {δ : ℝ}
      (hδ : 0 ≤ δ) (hu : ∀ i, |u i| ≤ δ) : ‖∑ i, u i • F.p i‖ ≤ δ * ‖(1 : J)‖ := by
    apply le_of_sq_le_sq _ (mul_nonneg hδ (norm_nonneg _))
    have h₁ : ‖(1 : J)‖ ^ 2 = ∑ i : Fin m, ‖F.p i‖ ^ 2 := by
      simpa only [one_smul, F.complete, one_pow, one_mul] using hnorm F (fun _ => 1)
    rw [hnorm F u, mul_pow, h₁, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (sq_le_sq.mpr (by simpa only [abs_of_nonneg hδ] using hu i))
        (sq_nonneg _)
  have hcfc (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1)) :
      ContinuousOn (SequentialRules.cfc f : J → J) {y | IsEffect y} := by
    apply continuousOn_of_uniform_approx_of_continuousOn
    intro U hU
    obtain ⟨ε, hε, hsub⟩ := Metric.uniformity_basis_dist.mem_iff.mp hU
    let δ := ε / (‖(1 : J)‖ + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf δ hδ
    refine ⟨SequentialRules.cfc (fun s => p.eval s), (hpoly p).continuousOn, fun y hy => hsub ?_⟩
    change dist (SequentialRules.cfc f y) (SequentialRules.cfc (fun s => p.eval s) y) < ε
    simp only [dist_eq_norm, SequentialRules.cfc, ← Finset.sum_sub_distrib, ← sub_smul]
    refine (hbound (resolve y).frame _ hδ.le ?_).trans_lt ?_
    · intro i
      rw [abs_sub_comm]
      exact (hp _ (hspec y hy i)).le
    · calc
        δ * ‖(1 : J)‖ < δ * (‖(1 : J)‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hδ
        _ = ε := div_mul_cancel₀ _ (by positivity)
  -- At zero the oscillating factor is bounded and the square root tends to zero.
  have hscalar (g : ℝ → ℝ) (hg : Continuous g) (hbdd : ∀ s, |g s| ≤ 1) :
      Continuous (fun s : ℝ => Real.sqrt s * g (t * Real.log s)) := by
    rw [continuous_iff_continuousAt]
    intro s
    rcases eq_or_ne s 0 with rfl | hs
    · unfold ContinuousAt
      simp only [Real.sqrt_zero, zero_mul]
      refine squeeze_zero_norm (a := Real.sqrt) (fun s => ?_)
        (by simpa only [Real.sqrt_zero] using Real.continuous_sqrt.tendsto 0)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (hbdd _)
    · exact Real.continuous_sqrt.continuousAt.mul
        (hg.continuousAt.comp (continuousAt_const.mul (Real.continuousAt_log hs)))
  have hmap : Continuous M.map := M.map.continuous_of_finiteDimensional
  have htwist : ContinuousOn (twistFactor M t) {y : J | IsEffect y} := by
    have hc := hmap.comp_continuousOn
      (hcfc _ (hscalar Real.cos Real.continuous_cos Real.abs_cos_le_one).continuousOn)
    have hs := hmap.comp_continuousOn
      (hcfc _ (hscalar Real.sin Real.continuous_sin Real.abs_sin_le_one).continuousOn)
    exact hc.add (hs.const_smul Complex.I)
  have hseq : Filter.Tendsto x Filter.atTop (nhdsWithin a {y : J | IsEffect y}) :=
    tendsto_nhdsWithin_iff.mpr ⟨hl, Filter.Eventually.of_forall hx⟩
  have htlim := (htwist a ha).tendsto.comp hseq
  have hconj : Continuous (fun A : Matrix (Fin n) (Fin n) ℂ => A.conjTranspose) := by fun_prop
  exact (htlim.mul tendsto_const_nhds).mul ((hconj.tendsto _).comp htlim)

end SequentialRules.Split.Helpers.Core
