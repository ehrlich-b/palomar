module

public import SequentialRules.PhysicsDefinitions


@[expose] public section

noncomputable section
open scoped BigOperators
open EuclideanJordan
namespace SequentialRules.Split.Helpers.Core

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

theorem spin_generator_formula_quadrature {d : ℕ} (M : SpinModel J d) (A : AxisField d) (a b y : J) (hi : StrictPositive a)
    (hs : (M.equiv a).2 ≠ 0)
    (hy : M.equiv y = ((M.equiv b).1, spinRotation A (M.equiv a) (M.equiv b).2)) :
    Q (sqrt a) y = spinOn M A a b := by
  classical
  -- Work in the same frame that defines the functional calculus.
  let r := resolve a
  let F := r.frame
  let l := r.eigenvalue
  have hdiag (f : Fin r.n → ℝ) :
      (∑ i, f i • F.p i) * (∑ i, f i • F.p i) = ∑ i, (f i * f i) • F.p i := by
    have hp (i j : Fin r.n) : F.p i * F.p j = if i = j then F.p j else 0 := by
      split_ifs with h
      · subst i
        exact F.orthIdem.idem j
      · exact F.orthIdem.orth i j h
    have hm (j : Fin r.n) : (∑ i, f i • F.p i) * F.p j = f j • F.p j := by
      rw [Finset.sum_mul]
      simp [smul_mul_assoc, hp]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_smul_comm, hm, smul_smul]
  have hl (i : Fin r.n) : 0 ≤ l i := by
    obtain ⟨ε, hε, x, hx⟩ := hi
    have he : x * x = ∑ j, (l j - ε) • F.p j := by
      calc
        x * x = a - ε • (1 : J) := hx
        _ = (∑ j, l j • F.p j) - ε • (∑ j, F.p j) := by
          rw [F.complete]
          exact congrArg (fun z => z - ε • (1 : J)) r.equation
        _ = ∑ j, (l j - ε) • F.p j := by
          simp only [sub_smul, Finset.sum_sub_distrib, Finset.smul_sum]
    have hxpos : IsSoS (jmulₗ J) (x * x) :=
      (isSoS_iff_exists_sq jmulₗ_comm jmulₗ_jordan jmulₗ_formallyReal
        jmulₗ_inner_assoc (1 : J) jmulₗ_one_mul _).mpr ⟨x, rfl⟩
    have h := nonneg_coeff_of_isSoS jmulₗ_comm jmulₗ_jordan jmulₗ_inner_assoc
      F.orthIdem.idem F.orthIdem.orth he hxpos (F.primitive i).ne_zero
    exact hε.le.trans (sub_nonneg.mp h)
  have hsq : sqrt a * sqrt a = a := by
    change (∑ i, Real.sqrt (l i) • F.p i) * (∑ i, Real.sqrt (l i) • F.p i) = a
    rw [hdiag]
    simpa only [Real.mul_self_sqrt (hl _)] using r.equation.symm
  have hpos : Positive (sqrt a) := by
    refine ⟨∑ i, Real.sqrt (Real.sqrt (l i)) • F.p i, ?_⟩
    simpa only [sqrt, cfc, Real.mul_self_sqrt (Real.sqrt_nonneg _)] using
      hdiag (fun i => Real.sqrt (Real.sqrt (l i)))
  -- The square root has a nonnegative scalar coordinate and is aligned with a.
  let x := M.equiv a
  let t := (M.equiv (sqrt a)).1
  let w := (M.equiv (sqrt a)).2
  let k := ‖w‖
  have hsp : spinMul (t, w) (t, w) = x :=
    (M.mul _ _).symm.trans (congrArg M.equiv hsq)
  have hscalar : t ^ 2 + k ^ 2 = x.1 := by
    simpa only [spinMul, pow_two, real_inner_self_eq_norm_sq] using congrArg Prod.fst hsp
  have hvec : (2 * t) • w = x.2 := by
    simpa only [spinMul, ← add_smul, two_mul] using congrArg Prod.snd hsp
  have hwle : k ≤ t := by
    obtain ⟨s, h⟩ := hpos
    let S := M.equiv s
    have hS : spinMul S S = (t, w) := (M.mul _ _).symm.trans (congrArg M.equiv h)
    have h1 : S.1 * S.1 + ‖S.2‖ ^ 2 = t := by
      simpa only [spinMul, real_inner_self_eq_norm_sq] using congrArg Prod.fst hS
    have h2 : (2 * S.1) • S.2 = w := by
      simpa only [spinMul, ← add_smul, two_mul] using congrArg Prod.snd hS
    dsimp only [k]
    rw [← h1, ← h2, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    nlinarith only [sq_nonneg (|S.1| - ‖S.2‖), sq_abs S.1]
  have ht : 0 < t := by
    refine lt_of_le_of_ne ((norm_nonneg w).trans hwle) ?_
    intro ht
    exact hs (by simpa [← ht] using hvec.symm)
  have hnorm : ‖x.2‖ = (2 * t) * k := by
    rw [← hvec, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  let u := ‖x.2‖⁻¹ • x.2
  have hxn : ‖x.2‖ ≠ 0 := norm_ne_zero_iff.mpr hs
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hxn]
  have hpu : ‖x.2‖ • u = x.2 := by
    simp [u, smul_smul, hxn]
  have hwu : k • u = w := by
    apply smul_right_injective (Vec d) (show 2 * t ≠ 0 by positivity)
    change (2 * t) • (k • u) = (2 * t) • w
    rw [smul_smul, ← hnorm, hpu, hvec]
  have hweight : Real.sqrt (x.1 ^ 2 - ‖x.2‖ ^ 2) = t ^ 2 - k ^ 2 := by
    rw [← hscalar, hnorm, show (t ^ 2 + k ^ 2) ^ 2 - ((2 * t) * k) ^ 2 = (t ^ 2 - k ^ 2) ^ 2 by ring]
    exact Real.sqrt_sq (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg w) hwle 2))
  -- The rotation fixes the axis and preserves the component along it.
  let v := (M.equiv b).2
  let R := spinRotation A x
  have hR : R u = u ∧ inner ℝ u (R v) = inner ℝ u v := by
    change spinRotation A x u = u ∧ inner ℝ u (spinRotation A x v) = inner ℝ u v
    unfold spinRotation
    split_ifs
    · exact ⟨rfl, rfl⟩
    · let T : Vec d →L[ℝ] Vec d := Real.log ((x.1 + ‖x.2‖) / (x.1 - ‖x.2‖)) • A.A u
      change NormedSpace.exp T u = u ∧ inner ℝ u (NormedSpace.exp T v) = inner ℝ u v
      have hT : T u = 0 := by simp [T, A.fixes u hu]
      have hskew (p : Vec d) : inner ℝ u (T p) = 0 := by
        simp only [T, smul_apply, real_inner_smul_right,
          A.skew u hu u p, A.fixes u hu, inner_zero_left, neg_zero, mul_zero]
      let L := (ContinuousLinearMap.apply ℝ (Vec d) u).prod
        ((innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ (Vec d) v))
      have hL : L (NormedSpace.exp T) = L 1 := by
        rw [NormedSpace.exp_eq_tsum ℝ, L.map_tsum
          (NormedSpace.expSeries_summable' (𝕂 := ℝ) T), tsum_eq_single 0]
        · simp
        · intro n hn
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
          have hz : (T ^ (m + 1)) u = 0 := by
            rw [pow_succ, mul_apply_eq_comp, hT, map_zero]
          have hz' : inner ℝ u ((T ^ (m + 1)) v) = 0 := by
            rw [pow_succ', mul_apply_eq_comp]
            exact hskew _
          have hzero : L (T ^ (m + 1)) = 0 := by
            change ((T ^ (m + 1)) u, inner ℝ u ((T ^ (m + 1)) v)) = (0, 0)
            rw [hz, hz']
          rw [map_smul, hzero, smul_zero]
      exact ⟨congrArg Prod.fst hL, congrArg Prod.snd hL⟩
  -- Transport Q to spin coordinates and compare the scalar and vector terms.
  let c := (M.equiv b).1
  let q := R v
  let z := inner ℝ u v
  have hinner : inner ℝ x.2 q = inner ℝ x.2 v := by
    rw [← hpu]
    simp only [real_inner_smul_left u]
    rw [hR.2]
  have hproj : (2 * inner ℝ w q) • w = (2 * k ^ 2 * z) • u := by
    rw [← hwu, real_inner_smul_left, hR.2, smul_smul]
    congr 1
    ring
  have hQ : (2 : ℝ) • spinMul (t, w) (spinMul (t, w) (c, q)) -
      spinMul (spinMul (t, w) (t, w)) (c, q) =
      ((t ^ 2 + k ^ 2) * c + inner ℝ ((2 * t) • w) q,
        c • ((2 * t) • w) + (t ^ 2 - k ^ 2) • q + (2 * inner ℝ w q) • w) := by
    apply Prod.ext
    · simp only [spinMul, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, inner_add_right,
        inner_add_left, real_inner_smul_right, real_inner_smul_left, real_inner_self_eq_norm_sq]
      ring
    · simp only [spinMul, Prod.snd_sub, Prod.smul_snd, real_inner_self_eq_norm_sq]
      module
  apply M.equiv.injective
  simp only [Q, spinOn, map_sub, map_smul, M.mul, hy, LinearEquiv.apply_symm_apply]
  change (2 : ℝ) • spinMul (t, w) (spinMul (t, w) (c, q)) -
    spinMul (spinMul (t, w) (t, w)) (c, q) = spinProduct A x (c, v)
  rw [hQ, hvec, hinner, hproj]
  rw [spinProduct, if_neg (show x.2 ≠ 0 from hs)]
  apply Prod.ext
  · rw [hscalar]
  · change c • x.2 + (t ^ 2 - k ^ 2) • q + (2 * k ^ 2 * z) • u =
      c • x.2 + (x.1 * z) • u + Real.sqrt (x.1 ^ 2 - ‖x.2‖ ^ 2) • R (v - z • u)
    rw [hweight, map_sub, map_smul, hR.1, ← hscalar]
    dsimp only [q]
    module

end SequentialRules.Split.Helpers.Core
