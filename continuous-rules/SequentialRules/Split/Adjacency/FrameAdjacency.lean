module

public import SequentialRules.Lib.Established


@[expose] public section

noncomputable section
open scoped BigOperators
open EuclideanJordan

namespace SequentialRules.ThetaFrames

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

/-- Vary the common eigenvalue on q while fixing the complementary eigenvalue. -/
def adjacentEffect (q : J) (u : ℝ) : J :=
  Real.exp u • q + Real.exp (-1) • (1-q)

-- leaf adjacent/common_effects lem:adjacent 972
theorem adjacent_common_effects {n : ℕ} (F G : JordanFrame J n) (i j : Fin n)
    (hij : i ≠ j) (hpair : F.p i + F.p j = G.p i + G.p j)
    (u : ℝ) (hu : u < 0) :
    IsEffect (adjacentEffect (F.p i + F.p j) u) ∧
      StrictPositive (adjacentEffect (F.p i + F.p j) u) ∧
      Diagonal F.p (adjacentEffect (F.p i + F.p j) u) ∧
      Diagonal G.p (adjacentEffect (F.p i + F.p j) u) := by
  classical
  let s : Finset (Fin n) := {i, j}
  let c (k : Fin n) := if k ∈ s then Real.exp u else Real.exp (-1)
  have hdiag (H : JordanFrame J n) : adjacentEffect (H.p i + H.p j) u =
      ∑ k, c k • H.p k := by
    have hsum : (∑ k ∈ s, H.p k) = H.p i + H.p j := by simp [s, hij]
    have hcomp : (∑ k ∈ Finset.univ \ s, H.p k) = 1 - (H.p i + H.p j) := by
      rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ s), H.complete, hsum]
    simp only [c, ite_smul, Finset.sum_ite, Finset.filter_mem_eq_inter,
      Finset.univ_inter, ← Finset.sdiff_eq_filter, ← Finset.smul_sum, hsum, hcomp,
      adjacentEffect]
  have hpos (l : Fin n → ℝ) (hl : ∀ k, 0 ≤ l k) :
      Positive (∑ k, l k • F.p k) := by
    have h : IsSoS (jmulₗ J) (∑ k, l k • F.p k) := by
      apply isSoS_sum
      intro k _
      exact isSoS_smul_idem (m := jmulₗ J) (hl k) (F.orthIdem.idem k)
    obtain ⟨y, hy⟩ := (isSoS_iff_exists_sq (jmulₗ_comm (J := J)) jmulₗ_jordan
      jmulₗ_formallyReal jmulₗ_inner_assoc (1 : J) jmulₗ_one_mul _).mp h
    exact ⟨y, hy.symm⟩
  have hc_le (k : Fin n) : c k ≤ 1 := by
    dsimp only [c]
    split
    · exact Real.exp_le_one_iff.mpr hu.le
    · exact Real.exp_le_one_iff.mpr (by norm_num)
  let ε : ℝ := min (Real.exp u) (Real.exp (-1))
  have hε : 0 < ε := lt_min (Real.exp_pos _) (Real.exp_pos _)
  have hε_le (k : Fin n) : ε ≤ c k := by
    dsimp only [c]
    split
    · exact min_le_left _ _
    · exact min_le_right _ _
  refine ⟨⟨?_, ?_⟩, ⟨ε, hε, ?_⟩, ⟨c, hdiag F⟩, ⟨c, ?_⟩⟩
  · rw [hdiag F]
    exact hpos c (fun k => hε.le.trans (hε_le k))
  · change Positive (1 - adjacentEffect (F.p i + F.p j) u)
    rw [hdiag F, ← F.complete, ← Finset.sum_sub_distrib]
    simpa only [sub_smul, one_smul] using hpos (fun k => 1 - c k)
      (fun k => sub_nonneg.mpr (hc_le k))
  · change Positive (adjacentEffect (F.p i + F.p j) u - ε • (1 : J))
    rw [hdiag F, ← F.complete, Finset.smul_sum, ← Finset.sum_sub_distrib]
    simpa only [sub_smul] using hpos (fun k => c k - ε) (fun k => sub_nonneg.mpr (hε_le k))
  · rw [hpair]
    exact hdiag G

-- leaf adjacent/cross_witness lem:adjacent 970
theorem adjacent_cross_witness {n : ℕ} (M : ComplexModel J n) (F : JordanFrame J n)
    (i j k : Fin n) (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    ∃ x : Matrix (Fin n) (Fin n) ℂ,
      x ∈ CrossSpace (M.map (F.p i + F.p j)) (M.map (F.p k)) ∧
      M.map (F.p i + F.p j) * x * M.map (F.p k) ≠ 0 := by
  classical
  let a := F.p i + F.p j
  let b := F.p k
  let q := M.map a
  let p := M.map b
  change ∃ x, x ∈ CrossSpace q p ∧ q * x * p ≠ 0
  have hprod (u v : J) : M.map (u * v) =
      (1 / 2 : ℝ) • (M.map u * M.map v + M.map v * M.map u) := M.product u v
  have hidem (u : J) (hu : u * u = u) : M.map u * M.map u = M.map u := by
    simpa only [hu, ← two_smul ℝ, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
      one_smul] using (hprod u u).symm
  have hq : q * q = q :=
    hidem a (add_idem_of_orthogonal (F.orthIdem.idem i) (F.orthIdem.idem j)
      (F.orthIdem.orth i j hij))
  have hp : p * p = p := hidem b (F.orthIdem.idem k)
  have hab : a * b = 0 := by
    simp only [a, b, add_mul, F.orthIdem.orth i k hki.symm, F.orthIdem.orth j k hkj.symm,
      add_zero]
  have hsum : q * p + p * q = 0 := by
    have h := hprod a b
    rw [hab, map_zero] at h
    exact (smul_eq_zero_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0)).mp h.symm
  have hqp : q * p = 0 := by
    let : HasUniqueDiv (Matrix (Fin n) (Fin n) ℂ) := HasUniqueDiv.of_isTorsionFree ℝ _
    exact IsIdempotentElem.mul_eq_zero_of_anticommute hq hsum
  have hpq : p * q = 0 := by simpa only [hqp, zero_add] using hsum
  have hstar (u : J) : (M.map u).conjTranspose = M.map u :=
    Matrix.ext ((M.range _).mp ⟨u, rfl⟩)
  have hqs : q.conjTranspose = q := hstar a
  have hps : p.conjTranspose = p := hstar b
  -- The positive summands cannot cancel.
  have hq0 : q ≠ 0 := by
    intro hz
    have ha0 : a = 0 := M.injective (hz.trans (map_zero M.map).symm)
    have hji : 0 ≤ inner ℝ (F.p j) (F.p i) :=
      (SequentialRules.square_cone_selfdual _).mp ⟨F.p j, F.orthIdem.idem j⟩ _
        ⟨F.p i, F.orthIdem.idem i⟩
    have hpos : 0 < inner ℝ a (F.p i) := by
      dsimp only [a]
      rw [inner_add_left]
      exact add_pos_of_pos_of_nonneg (real_inner_self_pos.mpr (F.primitive i).ne_zero) hji
    rw [ha0, inner_zero_left] at hpos
    exact lt_irrefl _ hpos
  have hp0 : p ≠ 0 := by
    intro hz
    exact (F.primitive k).ne_zero (M.injective (hz.trans (map_zero M.map).symm))
  have entry (A : Matrix (Fin n) (Fin n) ℂ) (hA : A ≠ 0) : ∃ u v, A u v ≠ 0 := by
    by_contra! h
    exact hA (Matrix.ext h)
  obtain ⟨u, v, huv⟩ := entry q hq0
  obtain ⟨w, z, hwz⟩ := entry p hp0
  let e : Matrix (Fin n) (Fin n) ℂ := Matrix.vecMulVec (Pi.single v 1) (Pi.single w 1)
  have hnz : q * e * p ≠ 0 := by
    intro h
    apply mul_ne_zero huv hwz
    simpa only [e, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.mulVec_single_one,
      Matrix.single_one_vecMul, Matrix.vecMulVec_apply, Matrix.col_apply, Matrix.row_apply,
      Matrix.zero_apply] using congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A u z) h
  let x := q * e * p + p * e.conjTranspose * q
  have reassoc (A B C D E : Matrix (Fin n) (Fin n) ℂ) :
      A * (B * C * D) * E = (A * B) * C * (D * E) := by simp only [mul_assoc]
  have hqx : q * x * p = q * e * p := by
    simp only [x, mul_add, add_mul, reassoc, hq, hp, hqp, zero_mul, add_zero]
  have hpx : p * x * q = p * e.conjTranspose * q := by
    simp only [x, mul_add, add_mul, reassoc, hq, hp, hpq, zero_mul, zero_add]
  refine ⟨x, ⟨?_, ?_⟩, ?_⟩
  · simp only [x, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hqs, hps, ← mul_assoc]
    exact add_comm _ _
  · rw [hqx, hpx]
  · rwa [hqx]

-- leaf adjacent/cross_phase lem:adjacent 976
theorem adjacent_cross_phase {n : ℕ} (M : ComplexModel J n) (P : SequentialProduct J)
    (F : JordanFrame J n) (t : ℝ) (ht : FrameTwist M P F t)
    (q p : J) (hq : Idempotent q) (hp : Idempotent p) (hqp : q*p = 0)
    (u : ℝ) (ha : IsEffect (adjacentEffect q u)) (hi : StrictPositive (adjacentEffect q u))
    (hd : Diagonal F.p (adjacentEffect q u))
    (x : Matrix (Fin n) (Fin n) ℂ) (hx : x ∈ CrossSpace (M.map q) (M.map p))
    (y : J) (hy : M.map y = x) :
    M.map q * M.map (theta P (adjacentEffect q u) y) * M.map p =
      Complex.exp (Complex.I * (t * (u+1))) • (M.map q * x * M.map p) := by
  classical
  let a := adjacentEffect q u
  let S := M.map (inverseSqrt a)
  let W := twistFactor M t a
  have hstar (z : J) : (M.map z).conjTranspose = M.map z := by
    ext i j
    exact (M.range (M.map z)).mp ⟨z, rfl⟩ i j
  have hmul (z w : J) : M.map (z * w) =
      (1/2 : ℝ) • (M.map z * M.map w + M.map w * M.map z) := M.product z w
  have hquad (z w : J) : M.map (Q z w) = M.map z * M.map w * M.map z := by
    simp only [Q, map_sub, map_smul, hmul, smul_mul_assoc, mul_smul_comm,
      add_mul, mul_add, smul_add, smul_smul, mul_assoc]
    module
  have heffect (e : J) (he : Idempotent e) : IsEffect e := by
    have he1 : e * (1 : J) = e :=
      (EuclideanJordanAlgebra.mul_comm e 1).trans (EuclideanJordanAlgebra.one_mul e)
    refine ⟨⟨e, he⟩, ⟨1 - e, ?_⟩⟩
    rw [sub_mul, mul_sub, mul_sub, EuclideanJordanAlgebra.one_mul,
      EuclideanJordanAlgebra.one_mul, he1, he, sub_self, sub_zero]
  have hleft (z : J) : M.map (leftMap P a z) = W * M.map z * W.conjTranspose := by
    have h (e : J) (he : IsEffect e) :
        M.map (leftMap P a e) = W * M.map e * W.conjTranspose := by
      rw [(leftMap_spec P a ha).1 e he]
      exact ht a e ha hi hd he
    nth_rw 1 2 [(resolve z).equation]
    simp only [map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h _ (heffect _ ((resolve z).frame.orthIdem.idem i))]
  have htheta : M.map (theta P a y) = (S * W) * x * (S * W).conjTranspose := by
    simp only [theta, hquad, hleft, hy, Matrix.conjTranspose_mul, S, hstar, mul_assoc]
  have hunit : M.map (1 : J) = 1 := by
    ext i j
    rw [M.unit, Matrix.one_apply]
  have hidem (z : J) (hz : Idempotent z) : M.map z * M.map z = M.map z := by
    have h := hmul z z
    rw [show z * z = z from hz, ← two_smul ℝ, smul_smul] at h
    norm_num at h
    exact h.symm
  have horth (z w : J) (hz : Idempotent z) (hzw : z * w = 0) :
      M.map z * M.map w = 0 := by
    have h := hmul z w
    rw [hzw, map_zero] at h
    let := HasUniqueDiv.of_isTorsionFree ℝ (Matrix (Fin n) (Fin n) ℂ)
    exact IsIdempotentElem.mul_eq_zero_of_anticommute (hidem z hz)
      ((smul_eq_zero.mp h.symm).resolve_left (by norm_num))
  let R := resolve a
  let E (i : Fin R.n) := M.map (R.frame.p i)
  have hsum : ∑ i, E i = 1 := by
    simp only [E, ← map_sum, R.frame.complete, hunit]
  have heig (i : Fin R.n) : E i * M.map a = R.eigenvalue i • E i := by
    have ha' : M.map a = ∑ j, R.eigenvalue j • E j := by
      simpa only [map_sum, map_smul, E] using congrArg M.map R.equation
    rw [ha', Finset.mul_sum, Finset.sum_eq_single i]
    · rw [mul_smul_comm, hidem _ (R.frame.orthIdem.idem i)]
    · intro j _ hji
      rw [mul_smul_comm, horth _ _ (R.frame.orthIdem.idem i)
        (R.frame.orthIdem.orth i j (Ne.symm hji)), smul_zero]
    · simp
  have hcfc (f : ℝ → ℝ) (z : J) (r : ℝ)
      (hz : M.map a * M.map z = r • M.map z) :
      M.map (cfc f a) * M.map z = f r • M.map z := by
    -- Only the summands with matching eigenvalue can survive multiplication by M.map z.
    have h (i : Fin R.n) : f (R.eigenvalue i) • (E i * M.map z) = f r • (E i * M.map z) := by
      by_cases hzi : E i * M.map z = 0
      · simp only [hzi, smul_zero]
      · have hr : R.eigenvalue i = r := by
          apply (smul_left_inj hzi).mp
          rw [← smul_mul_assoc, ← heig, mul_assoc, hz, mul_smul_comm]
        rw [hr]
    change M.map (∑ i, f (R.eigenvalue i) • R.frame.p i) * M.map z = _
    simp only [map_sum, map_smul, Finset.sum_mul, smul_mul_assoc]
    change ∑ i, f (R.eigenvalue i) • (E i * M.map z) = _
    simp_rw [h]
    rw [← Finset.smul_sum, ← Finset.sum_mul, hsum, one_mul]
  have haform : M.map a = Real.exp u • M.map q + Real.exp (-1) • (1 - M.map q) := by
    simp only [a, adjacentEffect, map_add, map_smul, map_sub, hunit]
  have haq : M.map a * M.map q = Real.exp u • M.map q := by
    simp only [haform, add_mul, smul_mul_assoc, sub_mul, one_mul, hidem q hq,
      sub_self, smul_zero, add_zero]
  have hap : M.map a * M.map p = Real.exp (-1) • M.map p := by
    simp only [haform, add_mul, smul_mul_assoc, sub_mul, one_mul, horth q p hq hqp,
      sub_zero, smul_zero, zero_add]
  have hcsmul (r : ℝ) (Z : Matrix (Fin n) (Fin n) ℂ) : r • Z = (r : ℂ) • Z :=
    (IsScalarTower.algebraMap_smul ℂ r Z).symm
  -- On an eigenspace with log-eigenvalue r, the inverse square root cancels
  -- the positive factor of the twist, leaving only its phase.
  have hpull (r : ℝ) (z : J) (hz : M.map a * M.map z = Real.exp r • M.map z) :
      (S * W) * M.map z = Complex.exp (Complex.I * (t * r)) • M.map z ∧
      M.map z * (S * W) = Complex.exp (Complex.I * (t * r)) • M.map z := by
    have hl (f : ℝ → ℝ) : M.map z * M.map (cfc f a) = f (Real.exp r) • M.map z := by
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hstar, star_trivial]
        using congrArg Matrix.conjTranspose (hcfc f z (Real.exp r) hz)
    have hc (f : ℝ → ℝ) : Commute (M.map (cfc f a)) (M.map z) :=
      (hcfc f z (Real.exp r) hz).trans (hl f).symm
    have hW : Commute W (M.map z) := (hc _).add_left ((hc _).smul_left Complex.I)
    have hSW : Commute (S * W) (M.map z) := (hc (fun w => (Real.sqrt w)⁻¹)).mul_left hW
    rw [hSW.eq, and_self]
    change M.map z * (M.map (cfc (fun w => (Real.sqrt w)⁻¹) a) * W) = _
    rw [← mul_assoc, hl, smul_mul_assoc]
    unfold W twistFactor
    rw [mul_add, mul_smul_comm, hl, hl, Real.log_exp]
    have hv : Real.sqrt (Real.exp r) ≠ 0 := Real.sqrt_ne_zero'.mpr (Real.exp_pos r)
    simp only [smul_add, ← smul_comm Complex.I ((Real.sqrt (Real.exp r))⁻¹), smul_smul,
      inv_mul_cancel_left₀ hv]
    simp only [hcsmul, smul_smul, ← add_smul, Complex.ofReal_cos, Complex.ofReal_sin,
      Complex.ofReal_mul]
    rw [mul_comm Complex.I ((t : ℂ) * r), Complex.exp_mul_I,
      mul_comm (Complex.sin ((t : ℂ) * r)) Complex.I]
  have hpullp : (S * W).conjTranspose * M.map p =
      Complex.exp (Complex.I * (t : ℂ)) • M.map p := by
    have hs : star (Complex.exp (Complex.I * ((t : ℂ) * ((-1 : ℝ) : ℂ)))) =
        Complex.exp (Complex.I * (t : ℂ)) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      simp
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hstar, hs]
      using congrArg Matrix.conjTranspose (hpull (-1) p hap).2
  -- The p-column of a cross-space element lands entirely in the q-corner.
  have hxcol : x * M.map p = M.map q * x * M.map p := by
    have h := congrArg (fun X => X * M.map p) (show x = _ from hx.2)
    simpa only [add_mul, mul_assoc, hidem p hp, horth q p hq hqp, mul_zero, add_zero] using h
  have hcol : M.map (theta P a y) * M.map p =
      Complex.exp (Complex.I * (t * (u+1))) • (M.map q * x * M.map p) := by
    calc
      _ = (S * W) * (x * ((S * W).conjTranspose * M.map p)) := by
        simp only [htheta, mul_assoc]
      _ = _ := by
        rw [hpullp, mul_smul_comm, mul_smul_comm, hxcol, ← mul_assoc, ← mul_assoc,
          (hpull u q haq).1, smul_mul_assoc, smul_mul_assoc, smul_smul, ← Complex.exp_add]
        rw [show Complex.I * (t : ℂ) + Complex.I * ((t : ℂ) * u) =
          Complex.I * ((t : ℂ) * (u + 1)) by ring]
  change M.map q * M.map (theta P a y) * M.map p = _
  rw [mul_assoc, hcol, mul_smul_comm]
  simp only [← mul_assoc, hidem q hq]

-- leaf adjacent/phase_injective lem:adjacent 984
theorem adjacent_phase_injective (s t : ℝ)
    (h : ∀ u : ℝ, u < 0 →
      Complex.exp (Complex.I * (s * (u+1))) = Complex.exp (Complex.I * (t * (u+1)))) :
    s = t := by
  let d : ℝ := s - t
  let δ : ℝ := 1 / (2 * (|d| + 1))
  have hδpos : 0 < δ := by positivity
  have hδlt : δ < 1 := by
    dsimp [δ]
    rw [div_lt_iff₀ (by positivity : 0 < 2 * (|d| + 1))]
    nlinarith [abs_nonneg d]
  have hexp : Complex.exp (Complex.I * (s * δ)) =
      Complex.exp (Complex.I * (t * δ)) := by
    have hu : δ - 1 < 0 := by linarith [hδlt]
    have hsum : (↑(δ - 1 : ℝ) + 1 : ℂ) = ↑δ := by
      push_cast
      ring
    simpa only [hsum] using h (δ - 1) hu
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hreal : s * δ = t * δ + (k : ℝ) * (2 * Real.pi) := by
    have him := congrArg Complex.im hk
    simpa [mul_assoc, mul_comm, mul_left_comm] using him
  have hdiff : d * δ = (k : ℝ) * (2 * Real.pi) := by
    dsimp [d]
    nlinarith [hreal]
  have hsmall : |d * δ| < 1 := by
    calc
      |d * δ| = |d| / (2 * (|d| + 1)) := by
        rw [abs_mul, abs_of_pos hδpos]
        simp [δ]
        field_simp
      _ < 1 := (div_lt_iff₀ (by positivity : 0 < 2 * (|d| + 1))).2 (by
        nlinarith [abs_nonneg d])
  have hpi : 1 < 2 * Real.pi := by linarith [Real.two_le_pi]
  have habs : |(k : ℝ)| * (2 * Real.pi) = |d * δ| := by
    calc
      |(k : ℝ)| * (2 * Real.pi) = |(k : ℝ) * (2 * Real.pi)| := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      _ = |d * δ| := by rw [← hdiff]
  have hkabs : |(k : ℝ)| < 1 := by
    by_contra hc
    have hc' : 1 ≤ |(k : ℝ)| := le_of_not_gt hc
    have hlower : 1 ≤ |(k : ℝ)| * (2 * Real.pi) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hc') (sub_nonneg.mpr hpi.le)]
    linarith
  have hkzero : k = 0 := by
    apply Int.abs_lt_one_iff.mp
    exact_mod_cast hkabs
  have hdzero : d = 0 := by
    have : d * δ = 0 := by simpa [hkzero] using hdiff
    exact (mul_eq_zero.mp this).resolve_right (ne_of_gt hδpos)
  dsimp [d] at hdzero
  linarith

-- assembly adjacent lem:adjacent 966
theorem adjacent (P : SequentialProduct J) {n : ℕ} (M : ComplexModel J n) (hn : 3 ≤ n) (F G : JordanFrame J n) (hFG : Adjacent F G) (s t : ℝ) (hs : FrameTwist M P F s) (ht : FrameTwist M P G t) : s = t := by
  classical
  obtain ⟨i, j, hij, hpair, _⟩ := hFG
  have hk : ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
    let S : Finset (Fin n) := {i, j}
    have hcard : S.card < (Finset.univ : Finset (Fin n)).card := by
      simpa [S, hij] using (show 2 < n by omega)
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    exact ⟨k, by simpa [S, not_or] using hk⟩
  obtain ⟨k, hki, hkj⟩ := hk
  let q := F.p i + F.p j
  let p := F.p k
  have hq : Idempotent q := by
    change (F.p i + F.p j) * (F.p i + F.p j) = _
    simp [mul_add, add_mul, F.orthIdem.idem, F.orthIdem.orth, hij, Ne.symm hij, q]
  have hp : Idempotent p := F.orthIdem.idem k
  have hqp : q*p = 0 := by simp [q, p, add_mul, F.orthIdem.orth, hki.symm, hkj.symm]
  obtain ⟨x, hx, hx0⟩ := adjacent_cross_witness M F i j k hij hki hkj
  obtain ⟨y, hy⟩ := (M.range x).mpr (fun i j => by
    have h := congrArg (fun a : Matrix (Fin n) (Fin n) ℂ => a i j) hx.1
    exact h)
  apply adjacent_phase_injective
  intro u hu
  obtain ⟨ha, hi, hF, hG⟩ := adjacent_common_effects F G i j hij hpair u hu
  have he := (adjacent_cross_phase M P F s hs q p hq hp hqp u ha hi hF x hx y hy).symm.trans
    (adjacent_cross_phase M P G t ht q p hq hp hqp u ha hi hG x hx y hy)
  exact smul_left_injective ℂ hx0 he

end SequentialRules.ThetaFrames
