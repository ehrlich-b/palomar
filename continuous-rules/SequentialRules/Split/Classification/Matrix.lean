module

public import SequentialRules.Lib.Established
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import SequentialRules.Split.Steps.ComplexEffect
public import SequentialRules.Split.Classification.SingularTwist
public import SequentialRules.Split.Helpers.factor_multiplication_common_frame
public import SequentialRules.Split.Helpers.factor_multiplication_diagonal


@[expose] public section

noncomputable section
open EuclideanJordan
open scoped ComplexOrder
namespace SequentialRules.ProofSupply

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

/-- Use the unique preimage of a Hermitian sandwich to define the total candidate. -/
def twisted {n : ℕ} (M : ComplexModel J n) (t : ℝ) (a b : J) : J := by
  classical
  let x := twistFactor M t a * M.map b * (twistFactor M t a).conjTranspose
  exact if h : ∃ c, M.map c = x then Classical.choose h else 0

theorem map_twisted {n : ℕ} (M : ComplexModel J n) (t : ℝ) (a b : J) :
    M.map (twisted M t a b) =
      twistFactor M t a * M.map b * (twistFactor M t a).conjTranspose := by
  classical
  have hb : (M.map b).conjTranspose = M.map b := by
    ext i j
    exact (M.range (M.map b)).1 ⟨b, rfl⟩ i j
  have hx : ∃ c, M.map c =
      twistFactor M t a * M.map b * (twistFactor M t a).conjTranspose := by
    apply (M.range _).2
    intro i j
    have hh : (twistFactor M t a * M.map b *
        (twistFactor M t a).conjTranspose).conjTranspose =
        twistFactor M t a * M.map b * (twistFactor M t a).conjTranspose := by
      simp [Matrix.conjTranspose_mul, hb, mul_assoc]
    exact congrFun (congrFun hh i) j
  simpa only [twisted, dif_pos hx] using Classical.choose_spec hx

def FactorModulus {n : ℕ} (M : ComplexModel J n) (t : ℝ) (a : J) : Prop :=
  twistFactor M t a * (twistFactor M t a).conjTranspose = M.map a ∧
  (twistFactor M t a).conjTranspose * twistFactor M t a = M.map a

-- prop:singular
theorem singular_twist (P : SequentialProduct J) {n : ℕ} (M : ComplexModel J n) (t : ℝ) (h : ∀ a b, IsEffect a → StrictPositive a → IsEffect b → M.map (P.sp a b) = twistFactor M t a*M.map b*(twistFactor M t a).conjTranspose) : Twist M t P.sp := by
  exact SequentialRules.Split.singular_twist P M t h

-- lem:twist-sufficiency
theorem complex_effect_iff {n : ℕ} (M : ComplexModel J n) (a : J) :
    IsEffect a ↔ (M.map a).PosSemidef ∧ (1 - M.map a).PosSemidef := by
  apply SequentialRules.Split.Steps.complex_effect_iff <;> assumption

-- lem:twist-sufficiency
theorem factor_modulus {n : ℕ} (M : ComplexModel J n) (t : ℝ) (a : J)
    (ha : IsEffect a) : FactorModulus M t a := by
  classical
  let r := resolve a
  let e (i : Fin r.n) := M.map (r.frame.p i)
  have hnonneg (i : Fin r.n) : 0 ≤ r.eigenvalue i := by
    obtain ⟨x, hx⟩ := ha.1
    have hs : IsSoS (jmulₗ J) a :=
      (isSoS_iff_exists_sq jmulₗ_comm jmulₗ_jordan jmulₗ_formallyReal
        jmulₗ_inner_assoc (1 : J) jmulₗ_one_mul a).mpr ⟨x, hx.symm⟩
    exact nonneg_coeff_of_isSoS jmulₗ_comm jmulₗ_jordan jmulₗ_inner_assoc
      r.frame.orthIdem.idem r.frame.orthIdem.orth r.equation hs
      (r.frame.primitive i).ne_zero
  have hHerm (i : Fin r.n) : (e i).conjTranspose = e i := by
    ext j k
    exact (M.range (e i)).1 ⟨r.frame.p i, rfl⟩ j k
  have hprod (x y : J) : M.map x * M.map y + M.map y * M.map x = (2 : ℝ) • M.map (x * y) := by
    have h := M.product x y
    change M.map (x * y) = (1 / 2 : ℝ) • (M.map x * M.map y + M.map y * M.map x) at h
    rw [h, smul_smul]
    norm_num
  have hidem (i : Fin r.n) : e i * e i = e i := by
    have h := hprod (r.frame.p i) (r.frame.p i)
    rw [r.frame.orthIdem.idem i, ← two_smul ℝ] at h
    exact smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0) h
  have horth (i j : Fin r.n) (hij : i ≠ j) : e i * e j = 0 := by
    have h := hprod (r.frame.p i) (r.frame.p j)
    rw [r.frame.orthIdem.orth i j hij, map_zero, smul_zero] at h
    change e i * e j + e j * e i = 0 at h
    have hn : e i * e j = -(e j * e i) := eq_neg_of_add_eq_zero_left h
    have hc : e i * e j = e j * e i := calc
      e i * e j = (e i * e i) * e j := congrArg (· * e j) (hidem i).symm
      _ = e i * (e i * e j) := mul_assoc _ _ _
      _ = e i * -(e j * e i) := congrArg (e i * ·) hn
      _ = -(e i * e j) * e i := by simp only [mul_neg, neg_mul, mul_assoc]
      _ = e j * e i := by rw [hn, neg_neg, mul_assoc, hidem]
    have hz : (2 : ℝ) • (e i * e j) = 0 := by simpa only [two_smul, hc] using h
    exact (smul_eq_zero_iff_right (by norm_num : (2 : ℝ) ≠ 0)).mp hz
  have hmul (v w : Fin r.n → ℂ) :
      (∑ i, v i • e i) * (∑ i, w i • e i) = ∑ i, (v i * w i) • e i := by
    rw [Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mul_sum, Finset.sum_eq_single i]
    · rw [smul_mul_assoc, mul_smul_comm, smul_smul, hidem]
    · intro j _ hji
      rw [smul_mul_assoc, mul_smul_comm, horth i j (Ne.symm hji), smul_zero, smul_zero]
    · simp
  let z (i : Fin r.n) : ℂ :=
    (Real.sqrt (r.eigenvalue i) * Real.cos (t * Real.log (r.eigenvalue i)) : ℝ) +
      Complex.I * (Real.sqrt (r.eigenvalue i) * Real.sin (t * Real.log (r.eigenvalue i)) : ℝ)
  have hmap (v : Fin r.n → ℝ) :
      M.map (∑ i, v i • r.frame.p i) = ∑ i, (v i : ℂ) • e i := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ => map_smul M.map _ _
  have hcfc (f : ℝ → ℝ) : M.map (cfc f a) = ∑ i, (f (r.eigenvalue i) : ℂ) • e i :=
    hmap (fun i => f (r.eigenvalue i))
  have hfactor : twistFactor M t a = ∑ i, z i • e i := by
    simp only [twistFactor, hcfc, Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib,
      z, add_smul]
  have hstar : (twistFactor M t a).conjTranspose = ∑ i, star (z i) • e i := by
    simp only [hfactor, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, hHerm]
  have hz (i : Fin r.n) : z i * star (z i) = (r.eigenvalue i : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj]
    congr 1
    simp only [z, mul_comm Complex.I, Complex.normSq_add_mul_I]
    rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one, Real.sq_sqrt (hnonneg i)]
  have ha' : M.map a = ∑ i, (r.eigenvalue i : ℂ) • e i :=
    (congrArg M.map r.equation).trans (hmap r.eigenvalue)
  unfold FactorModulus
  rw [hstar, hfactor, hmul, hmul, ha']
  simp only [hz, mul_comm (star (z _)) (z _), and_self]

-- lem:twist-sufficiency
theorem factor_commutes {n : ℕ} (M : ComplexModel J n) (t : ℝ) (a : J)
    (ha : IsEffect a) (x : Matrix (Fin n) (Fin n) ℂ) (h : Commute x (M.map a)) :
    Commute x (twistFactor M t a) ∧ Commute x (twistFactor M t a).conjTranspose := by
  classical
  let R := resolve a
  let p (i : Fin R.n) := M.map (R.frame.p i)
  -- Use the nonnegative square roots of the eigenvalues as spectral parameters.
  have hsos : IsSoS (jmulₗ J) a := by
    obtain ⟨b, hb⟩ := ha.1
    exact (isSoS_iff_exists_sq (jmulₗ_comm (J := J)) jmulₗ_jordan
      jmulₗ_formallyReal jmulₗ_inner_assoc (1 : J) jmulₗ_one_mul a).2 ⟨b, hb.symm⟩
  have hnonneg (i : Fin R.n) : 0 ≤ R.eigenvalue i :=
    nonneg_coeff_of_isSoS (jmulₗ_comm (J := J)) jmulₗ_jordan jmulₗ_inner_assoc
      R.frame.orthIdem.idem R.frame.orthIdem.orth R.equation hsos (R.frame.primitive i).ne_zero
  let r (i : Fin R.n) := Real.sqrt (R.eigenvalue i)
  have hr (i : Fin R.n) : r i ^ 2 = R.eigenvalue i := Real.sq_sqrt (hnonneg i)
  let C (f : ℝ → ℝ) : J := ∑ i, f (r i) • R.frame.p i
  let B (f : ℝ → ℝ) := M.map (C f)
  have hA : B (fun s => s ^ 2) = M.map a := by
    change M.map (∑ i, r i ^ 2 • R.frame.p i) = M.map a
    simp only [hr, ← R.equation]
  have hjprod (b c : J) : M.map b * M.map c + M.map c * M.map b =
      (2 : ℝ) • M.map (b * c) := by
    rw [M.product]
    change _ = (2 : ℝ) • ((1 / 2 : ℝ) • (M.map b * M.map c + M.map c * M.map b))
    rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
  have htwo : (2 : ℝ) ≠ 0 := by norm_num
  have hidem (i : Fin R.n) : p i * p i = p i := by
    apply (smul_right_inj htwo).mp
    simpa only [two_smul, R.frame.orthIdem.idem i] using hjprod (R.frame.p i) (R.frame.p i)
  -- Each frame projection sees the corresponding scalar on either side of B f.
  have heigen (f : ℝ → ℝ) (i : Fin R.n) :
      B f * p i = f (r i) • p i ∧ p i * B f = f (r i) • p i := by
    have hJ : C f * R.frame.p i = f (r i) • R.frame.p i := by
      change (∑ j, f (r j) • R.frame.p j) * R.frame.p i = _
      rw [Finset.sum_mul, Finset.sum_eq_single i]
      · rw [smul_mul_assoc, R.frame.orthIdem.idem i]
      · intro j _ hji
        rw [smul_mul_assoc, R.frame.orthIdem.orth j i hji, smul_zero]
      · simp
    have he : B f * p i + p i * B f = (2 : ℝ) • (f (r i) • p i) := by
      calc
        _ = (2 : ℝ) • M.map (C f * R.frame.p i) := hjprod _ _
        _ = _ := by rw [hJ, map_smul]
    have hl := congrArg (p i * ·) he
    have hr := congrArg (· * p i) he
    simp only [mul_add, Matrix.mul_smul, ← mul_assoc, hidem i] at hl
    simp only [add_mul, Matrix.smul_mul, mul_assoc (B f), hidem i] at hr
    have hc : B f * p i = p i * B f :=
      add_right_cancel (hr.trans (hl.symm.trans (add_comm _ _)))
    rw [← hc, ← two_smul ℝ] at he
    have hv := (smul_right_inj htwo).mp he
    exact ⟨hv, hc.symm.trans hv⟩
  have htotal : (∑ i, p i) = 1 := by
    calc
      _ = M.map (∑ i, R.frame.p i) := (map_sum M.map _ _).symm
      _ = _ := by
        rw [R.frame.complete]
        ext i j
        simpa only [Matrix.one_apply] using M.unit i j
  have hdecomp (y : Matrix (Fin n) (Fin n) ℂ) : y = ∑ i, ∑ j, p i * y * p j := by
    calc
      y = ((∑ i, p i) * y) * (∑ j, p j) := by rw [htotal, one_mul, mul_one]
      _ = _ := by
        rw [Finset.sum_mul, Finset.sum_mul]
        simp only [Finset.mul_sum]
  have hL (f : ℝ → ℝ) (i j : Fin R.n) :
      p i * (x * B f) * p j = f (r j) • (p i * x * p j) := by
    simp only [mul_assoc, (heigen f j).1, Matrix.mul_smul]
  have hR (f : ℝ → ℝ) (i j : Fin R.n) :
      p i * (B f * x) * p j = f (r i) • (p i * x * p j) := by
    simp only [← mul_assoc, (heigen f i).2, Matrix.smul_mul]
  have hcomm (f : ℝ → ℝ) : Commute x (B f) := by
    change x * B f = B f * x
    rw [hdecomp (x * B f), hdecomp (B f * x)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hL, hR]
    -- A nonzero block can only connect equal eigenvalues.
    by_cases hz : p i * x * p j = 0
    · simp only [hz, smul_zero]
    · have hSq : x * B (fun s => s ^ 2) = B (fun s => s ^ 2) * x := by rw [hA, h.eq]
      have hblock := congrArg (fun y => p i * y * p j) hSq
      simp only [hL, hR, smul_left_inj hz] at hblock
      have heq : r j = r i := (sq_eq_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mp hblock
      rw [heq]
  have hweighted (f : ℝ → ℝ) :
      Commute x (M.map (SequentialRules.cfc (fun s => Real.sqrt s * f s) a)) := by
    have hf := hcomm (fun s => s * f (s ^ 2))
    change Commute x (M.map (∑ i, (r i * f (r i ^ 2)) • R.frame.p i)) at hf
    change Commute x (M.map (∑ i, (r i * f (R.eigenvalue i)) • R.frame.p i))
    simpa only [hr] using hf
  have hcos := hweighted (fun s => Real.cos (t * Real.log s))
  have hsin := hweighted (fun s => Real.sin (t * Real.log s))
  have hHerm (b : J) : (M.map b).conjTranspose = M.map b := by
    ext i j
    exact (M.range (M.map b)).1 ⟨b, rfl⟩ i j
  unfold twistFactor
  constructor
  · exact hcos.add_right (hsin.smul_right Complex.I)
  · rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hHerm, hHerm]
    exact hcos.add_right (hsin.smul_right (star Complex.I))

-- lem:twist-sufficiency
theorem factor_multiplication {n : ℕ} (M : ComplexModel J n) (t : ℝ) (a b : J)
    (ha : IsEffect a) (hb : IsEffect b) (h : Commute (M.map a) (M.map b)) :
    twistFactor M t (a * b) = twistFactor M t a * twistFactor M t b := by
  obtain ⟨m, F, u, v, hu, hv, rfl, rfl⟩ :=
    SequentialRules.Split.Helpers.Core.factor_multiplication_common_frame M a b ha hb h
  exact SequentialRules.Split.Helpers.Core.factor_multiplication_diagonal M t F u v hu hv

-- lem:twist-sufficiency
theorem twisted_zero_reverse {n : ℕ} (M : ComplexModel J n) (t : ℝ) (a b : J)
    (ha : IsEffect a) (hb : IsEffect b) (hFa : FactorModulus M t a)
    (hFb : FactorModulus M t b) (h : twisted M t a b = 0) :
    twisted M t b a = 0 := by
    let A : Matrix (Fin n) (Fin n) ℂ := M.map a
    let B : Matrix (Fin n) (Fin n) ℂ := M.map b
    let X := twistFactor M t a
    let Y := twistFactor M t b
    have map_pos (x : J) (hx : IsEffect x) : (M.map x).PosSemidef := by
      obtain ⟨z, hz⟩ := hx.1
      have hzH : (M.map z).IsHermitian := by
        ext i j
        exact (M.range (M.map z)).1 ⟨z, rfl⟩ i j
      have hmul : M.map (z * z) = M.map z * M.map z := by
        rw [M.product]
        ext i j
        simp [rawMatMul, Matrix.mul_apply]
        ring
      rw [← hz, hmul]
      simpa [hzH.eq] using
        (Matrix.PosSemidef.one.conjTranspose_mul_mul_same (M.map z))
    have hAps : A.PosSemidef := by
      simpa [A] using map_pos a ha
    have hBps : B.PosSemidef := by
      simpa [B] using map_pos b hb
    have hFA : X * X.conjTranspose = A ∧ X.conjTranspose * X = A := hFa
    have hFB : Y * Y.conjTranspose = B ∧ Y.conjTranspose * Y = B := hFb
    have hsand : X * B * X.conjTranspose = 0 := by
      rw [← map_twisted M t a b]
      simp [h]
    have hABA : A * B * A = 0 := by
      calc
        A * B * A = X.conjTranspose * (X * B * X.conjTranspose) * X := by
          rw [← hFA.2]
          simp [Matrix.mul_assoc]
        _ = 0 := by simp [hsand]
    have hBA : B * A = 0 := by
      ext i j
      have hq (v : Fin n → ℂ) :
          dotProduct (star (Matrix.mulVec A v))
            (Matrix.mulVec B (Matrix.mulVec A v)) = 0 := by
        calc
          dotProduct (star (Matrix.mulVec A v))
              (Matrix.mulVec B (Matrix.mulVec A v)) =
              dotProduct (star v) (Matrix.mulVec (A.conjTranspose * B * A) v) := by
                rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec,
                  Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec,
                  ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
                simp [Matrix.mul_assoc]
          _ = 0 := by
                rw [hAps.1.eq, hABA]
                simp
      have hzero := hBps.dotProduct_mulVec_zero_iff.mp (hq (Pi.single j 1))
      have hprod : Matrix.mulVec (B * A) (Pi.single j 1) = 0 := by
        rw [← Matrix.mulVec_mulVec]
        exact hzero
      have hij := congrFun hprod i
      simpa [Matrix.mulVec_single_one, Matrix.col_apply] using hij
    have norm_id (v : Fin n → ℂ) :
        dotProduct (star (Matrix.mulVec Y v)) (Matrix.mulVec Y v) =
          dotProduct (star v) (Matrix.mulVec (Y.conjTranspose * Y) v) := by
        symm
        conv_lhs =>
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
            Matrix.vecMul_conjTranspose, star_star]
    have hYAvec (v : Fin n → ℂ) : Matrix.mulVec Y (Matrix.mulVec A v) = 0 := by
      apply dotProduct_star_self_eq_zero.mp
      calc
        dotProduct (star (Matrix.mulVec Y (Matrix.mulVec A v)))
            (Matrix.mulVec Y (Matrix.mulVec A v)) =
            dotProduct (star (Matrix.mulVec A v))
              (Matrix.mulVec (Y.conjTranspose * Y) (Matrix.mulVec A v)) := norm_id _
        _ = dotProduct (star (Matrix.mulVec A v))
              (Matrix.mulVec B (Matrix.mulVec A v)) := by rw [hFB.2]
        _ = 0 := by
              rw [Matrix.mulVec_mulVec, hBA]
              simp
    have hYA : Y * A = 0 := by
      ext i j
      have hprod : Matrix.mulVec (Y * A) (Pi.single j 1) = 0 := by
        rw [← Matrix.mulVec_mulVec]
        exact hYAvec (Pi.single j 1)
      have hv := congrFun hprod i
      simpa [Matrix.mulVec_single_one, Matrix.col_apply] using hv
    have hreverse : Y * A * Y.conjTranspose = 0 := by
      rw [hYA]
      simp
    apply M.injective
    have : M.map (twisted M t b a) = 0 := by
      rw [map_twisted]
      simpa [A, Y] using hreverse
    simpa using this

-- lem:twist-sufficiency
theorem twisted_commutes {n : ℕ} (M : ComplexModel J n) (t : ℝ) (a b : J)
    (ha : IsEffect a) (hb : IsEffect b) (hFa : FactorModulus M t a)
    (hFb : FactorModulus M t b) (h : Compatible (twisted M t) a b) :
    Commute (M.map a) (M.map b) := by
  have map_pos (x : J) (hx : Positive x) : (M.map x).PosSemidef := by
    obtain ⟨s, rfl⟩ := hx
    have hs : (M.map s).IsHermitian := Matrix.IsHermitian.ext ((M.range _).mp ⟨s, rfl⟩)
    rw [M.product]
    change ((1 / 2 : ℝ) • (M.map s * M.map s + M.map s * M.map s)).PosSemidef
    rw [← two_smul ℝ, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
    simpa only [hs.eq] using Matrix.posSemidef_self_mul_conjTranspose (M.map s)
  let A := M.map a
  let B := M.map b
  let X := twistFactor M t a
  let Y := twistFactor M t b
  have hX : X * X.conjTranspose = A := hFa.1
  have hX' : X.conjTranspose * X = A := hFa.2
  have hY : Y * Y.conjTranspose = B := hFb.1
  have hY' : Y.conjTranspose * Y = B := hFb.2
  have posA : A.PosSemidef := map_pos a ha.1
  have posB : B.PosSemidef := map_pos b hb.1
  have hA : A.conjTranspose = A := posA.isHermitian.eq
  have hSand : X * B * X.conjTranspose = Y * A * Y.conjTranspose := by
    have he : twisted M t a b = twisted M t b a := h
    simpa only [map_twisted] using congrArg (fun z : J => M.map z) he
  have hXAX : X.conjTranspose * A * X = A * A := calc
    _ = (X.conjTranspose * X) * (X.conjTranspose * X) := by
      rw [← hX]
      simp only [mul_assoc]
    _ = _ := by rw [hX']
  -- Use cyclicity to compute the mixed term in the squared norm of A * Y - Y * A.
  have htrace : ((Y * A) * (Y.conjTranspose * A)).trace = (B * A * A).trace := calc
    _ = (X * B * X.conjTranspose * A).trace := by rw [← mul_assoc, ← hSand]
    _ = (B * (X.conjTranspose * A * X)).trace := by
      simpa only [mul_assoc] using Matrix.trace_mul_comm X (B * (X.conjTranspose * A))
    _ = _ := by rw [hXAX, mul_assoc]
  have hleft : ((A * Y) * (Y.conjTranspose * A)).trace = (B * A * A).trace := by
    rw [← mul_assoc (A * Y), mul_assoc A Y, hY, mul_assoc, Matrix.trace_mul_comm A]
  have hright : ((Y * A) * (A * Y.conjTranspose)).trace = (B * A * A).trace := by
    rw [← mul_assoc, Matrix.trace_mul_cycle, ← mul_assoc Y.conjTranspose, hY']
  have hcross : ((A * Y) * (A * Y.conjTranspose)).trace = (B * A * A).trace := by
    rw [mul_assoc, Matrix.trace_mul_comm A]
    simpa only [mul_assoc] using htrace
  have hAY : A * Y = Y * A := by
    apply sub_eq_zero.mp
    apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hA, sub_mul, mul_sub,
      Matrix.trace_sub, hleft, hright, hcross, htrace, sub_self]
  change Commute A B
  apply (posA.isHermitian.commute_iff posB.isHermitian).mpr
  rw [← hY, ← mul_assoc, hAY]
  exact (posA.mul_mul_conjTranspose_same Y).isHermitian

-- lem:twist-sufficiency
theorem twisted_continuous {n : ℕ} (M : ComplexModel J n) (t : ℝ)
    (b : J) (hb : IsEffect b) (a : J) (ha : IsEffect a)
    (ε : ℝ) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ a', IsEffect a' →
    ouNorm (a' - a) < δ →
    ouNorm (twisted M t a' b - twisted M t a b) < ε := by
  classical
  have htrace (x y : J) : inner ℝ (x * y) (1 : J) = inner ℝ x y := by
    rw [EuclideanJordanAlgebra.inner_assoc, EuclideanJordanAlgebra.mul_comm x 1,
      EuclideanJordanAlgebra.one_mul, real_inner_comm x y]
  have hframe_mul {k : ℕ} (F : JordanFrame J k) (u : Fin k → ℝ) (i : Fin k) :
      (∑ j, u j • F.p j) * F.p i = u i • F.p i := by
    rw [Finset.sum_mul, Finset.sum_eq_single i]
    · rw [smul_mul_assoc, F.orthIdem.idem i]
    · intro j _ hji
      rw [smul_mul_assoc, F.orthIdem.orth j i hji, smul_zero]
    · simp
  have heigen (x : J) (hx : IsEffect x) (i : Fin (resolve x).n) :
      (resolve x).eigenvalue i ∈ Set.Icc (0 : ℝ) 1 := by
    let R := resolve x
    let p := R.frame.p i
    have hp : Positive p := ⟨p, R.frame.orthIdem.idem i⟩
    have hp1 : inner ℝ p (1 : J) = ‖p‖ ^ 2 := by
      simpa only [show p * p = p from R.frame.orthIdem.idem i, real_inner_self_eq_norm_sq]
        using htrace p p
    have hp0 : 0 < inner ℝ p (1 : J) := by
      rw [hp1]
      exact pow_pos (norm_pos_iff.mpr (R.frame.primitive i).ne_zero) _
    have he : inner ℝ x p = R.eigenvalue i * inner ℝ p (1 : J) := by
      have hxp : x * p = R.eigenvalue i • p :=
        (congrArg (fun z : J => z * p) R.equation).trans (hframe_mul R.frame R.eigenvalue i)
      rw [← htrace, hxp, real_inner_smul_left]
    have hlow := (square_cone_selfdual x).mp hx.1 p hp
    have hhigh := (square_cone_selfdual (1 - x)).mp hx.2 p hp
    rw [he] at hlow
    rw [inner_sub_left, real_inner_comm p 1, he, ← one_sub_mul] at hhigh
    exact ⟨nonneg_of_mul_nonneg_left hlow hp0,
      sub_nonneg.mp (nonneg_of_mul_nonneg_left hhigh hp0)⟩
  have hself {k : ℕ} (F : JordanFrame J k) (u : Fin k → ℝ) :
      ‖(∑ i, u i • F.p i)‖ ^ 2 = inner ℝ (∑ i, (u i) ^ 2 • F.p i) (1 : J) := by
    rw [← real_inner_self_eq_norm_sq, ← htrace, Finset.mul_sum]
    simp_rw [mul_smul_comm, hframe_mul, smul_smul, ← pow_two]
  have hcross {k l : ℕ} (F : JordanFrame J k) (G : JordanFrame J l)
      (u : Fin k → ℝ) (v : Fin l → ℝ) :
      inner ℝ (∑ i, u i • F.p i) (∑ j, v j • G.p j) =
        ∑ i, ∑ j, (u i * v j) * inner ℝ (F.p i) (G.p j) := by
    simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, mul_assoc]
  have hdiff {k l : ℕ} (F : JordanFrame J k) (G : JordanFrame J l)
      (u : Fin k → ℝ) (v : Fin l → ℝ) :
      ‖(∑ i, u i • F.p i) - (∑ j, v j • G.p j)‖ ^ 2 =
        ∑ i, ∑ j, (u i - v j) ^ 2 * inner ℝ (F.p i) (G.p j) := by
    have hu := hcross F G (fun i => (u i) ^ 2) (fun _ => 1)
    simp only [one_smul, G.complete, mul_one] at hu
    have hv := hcross F G (fun _ => 1) (fun j => (v j) ^ 2)
    simp only [one_smul, F.complete, one_mul] at hv
    rw [norm_sub_sq_real, hself F, hself G, real_inner_comm (1 : J) (∑ j, (v j) ^ 2 • G.p j),
      hu, hv, hcross]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have htotal {k l : ℕ} (F : JordanFrame J k) (G : JordanFrame J l) :
      (∑ i, ∑ j, inner ℝ (F.p i) (G.p j)) = ‖(1 : J)‖ ^ 2 := by
    calc
      _ = inner ℝ (∑ i, F.p i) (∑ j, G.p j) := by simp_rw [sum_inner, inner_sum]
      _ = _ := by rw [F.complete, G.complete, real_inner_self_eq_norm_sq]
  -- Compare two spectral sums using the nonnegative overlaps of their frames.
  have hcfc (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1)) :
      ContinuousOn (SequentialRules.cfc f : J → J) {x | IsEffect x} := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by norm_num))
    have huc := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hf)
    rw [Metric.continuousOn_iff]
    intro x hx e he
    have hsmall (D : ℝ) (hD : 0 ≤ D) :
        0 < e / 2 / (D + 1) ∧ e / 2 / (D + 1) * D < e / 2 := by
      have hD' : 0 < D + 1 := by positivity
      have he' : 0 < e / 2 / (D + 1) := by positivity
      refine ⟨he', ?_⟩
      calc
        _ < e / 2 / (D + 1) * (D + 1) := mul_lt_mul_of_pos_left (lt_add_one _) he'
        _ = _ := div_mul_cancel₀ _ hD'.ne'
    let r := e / 2 / (‖(1 : J)‖ + 1)
    have ⟨hr, hrU⟩ : 0 < r ∧ r * ‖(1 : J)‖ < e / 2 := hsmall _ (norm_nonneg _)
    obtain ⟨d, hd, hclose⟩ := huc r hr
    let K := 2 * C / d
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have hslope (u v : ℝ) (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) :
        (f u - f v) ^ 2 ≤ r ^ 2 + K ^ 2 * (u - v) ^ 2 := by
      by_cases huv : dist u v < d
      · have ht : (f u - f v) ^ 2 < r ^ 2 := by
          rw [sq_lt_sq, abs_of_pos hr]
          simpa only [Real.dist_eq] using hclose u hu v hv huv
        exact ht.le.trans (le_add_of_nonneg_right (by positivity))
      · have ht : |f u - f v| ≤ K * |u - v| := by
          calc
            _ ≤ ‖f u‖ + ‖f v‖ := by simpa only [Real.norm_eq_abs] using norm_sub_le (f u) (f v)
            _ ≤ 2 * C := by linarith [hC u hu, hC v hv]
            _ = K * d := (div_mul_cancel₀ _ hd.ne').symm
            _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [Real.dist_eq] using le_of_not_gt huv) hK
        calc
          _ = |f u - f v| ^ 2 := (sq_abs _).symm
          _ ≤ (K * |u - v|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ht _
          _ = K ^ 2 * (u - v) ^ 2 := by rw [mul_pow, sq_abs]
          _ ≤ _ := le_add_of_nonneg_left (sq_nonneg _)
    refine ⟨e / 2 / (K + 1), (hsmall K hK).1, ?_⟩
    intro y hy hxy
    rw [dist_eq_norm] at hxy ⊢
    have hKb : K * ‖y - x‖ < e / 2 :=
      (mul_le_mul_of_nonneg_left hxy.le hK).trans_lt (by
        rw [mul_comm K]
        exact (hsmall K hK).2)
    have hcontrol :
        ‖SequentialRules.cfc f y - SequentialRules.cfc f x‖ ^ 2 ≤
          r ^ 2 * ‖(1 : J)‖ ^ 2 + K ^ 2 * ‖y - x‖ ^ 2 := by
      let F := (resolve y).frame
      let G := (resolve x).frame
      let u := (resolve y).eigenvalue
      let v := (resolve x).eigenvalue
      have hin := (congrArg₂ (fun p q : J => ‖p - q‖ ^ 2)
        (resolve y).equation (resolve x).equation).trans (hdiff F G u v)
      change ‖(∑ i, f (u i) • F.p i) - (∑ j, f (v j) • G.p j)‖ ^ 2 ≤ _
      rw [hdiff, hin, ← htotal F G, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← mul_assoc, ← add_mul]
      exact mul_le_mul_of_nonneg_right (hslope _ _ (heigen y hy i) (heigen x hx j))
        ((square_cone_selfdual (F.p i)).mp ⟨_, F.orthIdem.idem i⟩ _ ⟨_, G.orthIdem.idem j⟩)
    apply (sq_lt_sq₀ (norm_nonneg _) he.le).mp
    calc
      _ ≤ _ := hcontrol
      _ = (r * ‖(1 : J)‖) ^ 2 + (K * ‖y - x‖) ^ 2 := by simp only [mul_pow]
      _ ≤ (e / 2) ^ 2 + (e / 2) ^ 2 := add_le_add
        (pow_le_pow_left₀ (by positivity) hrU.le _) (pow_le_pow_left₀ (by positivity) hKb.le _)
      _ < e ^ 2 := by nlinarith [mul_pos he he]
  -- The square-root factor makes the scalar oscillation vanish at zero.
  have hscalar (g : ℝ → ℝ) (hg : Continuous g) (hg1 : ∀ u, |g u| ≤ 1) :
      Continuous (fun x : ℝ => Real.sqrt x * g (t * Real.log x)) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = 0
    · subst x
      rw [ContinuousAt, Real.sqrt_zero, zero_mul]
      refine squeeze_zero_norm (a := Real.sqrt) (fun y => ?_) ?_
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg y)]
        exact mul_le_of_le_one_right (Real.sqrt_nonneg y) (hg1 _)
      · simpa only [Real.sqrt_zero] using Real.continuous_sqrt.tendsto (0 : ℝ)
    · exact Real.continuous_sqrt.continuousAt.mul
        (hg.continuousAt.comp (continuousAt_const.mul (Real.continuousAt_log hx)))
  let s : Set J := {x | IsEffect x}
  have hem := LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr M.injective)
  have hcm := hem.continuous
  have hfac : ContinuousOn (fun x => twistFactor M t x) s := by
    unfold twistFactor
    exact (hcm.comp_continuousOn (hcfc _
      (hscalar Real.cos Real.continuous_cos Real.abs_cos_le_one).continuousOn)).add
        ((hcm.comp_continuousOn (hcfc _
          (hscalar Real.sin Real.continuous_sin Real.abs_sin_le_one).continuousOn)).const_smul Complex.I)
  -- Positivity of b lets us write the sandwich as a Gram product.
  obtain ⟨c, hc⟩ := hb.1
  have hcc : M.map b = M.map c * M.map c := by
    rw [← hc, M.product]
    change (1 / 2 : ℝ) • (M.map c * M.map c + M.map c * M.map c) = _
    rw [← two_smul ℝ, smul_smul]
    norm_num
  have hstar : (M.map c).conjTranspose = M.map c := by
    ext i j
    exact (M.range (M.map c)).mp ⟨c, rfl⟩ i j
  have hgram (x : J) : M.map (twisted M t x b) =
      (twistFactor M t x * M.map c) * (twistFactor M t x * M.map c).conjTranspose := by
    rw [map_twisted, hcc, Matrix.conjTranspose_mul, hstar]
    simp only [mul_assoc]
  have hmap : ContinuousOn (fun x => M.map (twisted M t x b)) s := by
    simp only [hgram]
    have h := hfac.mul (continuousOn_const (c := M.map c))
    exact h.mul h.star
  -- A counterexample at each radius would contradict sequential norm equivalence.
  by_contra! h
  have hfailed (k : ℕ) : ∃ y : J, IsEffect y ∧ ouNorm (y - a) < 1 / ((k : ℝ) + 1) ∧
      ε ≤ ouNorm (twisted M t y b - twisted M t a b) := h _ (by positivity)
  choose u hue hu hbad using hfailed
  have hnonneg (x : J) : 0 ≤ ouNorm x := Real.sInf_nonneg fun _ hr => hr.1
  have hut := (order_norm_topology u a).mp
    (squeeze_zero (fun k => hnonneg (u k - a)) (fun k => (hu k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  have huwithin : Filter.Tendsto u Filter.atTop (nhdsWithin a s) :=
    tendsto_nhdsWithin_iff.mpr ⟨hut, Filter.Eventually.of_forall hue⟩
  have ht : Filter.Tendsto (fun k => twisted M t (u k) b) Filter.atTop (nhds (twisted M t a b)) :=
    hem.tendsto_nhds_iff.mpr ((hmap a ha).tendsto.comp huwithin)
  have hout := (order_norm_topology _ _).mpr ht
  obtain ⟨N, hN⟩ := (hout.eventually (gt_mem_nhds hε)).exists
  exact (not_lt_of_ge (hbad N)) hN

-- lem:twist-sufficiency
theorem twist_sufficiency {n : ℕ} (M : ComplexModel J n) (hn : 2 ≤ n) (t : ℝ) : ∃ P : SequentialProduct J, Twist M t P.sp := by
  classical
  have hunit : M.map (1 : J) = 1 := by
    ext i j
    simpa [Matrix.one_apply] using M.unit i j
  have hclosed (a b : J) (ha : IsEffect a) (hb : IsEffect b) :
      IsEffect (twisted M t a b) := by
    obtain ⟨_, hau⟩ := (complex_effect_iff M a).1 ha
    obtain ⟨hbp, hbu⟩ := (complex_effect_iff M b).1 hb
    let F := twistFactor M t a
    have hF := (factor_modulus M t a ha).1
    change F * F.conjTranspose = M.map a at hF
    apply (complex_effect_iff M _).2
    rw [map_twisted]
    change (F * M.map b * F.conjTranspose).PosSemidef ∧
      (1 - F * M.map b * F.conjTranspose).PosSemidef
    refine ⟨hbp.mul_mul_conjTranspose_same F, ?_⟩
    have hsub : 1 - F * M.map b * F.conjTranspose =
        (1 - M.map a) + F * (1 - M.map b) * F.conjTranspose := by
      rw [← hF]
      noncomm_ring
    rw [hsub]
    exact hau.add (hbu.mul_mul_conjTranspose_same F)
  have hcomm (a b : J) (ha : IsEffect a) (hb : IsEffect b)
      (h : Commute (M.map a) (M.map b)) :
      M.map (twisted M t a b) = M.map a * M.map b := by
    rw [map_twisted]
    have hc := (factor_commutes M t a ha _ h.symm).2
    calc
      _ = twistFactor M t a * (M.map b * (twistFactor M t a).conjTranspose) := by
        rw [mul_assoc]
      _ = _ := by rw [hc.eq, ← mul_assoc, (factor_modulus M t a ha).1]
  have hcompat (a b : J) (ha : IsEffect a) (hb : IsEffect b) :
      Compatible (twisted M t) a b ↔ Commute (M.map a) (M.map b) := by
    refine ⟨twisted_commutes M t a b ha hb (factor_modulus M t a ha)
      (factor_modulus M t b hb), fun h => M.injective ?_⟩
    rw [hcomm a b ha hb h, hcomm b a hb ha h.symm, h.eq]
  refine ⟨{
    sp := twisted M t
    closed := hclosed
    S1 := ?_
    S2 := twisted_continuous M t
    S3 := ?_
    S4 := fun a b ha hb hab => twisted_zero_reverse M t a b ha hb
      (factor_modulus M t a ha) (factor_modulus M t b hb) hab
    S5 := ?_
    S6_compl := ?_
    S6_sum := ?_
    S7 := ?_ }, fun a b _ _ => map_twisted M t a b⟩
  · intro a b c _ _ _ _
    apply M.injective
    rw [map_add M.map, map_twisted, map_add M.map, mul_add, add_mul,
      map_twisted, map_twisted]
  · intro a ha
    have he : IsEffect (1 : J) := (complex_effect_iff M 1).2 (by
      rw [hunit, sub_self]
      exact ⟨Matrix.PosSemidef.one, Matrix.PosSemidef.zero⟩)
    apply M.injective
    have h : Commute (M.map (1 : J)) (M.map a) := by rw [hunit]; exact Commute.one_left _
    rw [hcomm 1 a he ha h, hunit, one_mul]
  · intro a b c ha hb _ hab
    have h := (hcompat a b ha hb).1 hab
    have hab' : twisted M t a b = a * b := M.injective (by
      rw [hcomm a b ha hb h, M.product]
      change M.map a * M.map b =
        (1/2 : ℝ) • (M.map a * M.map b + M.map b * M.map a)
      rw [← h.eq]
      module)
    apply M.injective
    rw [map_twisted, map_twisted, hab', map_twisted, factor_multiplication M t a b ha hb h,
      Matrix.conjTranspose_mul]
    noncomm_ring
  · intro a b ha hb hab
    have hc : IsEffect (1 - b) := ⟨hb.2, by simpa [Below] using hb.1⟩
    apply (hcompat a _ ha hc).2
    rw [map_sub, hunit]
    exact (Commute.one_right _).sub_right ((hcompat a b ha hb).1 hab)
  · intro a b c ha hb hc hbc hab hac
    apply (hcompat a _ ha hbc).2
    rw [map_add]
    exact ((hcompat a b ha hb).1 hab).add_right ((hcompat a c ha hc).1 hac)
  · intro a b c ha hb hc hab hac
    apply (hcompat a _ ha (hclosed b c hb hc)).2
    obtain ⟨h₁, h₂⟩ := factor_commutes M t b hb _ ((hcompat a b ha hb).1 hab)
    rw [map_twisted]
    exact (h₁.mul_right ((hcompat a c ha hc).1 hac)).mul_right h₂

end SequentialRules.ProofSupply
