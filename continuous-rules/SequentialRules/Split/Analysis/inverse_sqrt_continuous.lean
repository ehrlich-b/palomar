module

public import SequentialRules.Split.Foundation.SquareRoots
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import EuclideanJordan.TraceForm


@[expose] public section

noncomputable section
open scoped BigOperators ComplexOrder
open EuclideanJordan

namespace SequentialRules.ProofSupply.inverse_sqrt_continuous_helpers

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]


/-- prop:theta(ii). Use a common spectral frame. If the
eigenvalue of a is λ>0, multiplication by Q(sqrt a) scales the corresponding
diagonal component by λ, taking 1/√λ to √λ. -/
theorem inverse_sqrt_diagonal_identity (a : J) (ha : StrictPositive a) :
    Q (sqrt a) (inverseSqrt a) = sqrt a := by
  classical
  let R := resolve a
  have hcoeff : ∀ i : Fin R.n, 0 < R.eigenvalue i := by
    obtain ⟨ε, hε, haε⟩ := ha
    have hsum : a - ε • (1 : J) =
        ∑ i, (R.eigenvalue i - ε) • R.frame.p i := by
      have hunit : (1 : J) = ∑ i, (1 : ℝ) • R.frame.p i := by
        simpa using R.frame.complete.symm
      calc
        a - ε • (1 : J) = (∑ i, R.eigenvalue i • R.frame.p i) - ε • (1 : J) :=
          congrArg (fun x : J => x - ε • (1 : J)) R.equation
        _ = (∑ i, R.eigenvalue i • R.frame.p i) -
            ε • (∑ i, (1 : ℝ) • R.frame.p i) := by rw [hunit]
        _ = ∑ i, (R.eigenvalue i • R.frame.p i - ε • R.frame.p i) := by
          rw [Finset.smul_sum]
          simp only [one_smul]
          rw [← Finset.sum_sub_distrib]
        _ = ∑ i, (R.eigenvalue i - ε) • R.frame.p i := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [← sub_smul]
    obtain ⟨y, hy⟩ := haε
    have hpos : IsSoS (jmulₗ J) (a - ε • (1 : J)) :=
      (isSoS_iff_exists_sq (jmulₗ_comm (J := J)) jmulₗ_jordan
        jmulₗ_formallyReal jmulₗ_inner_assoc (1 : J) jmulₗ_one_mul
        (a - ε • (1 : J))).mpr ⟨y, hy.symm⟩
    have hidem : ∀ i : Fin R.n, jmulₗ J (R.frame.p i) (R.frame.p i) = R.frame.p i :=
      R.frame.orthIdem.idem
    have horth : ∀ i j : Fin R.n, i ≠ j →
        jmulₗ J (R.frame.p i) (R.frame.p j) = 0 := R.frame.orthIdem.orth
    intro i
    have hnonneg := nonneg_coeff_of_isSoS (jmulₗ_comm (J := J)) jmulₗ_jordan
      jmulₗ_inner_assoc hidem horth hsum hpos (R.frame.primitive i).ne_zero
    exact lt_of_lt_of_le hε (sub_nonneg.mp hnonneg)
  have hsqrt : sqrt a = ∑ i, Real.sqrt (R.eigenvalue i) • R.frame.p i := by
    simp [sqrt, cfc, R]
  have hinv : inverseSqrt a =
      ∑ i, (Real.sqrt (R.eigenvalue i))⁻¹ • R.frame.p i := by
    simp [inverseSqrt, cfc, R]
  have hadd (x y z : J) : Q x (y + z) = Q x y + Q x z := by
    simp only [Q, mul_add, smul_add]
    abel
  have hsmul (x : J) (r : ℝ) (y : J) : Q x (r • y) = r • Q x y := by
    simp only [Q, mul_smul_comm, smul_sub]
    module
  have hsumQ (x : J) (c : Fin R.n → ℝ) :
      Q x (∑ i, c i • R.frame.p i) = ∑ i, c i • Q x (R.frame.p i) := by
    have hsum : ∀ s : Finset (Fin R.n),
        Q x (∑ i ∈ s, c i • R.frame.p i) =
          ∑ i ∈ s, c i • Q x (R.frame.p i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [Q]
      | @insert i s hi ih =>
          simp only [Finset.sum_insert hi]
          rw [hadd, hsmul, ih]
    simpa using hsum Finset.univ
  have hq (i : Fin R.n) :
      Q (sqrt a) (R.frame.p i) = (Real.sqrt (R.eigenvalue i))^2 • R.frame.p i := by
    rw [hsqrt]
    exact q_diagonal R.frame (fun j => Real.sqrt (R.eigenvalue j)) i
  calc
    Q (sqrt a) (inverseSqrt a) =
        ∑ i, (Real.sqrt (R.eigenvalue i))⁻¹ • Q (sqrt a) (R.frame.p i) := by
          rw [hinv]
          exact hsumQ (sqrt a) (fun i => (Real.sqrt (R.eigenvalue i))⁻¹)
    _ = ∑ i, Real.sqrt (R.eigenvalue i) • R.frame.p i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hq, smul_smul]
      congr 1
      have hp : 0 < Real.sqrt (R.eigenvalue i) := Real.sqrt_pos.2 (hcoeff i)
      field_simp
    _ = sqrt a := hsqrt.symm

/-- prop:theta(ii). The continuous quadratic operator Q, using the
normed vector space of bounded endomorphisms. -/
theorem continuous_quadratic_operators :
    ∃ F : J → (J →L[ℝ] J), Continuous F ∧ ∀ x y, F x y = Q x y := by
  let M : J →ₗ[ℝ] (J →L[ℝ] J) := {
    toFun := fun x => (jmulₗ J x).toContinuousLinearMap
    map_add' := by
      intro x y
      ext z
      simp
    map_smul' := by
      intro c x
      ext z
      simp
  }
  have hm : ∀ x y, M x y = x * y := by
    intro x y
    rfl
  have hM : Continuous (fun x : J => M x) := M.continuous_of_finiteDimensional
  have heval : Continuous (fun p : (J →L[ℝ] J) × J => p.1 p.2) :=
    IsBoundedBilinearMap.continuous
      (isBoundedBilinearMap_apply (𝕜 := ℝ))
  have hxx : Continuous (fun x : J => M x x) :=
    heval.comp (hM.prodMk continuous_id)
  have hcomp : Continuous
      (fun p : (J →L[ℝ] J) × (J →L[ℝ] J) => p.1.comp p.2) :=
    IsBoundedBilinearMap.continuous (isBoundedBilinearMap_comp (𝕜 := ℝ))
  have hcc : Continuous (fun x : J => (M x).comp (M x)) :=
    hcomp.comp (hM.prodMk hM)
  let F : J → (J →L[ℝ] J) := fun x =>
    (2 : ℝ) • (M x).comp (M x) - M (M x x)
  refine ⟨F, ?_, ?_⟩
  · change Continuous (fun x : J =>
      (2 : ℝ) • (M x).comp (M x) - M (M x x))
    have hs : Continuous (fun x : J => (2 : ℝ) • (M x).comp (M x)) :=
      (show Continuous (fun _ : J => (2 : ℝ)) from continuous_const).smul hcc
    exact hs.sub (hM.comp hxx)
  · intro x y
    simp [F, Q, hm]

/-- prop:theta(ii). Banach algebra inversion of the quadratic
operator is available on units. The two identities in q_order_inverse give
the two-sided inverse, which recovers the inverse square root by evaluation. -/
theorem inverse_quadratic_recovers (F : J → (J →L[ℝ] J))
    (hF : ∀ x y, F x y = Q x y) (a : J) (ha : StrictPositive a)
    (hdiag : Q (sqrt a) (inverseSqrt a) = sqrt a) :
    IsUnit (F (sqrt a)) ∧ (Ring.inverse (F (sqrt a))) (sqrt a) = inverseSqrt a := by
  let R := resolve a
  let G := R.frame
  let c : Fin R.n → ℝ := fun i => Real.sqrt (R.eigenvalue i)
  let d : Fin R.n → ℝ := fun i => (Real.sqrt (R.eigenvalue i))⁻¹
  have hsqrt : sqrt a = ∑ i, c i • G.p i := rfl
  have hinvsqrt : inverseSqrt a = ∑ i, d i • G.p i := rfl
  rcases ha with ⟨ε, hε, hbelow⟩
  change Positive (a - ε • (1 : J)) at hbelow
  have hexp : a - ε • (1 : J) = ∑ i, (R.eigenvalue i - ε) • G.p i := by
    calc
      a - ε • (1 : J) = (∑ i, R.eigenvalue i • G.p i) - ε • (1 : J) :=
        congrArg (fun z : J => z - ε • (1 : J)) R.equation
      _ = (∑ i, R.eigenvalue i • G.p i) - ε • (∑ i, G.p i) := by rw [← G.complete]
      _ = ∑ i, (R.eigenvalue i - ε) • G.p i := by
        rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        rw [sub_smul]
  have hsos : IsSoS (jmulₗ J) (a - ε • (1 : J)) := by
    have h := isSoS_iff_exists_sq (jmulₗ_comm (J := J)) jmulₗ_jordan
      jmulₗ_formallyReal jmulₗ_inner_assoc (1 : J) jmulₗ_one_mul
      (a - ε • (1 : J))
    rcases hbelow with ⟨z, hz⟩
    exact h.mpr ⟨z, hz.symm⟩
  have hidem : ∀ i, G.p i * G.p i = G.p i := G.orthIdem.idem
  have horth : ∀ i j, i ≠ j → G.p i * G.p j = 0 := G.orthIdem.orth
  have hcoeff (i : Fin R.n) : 0 ≤ R.eigenvalue i - ε :=
    nonneg_coeff_of_isSoS (jmulₗ_comm (J := J)) jmulₗ_jordan
      jmulₗ_inner_assoc hidem horth hexp hsos (G.primitive i).ne_zero
  have hposEig (i : Fin R.n) : 0 < R.eigenvalue i := by
    have := hcoeff i
    linarith
  have hroot (i : Fin R.n) : c i * d i = 1 := by
    have hp : 0 < Real.sqrt (R.eigenvalue i) := Real.sqrt_pos.2 (hposEig i)
    exact mul_inv_cancel₀ hp.ne'
  have hcoef2 (i : Fin R.n) : c i ^ 2 * d i ^ 2 = 1 := by
    dsimp [c, d]
    rw [← mul_pow, hroot, one_pow]
  have hcoefBlock (i j : Fin R.n) : (c i * c j) * (d i * d j) = 1 := by
    calc
      (c i * c j) * (d i * d j) = (c i * d i) * (c j * d j) := by ring
      _ = 1 := by rw [hroot i, hroot j, one_mul]
  have hqsqrtDiag (i : Fin R.n) :
      Q (sqrt a) (G.p i) = c i ^ 2 • G.p i := by
    rw [hsqrt]
    exact SequentialRules.q_diagonal G c i
  have hqinvsqrtDiag (i : Fin R.n) :
      Q (inverseSqrt a) (G.p i) = d i ^ 2 • G.p i := by
    rw [hinvsqrt]
    exact SequentialRules.q_diagonal G d i
  have hqsqrtBlock {i j : Fin R.n} (hij : i ≠ j) (x : J)
      (hx : x ∈ Block G i j) :
      Q (sqrt a) x = (c i * c j) • x := by
    rw [hsqrt]
    exact SequentialRules.q_block G c i j hij x hx
  have hqinvsqrtBlock {i j : Fin R.n} (hij : i ≠ j) (x : J)
      (hx : x ∈ Block G i j) :
      Q (inverseSqrt a) x = (d i * d j) • x := by
    rw [hinvsqrt]
    exact SequentialRules.q_block G d i j hij x hx
  have hleftDiag (i : Fin R.n) :
      F (sqrt a) (F (inverseSqrt a) (G.p i)) = G.p i := by
    calc
      F (sqrt a) (F (inverseSqrt a) (G.p i)) =
          Q (sqrt a) (F (inverseSqrt a) (G.p i)) := hF _ _
      _ = Q (sqrt a) (Q (inverseSqrt a) (G.p i)) := by rw [hF]
      _ = Q (sqrt a) (d i ^ 2 • G.p i) := by rw [hqinvsqrtDiag]
      _ = d i ^ 2 • Q (sqrt a) (G.p i) := by
        calc
          Q (sqrt a) (d i ^ 2 • G.p i) = F (sqrt a) (d i ^ 2 • G.p i) := (hF _ _).symm
          _ = d i ^ 2 • F (sqrt a) (G.p i) := map_smul _ _ _
          _ = d i ^ 2 • Q (sqrt a) (G.p i) := by rw [hF]
      _ = d i ^ 2 • (c i ^ 2 • G.p i) := by rw [hqsqrtDiag]
      _ = G.p i := by rw [smul_smul, mul_comm, hcoef2 i, one_smul]
  have hrightDiag (i : Fin R.n) :
      F (inverseSqrt a) (F (sqrt a) (G.p i)) = G.p i := by
    calc
      F (inverseSqrt a) (F (sqrt a) (G.p i)) =
          Q (inverseSqrt a) (F (sqrt a) (G.p i)) := hF _ _
      _ = Q (inverseSqrt a) (Q (sqrt a) (G.p i)) := by rw [hF]
      _ = Q (inverseSqrt a) (c i ^ 2 • G.p i) := by rw [hqsqrtDiag]
      _ = c i ^ 2 • Q (inverseSqrt a) (G.p i) := by
        calc
          Q (inverseSqrt a) (c i ^ 2 • G.p i) = F (inverseSqrt a) (c i ^ 2 • G.p i) := (hF _ _).symm
          _ = c i ^ 2 • F (inverseSqrt a) (G.p i) := map_smul _ _ _
          _ = c i ^ 2 • Q (inverseSqrt a) (G.p i) := by rw [hF]
      _ = c i ^ 2 • (d i ^ 2 • G.p i) := by rw [hqinvsqrtDiag]
      _ = G.p i := by rw [smul_smul, hcoef2 i, one_smul]
  have hleftBlock {i j : Fin R.n} (hij : i ≠ j) (x : J)
      (hx : x ∈ Block G i j) :
      F (sqrt a) (F (inverseSqrt a) x) = x := by
    calc
      F (sqrt a) (F (inverseSqrt a) x) = Q (sqrt a) (F (inverseSqrt a) x) := hF _ _
      _ = Q (sqrt a) (Q (inverseSqrt a) x) := by rw [hF]
      _ = Q (sqrt a) ((d i * d j) • x) := by rw [hqinvsqrtBlock hij x hx]
      _ = (d i * d j) • Q (sqrt a) x := by
        calc
          Q (sqrt a) ((d i * d j) • x) = F (sqrt a) ((d i * d j) • x) := (hF _ _).symm
          _ = (d i * d j) • F (sqrt a) x := map_smul _ _ _
          _ = (d i * d j) • Q (sqrt a) x := by rw [hF]
      _ = (d i * d j) • ((c i * c j) • x) := by rw [hqsqrtBlock hij x hx]
      _ = x := by
        rw [smul_smul,
          show (d i * d j) * (c i * c j) = (c i * c j) * (d i * d j) by ring,
          hcoefBlock i j, one_smul]
  have hrightBlock {i j : Fin R.n} (hij : i ≠ j) (x : J)
      (hx : x ∈ Block G i j) :
      F (inverseSqrt a) (F (sqrt a) x) = x := by
    calc
      F (inverseSqrt a) (F (sqrt a) x) = Q (inverseSqrt a) (F (sqrt a) x) := hF _ _
      _ = Q (inverseSqrt a) (Q (sqrt a) x) := by rw [hF]
      _ = Q (inverseSqrt a) ((c i * c j) • x) := by rw [hqsqrtBlock hij x hx]
      _ = (c i * c j) • Q (inverseSqrt a) x := by
        calc
          Q (inverseSqrt a) ((c i * c j) • x) = F (inverseSqrt a) ((c i * c j) • x) := (hF _ _).symm
          _ = (c i * c j) • F (inverseSqrt a) x := map_smul _ _ _
          _ = (c i * c j) • Q (inverseSqrt a) x := by rw [hF]
      _ = (c i * c j) • ((d i * d j) • x) := by rw [hqinvsqrtBlock hij x hx]
      _ = x := by rw [smul_smul, hcoefBlock i j, one_smul]
  have hleft (x : J) : F (sqrt a) (F (inverseSqrt a) x) = x := by
    have hspan := SequentialRules.frame_peirce_span G
    have hx : x ∈ Submodule.span ℝ
        ({y | ∃ i, y = G.p i} ∪ {y | ∃ i j, i ≠ j ∧ y ∈ Block G i j}) := by
      rw [hspan]
      exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨i, rfl⟩ | ⟨i, j, hij, hyblock⟩
      · exact hleftDiag i
      · exact hleftBlock hij y hyblock
    | zero => simp
    | add y z _ _ hy hz => simp only [map_add, hy, hz]
    | smul r y _ hy => simp only [map_smul, hy]
  have hright (x : J) : F (inverseSqrt a) (F (sqrt a) x) = x := by
    have hspan := SequentialRules.frame_peirce_span G
    have hx : x ∈ Submodule.span ℝ
        ({y | ∃ i, y = G.p i} ∪ {y | ∃ i j, i ≠ j ∧ y ∈ Block G i j}) := by
      rw [hspan]
      exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨i, rfl⟩ | ⟨i, j, hij, hyblock⟩
      · exact hrightDiag i
      · exact hrightBlock hij y hyblock
    | zero => simp
    | add y z _ _ hy hz => simp only [map_add, hy, hz]
    | smul r y _ hy => simp only [map_smul, hy]
  have hunit : IsUnit (F (sqrt a)) := by
    rw [isUnit_iff_exists]
    refine ⟨F (inverseSqrt a), ?_, ?_⟩
    · ext x
      change F (sqrt a) (F (inverseSqrt a) x) = x
      exact hleft x
    · ext x
      change F (inverseSqrt a) (F (sqrt a) x) = x
      exact hright x
  have hinv : Ring.inverse (F (sqrt a)) = F (inverseSqrt a) := by
    calc
      Ring.inverse (F (sqrt a)) = Ring.inverse (F (sqrt a)) * 1 := by rw [mul_one]
      _ = Ring.inverse (F (sqrt a)) * (F (sqrt a) * F (inverseSqrt a)) := by
        rw [show F (sqrt a) * F (inverseSqrt a) = 1 from by
          ext x
          change F (sqrt a) (F (inverseSqrt a) x) = x
          exact hleft x]
      _ = (Ring.inverse (F (sqrt a)) * F (sqrt a)) * F (inverseSqrt a) := by rw [mul_assoc]
      _ = F (inverseSqrt a) := by rw [Ring.inverse_mul_cancel _ hunit, one_mul]
  have hdiagF : F (sqrt a) (inverseSqrt a) = sqrt a := (hF _ _).trans hdiag
  refine ⟨hunit, ?_⟩
  rw [hinv]
  calc
    F (inverseSqrt a) (sqrt a) = F (inverseSqrt a) (F (sqrt a) (inverseSqrt a)) := by
      rw [hdiagF]
    _ = inverseSqrt a := hright (inverseSqrt a)

/-- prop:theta(ii). Evaluate the continuous inverse at sqrt a. -/
theorem inverse_sqrt_continuous : ContinuousOn (inverseSqrt : J → J) {a | StrictPositive a} := by
  obtain ⟨F, hcontinuous, hF⟩ := continuous_quadratic_operators (J := J)
  have hs : ContinuousOn (sqrt : J → J) {a | StrictPositive a} :=
    SequentialRules.Split.sqrt_continuous.mono (fun a ha => by
      obtain ⟨ε, hε, h⟩ := ha
      apply (square_cone_selfdual a).mpr
      intro b hb
      have hb1 := (square_cone_selfdual (1 : J)).mp
        (show Positive (1 : J) from ⟨1, EuclideanJordanAlgebra.one_mul _⟩) b hb
      have hba := (square_cone_selfdual (a - ε • (1 : J))).mp h b hb
      simp only [inner_sub_left, real_inner_smul_left] at hba
      linarith [mul_nonneg hε.le hb1])
  have hrec (a : J) (ha : StrictPositive a) :=
    inverse_quadratic_recovers F hF a ha (inverse_sqrt_diagonal_identity a ha)
  have hi : ContinuousOn (fun a : J => Ring.inverse (F (sqrt a))) {a | StrictPositive a} := by
    intro a ha
    obtain ⟨u, hu⟩ := (hrec a ha).1
    have hc := NormedRing.inverse_continuousAt u
    rw [hu] at hc
    have hF' : ContinuousWithinAt (fun x : J => F (sqrt x)) {x | StrictPositive x} a :=
      (hcontinuous.continuousAt (x := sqrt a)).comp_continuousWithinAt (hs a ha)
    exact hc.comp_continuousWithinAt (f := fun x : J => F (sqrt x)) hF'
  exact (hi.clm_apply hs).congr (fun a ha => (hrec a ha).2.symm)


end SequentialRules.ProofSupply.inverse_sqrt_continuous_helpers
