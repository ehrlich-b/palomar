module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import SequentialRules.Split.Foundation.SquareRoots
public import SequentialRules.Split.Steps.RankOne
public import SequentialRules.Split.Steps.luders_assoc_1
public import SequentialRules.Split.Steps.luders_assoc_2
public import SequentialRules.Split.Steps.luders_assoc_3
public import SequentialRules.Split.Steps.luders_continuous_2
public import SequentialRules.Split.Helpers.luders_compatible_iff_pairing
public import SequentialRules.Split.Helpers.luders_compatible_iff_peirce
public import SequentialRules.Split.Helpers.luders_continuous_order_norm
public import SequentialRules.Split.Steps.singular_luders_1
public import SequentialRules.Split.Steps.singular_luders_2
public import SequentialRules.Split.Steps.singular_luders_3

@[expose] public section


noncomputable section
open EuclideanJordan
namespace SequentialRules.ProofSupply

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

-- prop:singular
theorem singular_luders (P : SequentialProduct J) (h : ∀ a b, IsEffect a → StrictPositive a → IsEffect b → P.sp a b = luders a b) : Rigid P := by
  intro a b ha hb
  obtain ⟨x, hx, hlim⟩ := singular_luders_1 a ha
  have hproduct := singular_luders_2 P b hb a ha x (fun i => (hx i).1) hlim
  have hluders := singular_luders_3 b a x (fun i => (hx i).1.1) ha.1 hlim
  have hterms : (fun i => P.sp (x i) b) = fun i => luders (x i) b :=
    funext fun i => h (x i) b (hx i).1 (hx i).2 hb
  rw [← hterms] at hluders
  exact tendsto_nhds_unique hproduct hluders

-- mthm:omnibus
theorem rank_one (P : SequentialProduct J) (M : RealModel J 1) : Rigid P := by
  apply SequentialRules.Split.Steps.rank_one <;> assumption

-- mthm:omnibus
theorem luders_closed (a b : J) (ha : IsEffect a) (hb : IsEffect b) :
    IsEffect (luders a b) := by
  classical
  have hunit (x : J) : x * 1 = x :=
    (mul_comm x 1).trans (EuclideanJordanAlgebra.one_mul x)
  have hdiagSq {n : ℕ} (F : JordanFrame J n) (l : Fin n → ℝ) :
      (∑ i, l i • F.p i) * (∑ i, l i • F.p i) = ∑ i, (l i * l i) • F.p i := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [smul_mul_assoc, mul_smul_comm, smul_smul, F.orthIdem.idem i]
    · intro j _ hji
      rw [smul_mul_assoc, mul_smul_comm, F.orthIdem.orth i j (Ne.symm hji)]
      simp
    · simp
  have hs : sqrt a * sqrt a = a := by
    let R := resolve a
    let l := R.eigenvalue
    let F := R.frame
    have he : a = ∑ i, l i • F.p i := R.equation
    have hpos : IsSoS (jmulₗ J) a := by
      obtain ⟨y, hy⟩ := ha.1
      apply (isSoS_iff_exists_sq (jmulₗ_comm (J := J)) jmulₗ_jordan jmulₗ_formallyReal
        jmulₗ_inner_assoc (1 : J) jmulₗ_one_mul a).mpr
      exact ⟨y, hy.symm⟩
    calc
      sqrt a * sqrt a = ∑ i, (Real.sqrt (l i) * Real.sqrt (l i)) • F.p i :=
        hdiagSq F (fun i => Real.sqrt (l i))
      _ = ∑ i, l i • F.p i := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : F.p i = 0
        · simp [hi]
        · rw [Real.mul_self_sqrt (nonneg_coeff_of_isSoS (jmulₗ_comm (J := J))
            jmulₗ_jordan jmulₗ_inner_assoc F.orthIdem.idem F.orthIdem.orth he hpos hi)]
      _ = a := he.symm
  -- It suffices to show that Q sends each primitive idempotent to a square.
  have hatom {n : ℕ} (F : JordanFrame J n) (i : Fin n) (x : J) :
      Positive (Q x (F.p i)) := by
    let p := F.p i
    change Positive (Q x p)
    have hp : p * p = p := F.orthIdem.idem i
    have hspan (u : J) (hu : p * u = u) : ∃ t : ℝ, t • p = u := by
      apply Submodule.mem_span_singleton.mp
      change u ∈ Submodule.span ℝ {F.p i}
      rw [← frameBlockRaw_self_eq_span]
      exact mem_frameBlockRaw_diag.mpr hu
    obtain ⟨z, v, e, hx, hz, hv, he⟩ := peirce_decomposition p hp x
    simp only [Peirce, Set.mem_ofPred_eq, zero_smul, one_smul] at hz hv he
    obtain ⟨t, rfl⟩ := hspan e he
    have hzeroComm (u : J) : p * (z * u) = z * (p * u) :=
      opCommute_eigen_one_zero hp hp hz u
    have hvComm (u : J) : p * ((v * v) * u) = (v * v) * (p * u) := by
      have hpsq : (p + v) * (p + v) = p + v + v * v := by
        simp only [add_mul, mul_add, hp, mul_comm v p, hv]
        module
      have h := EuclideanJordanAlgebra.jordan (p + v) u
      rw [hpsq] at h
      simp only [mul_add, add_mul] at h
      linear_combination (norm := module) h - EuclideanJordanAlgebra.jordan v u
    have hvv : p * (p * (v * v)) = p * (v * v) := by
      simpa only [mul_comm p (v * v), hp] using hvComm p
    obtain ⟨r, hr⟩ := hspan (p * (v * v)) hvv
    let w := v * v - r • p
    have hw : p * w = 0 := by
      dsimp [w]
      rw [mul_sub, mul_smul_comm, hp, ← hr, sub_self]
    have hv2 : v * v = r • p + w := by
      dsimp [w]
      abel
    have hv3 : v * (v * v) = r • v := by
      have h := EuclideanJordanAlgebra.jordan v p
      simp only [mul_comm (v * v) p, ← hr, mul_smul_comm, mul_comm v p, hv,
        smul_smul, mul_comm (v * v) v] at h
      linear_combination (norm := module) -(2 : ℝ) • h
    have hvw : v * w = (r / 2) • v := by
      dsimp [w]
      rw [mul_sub, hv3, mul_smul_comm, mul_comm v p, hv]
      module
    have hww : w * w = r • w := by
      have h := EuclideanJordanAlgebra.jordan v v
      rw [mul_comm (v * v) v, hv3, mul_smul_comm] at h
      simp only [hv2, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, hw,
        mul_comm w p, hp, smul_zero, add_zero, zero_add] at h
      linear_combination (norm := module) -h
    have hzv : p * (z * v) = (1 / 2 : ℝ) • (z * v) := by
      rw [hzeroComm, hv, mul_smul_comm]
    have hzz : p * (z * z) = 0 := by rw [hzeroComm, hz, mul_zero]
    have hq : Q x p = (t * t) • p + t • v + w := by
      rw [hx, Q, mul_comm (_ * _) p]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_comm z p,
        mul_comm v p, mul_comm v z, hp, hv, hz, hzv, hzz, hv2, hw, smul_zero, zero_add, add_zero]
      module
    have hq2 : Q x p * Q x p = (t * t + r) • Q x p := by
      rw [hq]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hp, hv, hw, hv2,
        mul_comm v p, mul_comm w p, mul_comm w v, hvw, hww, smul_zero, add_zero, zero_add]
      module
    by_cases hqx : Q x p = 0
    · rw [hqx]
      exact ⟨0, zero_mul _⟩
    · have htrpos : 0 ≤ inner ℝ (Q x p) (1 : J) := by
        have hpx := (square_cone_selfdual p).mp ⟨p, hp⟩ (x * x) ⟨x, rfl⟩
        rw [Q, inner_sub_left, real_inner_smul_left,
          EuclideanJordanAlgebra.inner_assoc x (x * p) 1, hunit,
          EuclideanJordanAlgebra.inner_assoc x p x,
          EuclideanJordanAlgebra.inner_assoc (x * x) p 1, hunit]
        linarith only [hpx]
      have hcoef : 0 < t * t + r := by
        refine pos_of_mul_pos_left ?_ htrpos
        rw [← real_inner_smul_left, ← hq2, EuclideanJordanAlgebra.inner_assoc, hunit]
        exact real_inner_self_pos.mpr hqx
      refine ⟨Real.sqrt ((t * t + r)⁻¹) • Q x p, ?_⟩
      rw [smul_mul_assoc, mul_smul_comm, hq2, smul_smul, smul_smul,
        Real.mul_self_sqrt (inv_nonneg.mpr hcoef.le), inv_mul_cancel₀ hcoef.ne', one_smul]
  have hQ (x y : J) (hy : Positive y) : Positive (Q x y) := by
    obtain ⟨v, rfl⟩ := hy
    obtain ⟨n, F, l, he⟩ := primitive_spectral_frame v
    have hev : v * v = ∑ i, (l i * l i) • F.p i :=
      (congrArg (fun u : J => u * u) he).trans (hdiagSq F l)
    have hlin : Q x (∑ i, (l i * l i) • F.p i) = ∑ i, (l i * l i) • Q x (F.p i) := by
      simp only [Q, Finset.mul_sum, mul_smul_comm, Finset.smul_sum, Finset.sum_sub_distrib,
        smul_sub, smul_smul, mul_comm (2 : ℝ)]
    apply (square_cone_selfdual _).mpr
    intro z hz
    rw [hev, hlin, sum_inner]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [real_inner_smul_left]
    exact mul_nonneg (mul_self_nonneg _) ((square_cone_selfdual _).mp (hatom F i x) z hz)
  have hu : Q (sqrt a) 1 = a := by
    rw [Q, hunit, hunit, two_smul, add_sub_cancel_right, hs]
  refine ⟨hQ _ _ hb.1, ?_⟩
  change Positive ((1 : J) - Q (sqrt a) b)
  -- The complement is the sum of 1 - a and the image of 1 - b.
  have hdiff : (1 : J) - Q (sqrt a) b = (1 - a) + Q (sqrt a) (1 - b) := by
    have hsub : Q (sqrt a) (1 - b) = Q (sqrt a) 1 - Q (sqrt a) b := by
      simp only [Q, mul_sub, smul_sub]
      abel
    rw [hsub, hu]
    abel
  rw [hdiff]
  apply (square_cone_selfdual _).mpr
  intro z hz
  rw [inner_add_left]
  exact add_nonneg ((square_cone_selfdual _).mp ha.2 _ hz)
    ((square_cone_selfdual _).mp (hQ _ _ hb.2) _ hz)

-- ax:S1
theorem luders_add (a b c : J) : luders a (b + c) = luders a b + luders a c := by
  unfold luders Q; simp only [mul_add, smul_add]; abel

-- mthm:omnibus
theorem luders_continuous (b : J) (hb : IsEffect b) (a : J) (ha : IsEffect a)
    (ε : ℝ) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ a', IsEffect a' →
    ouNorm (a' - a) < δ → ouNorm (luders a' b - luders a b) < ε := by
  have hroot : ContinuousOn (sqrt : J → J) {x | IsEffect x} :=
    SequentialRules.Split.sqrt_continuous.mono (fun _ hx => hx.1)
  exact SequentialRules.Split.Helpers.Core.luders_continuous_order_norm
    (fun x => luders x b) a ha
    ((SequentialRules.Split.Steps.Core.luders_continuous_2 b).comp_continuousOn hroot) ε hε

-- ax:S3
theorem luders_unit (a : J) (ha : IsEffect a) : luders 1 a = a := by
  let R := resolve (1 : J)
  have heig (i : Fin R.n) : R.eigenvalue i = 1 := by
    have hp0 : R.frame.p i ≠ 0 := R.frame.primitive i |>.ne_zero
    have hmul : R.frame.p i = R.eigenvalue i • R.frame.p i := by
      calc
        R.frame.p i = (1 : J) * R.frame.p i := by
          symm
          exact EuclideanJordanAlgebra.one_mul _
        _ = (∑ k, R.eigenvalue k • R.frame.p k) * R.frame.p i :=
          congrArg (fun x : J => x * R.frame.p i) R.equation
        _ = R.eigenvalue i • R.frame.p i := by
          rw [Finset.sum_mul, Finset.sum_eq_single i]
          · rw [smul_mul_assoc, R.frame.orthIdem.idem i]
          · intro j hj hji
            rw [smul_mul_assoc, R.frame.orthIdem.orth j i hji, smul_zero]
          · intro hi
            exact (hi (Finset.mem_univ i)).elim
    have hz : (R.eigenvalue i - 1) • R.frame.p i = 0 := by
      rw [sub_smul, one_smul]
      exact sub_eq_zero.mpr hmul.symm
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hp0)
  have hsqrt : sqrt (1 : J) = 1 := by
    change (∑ i : Fin R.n, Real.sqrt (R.eigenvalue i) • R.frame.p i) = 1
    simpa only [heig, Real.sqrt_one, one_smul] using R.frame.complete
  obtain ⟨x, hx⟩ := ha.1
  rw [luders, hsqrt, ← hx]
  simp [Q, EuclideanJordanAlgebra.one_mul, two_smul]

-- ax:S4
theorem luders_zero_reverse (a b : J) (ha : IsEffect a) (hb : IsEffect b)
    (h : luders a b = 0) : luders b a = 0 := by
  classical
  -- Compute the square root's square in its defining spectral frame.
  have spectral_nonneg (x : J) (hx : Positive x) (i : Fin (resolve x).n) :
      0 ≤ (resolve x).eigenvalue i := by
    let r := resolve x
    have hi : r.frame.p i ≠ 0 := (r.frame.primitive i).2.1
    apply nonneg_coeff_of_inner_nonneg jmulₗ_inner_assoc r.frame.orthIdem.idem
      r.frame.orthIdem.orth r.equation hi
    rw [real_inner_comm]
    exact (square_cone_selfdual x).mp hx _ ⟨_, r.frame.orthIdem.idem i⟩
  have hsquare (x : J) (hx : Positive x) : sqrt x * sqrt x = x := by
    let r := resolve x
    change (∑ i, Real.sqrt (r.eigenvalue i) • r.frame.p i) *
      (∑ i, Real.sqrt (r.eigenvalue i) • r.frame.p i) = x
    conv_rhs => rw [r.equation]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [mul_smul_comm, smul_mul_assoc, r.frame.orthIdem.idem i, smul_smul,
        ← pow_two, Real.sq_sqrt (spectral_nonneg x hx i)]
    · intro j _ hji
      simp [mul_smul_comm, smul_mul_assoc, r.frame.orthIdem.orth i j hji.symm]
  -- Pairing the zero Lüders product with the unit gives orthogonality.
  have htr (x y : J) : inner ℝ (x * y) (1 : J) = inner ℝ x y := by
    rw [EuclideanJordanAlgebra.inner_assoc, EuclideanJordanAlgebra.mul_one', real_inner_comm]
  have hz : inner ℝ a b = 0 := by
    have ht := congrArg (fun y : J => inner ℝ y (1 : J)) h
    simp only [luders, Q, inner_zero_left, inner_sub_left, real_inner_smul_left, htr,
      ← EuclideanJordanAlgebra.inner_assoc, hsquare a ha.1] at ht
    linarith only [ht]
  -- A square orthogonal to an idempotent belongs to its Peirce zero space.
  have annihilate {p x : J} (hp : p * p = p) (hx : Positive x)
      (hpx : inner ℝ x p = 0) : p * x = 0 := by
    obtain ⟨y, rfl⟩ := hx
    let z := p * y
    have hy : inner ℝ z y = 0 := by
      change inner ℝ (p * y) y = 0
      rwa [EuclideanJordanAlgebra.inner_assoc', real_inner_comm]
    have hcross : inner ℝ (p * z) y = inner ℝ z z :=
      EuclideanJordanAlgebra.inner_assoc p z y
    have hn (t : ℝ) : 0 ≤ 0 * (t * t) + (2 * inner ℝ z z) * t + inner ℝ (p * z) z := by
      have ht : 0 ≤ inner ℝ (p * (t • y + z)) (t • y + z) :=
        inner_mul_self_nonneg_of_idem (jmulₗ_comm (J := J)) jmulₗ_jordan
          jmulₗ_inner_assoc hp _
      simp only [mul_add, mul_smul_comm, show p * y = z from rfl,
        inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hy, hcross, mul_zero, zero_add] at ht
      linarith only [ht]
    have hd : (2 * inner ℝ z z) ^ 2 ≤ 0 := by
      simpa only [discrim, mul_zero, zero_mul, sub_zero] using discrim_le_zero hn
    have hzz : inner ℝ z z = 0 := by linarith only [(sq_nonpos_iff _).mp hd]
    have hpy : p * y = 0 := inner_self_eq_zero.mp hzz
    exact eigen_zero_mul_zero hp hpy hpy
  -- Only the nonzero spectral coefficients of b can contribute to the reverse product.
  let r := resolve b
  have hn (i : Fin r.n) : 0 ≤ inner ℝ a (r.frame.p i) :=
    (square_cone_selfdual a).mp ha.1 _ ⟨_, r.frame.orthIdem.idem i⟩
  have hs : (∑ i, r.eigenvalue i * inner ℝ a (r.frame.p i)) = 0 := by
    simpa only [r.equation, inner_sum, real_inner_smul_right] using hz
  have hterm (i : Fin r.n) : r.eigenvalue i * inner ℝ a (r.frame.p i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (spectral_nonneg b hb.1 j) (hn j))).mp
      hs i (Finset.mem_univ i)
  have sum_mul_zero (f : ℝ → ℝ) (hf : f 0 = 0) :
      (∑ i, f (r.eigenvalue i) • r.frame.p i) * a = 0 := by
    rw [Finset.sum_mul]
    apply Finset.sum_eq_zero
    intro i _
    rcases mul_eq_zero.mp (hterm i) with hi | hi
    · simp [hi, hf]
    · rw [smul_mul_assoc, annihilate (r.frame.orthIdem.idem i) ha.1 hi, smul_zero]
  have hba : b * a = 0 := by
    rw [r.equation]
    exact sum_mul_zero id rfl
  have hsa : sqrt b * a = 0 := sum_mul_zero Real.sqrt Real.sqrt_zero
  simp [luders, Q, hsquare b hb.1, hba, hsa]

-- ax:S5
theorem luders_assoc (a b c : J) (ha : IsEffect a) (hb : IsEffect b)
    (hc : IsEffect c) (h : Commute (jmulₗ J a) (jmulₗ J b)) :
    luders a (luders b c) = luders (luders a b) c := by
  obtain ⟨n, F, hda, hdb⟩ := SequentialRules.Split.Steps.Core.luders_assoc_1 a b h
  change Q (sqrt a) (Q (sqrt b) c) = Q (sqrt (luders a b)) c
  rw [SequentialRules.Split.Steps.Core.luders_assoc_2 F a b ha.1 hda hdb]
  exact SequentialRules.Split.Steps.Core.luders_assoc_3 F a b c ha.1 hb.1 hda hdb

-- ax:S6
theorem luders_compatible_iff (a b : J) (ha : IsEffect a) (hb : IsEffect b) :
    Compatible luders a b ↔ Commute (jmulₗ J a) (jmulₗ J b) := by
  constructor
  · intro h
    exact SequentialRules.Split.Helpers.Core.luders_compatible_iff_peirce a b hb
      (SequentialRules.Split.Helpers.Core.luders_compatible_iff_pairing a b ha hb h)
  · intro h
    obtain ⟨n, F, hda, hdb⟩ := SequentialRules.Split.Steps.Core.luders_assoc_1 a b h
    change luders a b = luders b a
    rw [SequentialRules.Split.Steps.Core.luders_assoc_2 F a b ha.1 hda hdb,
      SequentialRules.Split.Steps.Core.luders_assoc_2 F b a hb.1 hdb hda]
    exact EuclideanJordanAlgebra.mul_comm a b

-- ax:S6
theorem luders_compatible_compl (a b : J) (h : Commute (jmulₗ J a) (jmulₗ J b)) :
    Commute (jmulₗ J a) (jmulₗ J (1 - b)) := by
  have hs : jmulₗ J (1 - b) = (1 : J →ₗ[ℝ] J) - jmulₗ J b := by
    let B := Module.finBasis ℝ J
    have hcoord (i : Fin (Module.finrank ℝ J)) :
        (jmulₗ J (1 - b)) (B i) = ((1 : J →ₗ[ℝ] J) - jmulₗ J b) (B i) := by
      simp; exact EuclideanJordanAlgebra.one_mul (B i)
    ext x
    calc
      (jmulₗ J (1 - b)) x = (jmulₗ J (1 - b)) (∑ i, B.repr x i • B i) :=
        congrArg (jmulₗ J (1 - b)) (B.sum_repr x).symm
      _ = ((1 : J →ₗ[ℝ] J) - jmulₗ J b) (∑ i, B.repr x i • B i) := by
        simp only [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul, map_smul, hcoord i]
      _ = ((1 : J →ₗ[ℝ] J) - jmulₗ J b) x :=
        congrArg ((1 : J →ₗ[ℝ] J) - jmulₗ J b) (B.sum_repr x)
  rw [hs]
  exact (Commute.one_right (jmulₗ J a)).sub_right h

-- ax:S7
theorem luders_compatible_product (a b c : J) (ha : IsEffect a) (hb : IsEffect b)
    (hc : IsEffect c) (hab : Commute (jmulₗ J a) (jmulₗ J b))
    (hac : Commute (jmulₗ J a) (jmulₗ J c)) :
    Commute (jmulₗ J a) (jmulₗ J (luders b c)) := by
  classical
  have comm_iff (x y : J) : Commute (jmulₗ J x) (jmulₗ J y) ↔
      ∀ z : J, x * (y * z) = y * (x * z) := by
    refine ⟨fun h z => LinearMap.congr_fun h.eq z, fun h => LinearMap.ext h⟩
  -- Polarize the Jordan identity to obtain the derivation law for commutators.
  have polar (x y z w : J) :
      x * ((y * z) * w) + y * ((z * x) * w) + z * ((x * y) * w) =
        (y * z) * (x * w) + (z * x) * (y * w) + (x * y) * (z * w) := by
    have h₀ := EuclideanJordanAlgebra.jordan (x + y + z) w
    have h₁ := EuclideanJordanAlgebra.jordan (x + y) w
    have h₂ := EuclideanJordanAlgebra.jordan (x + z) w
    have h₃ := EuclideanJordanAlgebra.jordan (y + z) w
    have hx := EuclideanJordanAlgebra.jordan x w
    have hy := EuclideanJordanAlgebra.jordan y w
    have hz := EuclideanJordanAlgebra.jordan z w
    simp only [add_mul, mul_add, mul_comm] at h₀ h₁ h₂ h₃ hx hy hz ⊢
    linear_combination (norm := module) (1 / 2 : ℝ) • (h₀ - h₁ - h₂ - h₃ + hx + hy + hz)
  let D (x y : J) : J →ₗ[ℝ] J := jmulₗ J x * jmulₗ J y - jmulₗ J y * jmulₗ J x
  have D_apply (x y z : J) : D x y z = x * (y * z) - y * (x * z) := rfl
  have D_der (x y u v : J) : D x y (u * v) = D x y u * v + u * D x y v := by
    have h₁ := polar x u v y
    have h₂ := polar y u v x
    simp only [D_apply, mul_sub, mul_comm] at h₁ h₂ ⊢
    linear_combination (norm := abel) h₁ - h₂
  -- If the commutator fixes x, it commutes with L_x. On any eigenspace
  -- of L_x, its image is then both in that eigenspace and orthogonal to it.
  have commute_of_assoc (x y : J) (hxy : x * (x * y) = (x * x) * y) :
      Commute (jmulₗ J x) (jmulₗ J y) := by
    have hx : D x y x = 0 := by
      rw [D_apply, mul_comm y x, mul_comm y (x * x), hxy, sub_self]
    have hD (z : J) : D x y (x * z) = x * D x y z := by
      rw [D_der, hx, zero_mul, zero_add]
    have hsym : (jmulₗ J x).IsSymmetric := EuclideanJordanAlgebra.inner_assoc x
    let E := hsym.eigenvectorBasis (n := Module.finrank ℝ J) rfl
    suffices hzero : D x y = 0 by exact sub_eq_zero.mp hzero
    apply E.toBasis.ext
    intro i
    let v : J := E i
    let k : ℝ := hsym.eigenvalues (n := Module.finrank ℝ J) rfl i
    change D x y v = 0
    have hv : x * v = k • v := hsym.apply_eigenvectorBasis rfl i
    have hdv : x * D x y v = k • D x y v := by
      rw [← hD, hv, map_smul]
    have he : D x y v = x * (y * v) - k • (y * v) := by
      rw [D_apply, hv, mul_smul_comm]
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    calc
      inner ℝ (D x y v) (D x y v) =
          inner ℝ (D x y v) (x * (y * v) - k • (y * v)) :=
        congrArg (inner ℝ (D x y v)) he
      _ = 0 := by
        rw [inner_sub_right, ← EuclideanJordanAlgebra.inner_assoc, hdv,
          real_inner_smul_left, real_inner_smul_right, sub_self]
  have assoc_of_commute (x y : J) (h : Commute (jmulₗ J x) (jmulₗ J y)) :
      x * (x * y) = (x * x) * y := by
    have h' := (comm_iff x y).mp h x
    rwa [mul_comm y x, mul_comm y (x * x)] at h'
  have commute_sq (x y : J) (h : Commute (jmulₗ J x) (jmulₗ J y)) :
      Commute (jmulₗ J (x * x)) (jmulₗ J y) := by
    have h' := commute_of_assoc x (x * y) (by
      rw [← EuclideanJordanAlgebra.jordan, assoc_of_commute x y h])
    apply (comm_iff _ _).mpr
    intro z
    have hp := polar x x y z
    rw [mul_comm y x, (comm_iff _ _).mp h' z] at hp
    exact (add_left_cancel hp).symm
  have commute_mul (x y z : J) (hy : Commute (jmulₗ J x) (jmulₗ J y))
      (hz : Commute (jmulₗ J x) (jmulₗ J z)) :
      Commute (jmulₗ J x) (jmulₗ J (y * z)) := by
    apply commute_of_assoc
    rw [(comm_iff x y).mp hy z, (comm_iff x y).mp hy (x * z), assoc_of_commute x z hz]
    exact ((comm_iff _ _).mp (commute_sq x y hy) z).symm
  -- For an effect x, its spectral square root squares to x and dominates x.
  have root_spec (x : J) (hx : IsEffect x) :
      sqrt x * sqrt x = x ∧ Positive (sqrt x - x) := by
    let R := resolve x
    let d (r : Fin R.n → ℝ) : J := ∑ i, r i • R.frame.p i
    have hd (r : Fin R.n → ℝ) (i : Fin R.n) :
        d r * R.frame.p i = r i • R.frame.p i := by
      have hp (j : Fin R.n) : R.frame.p j * R.frame.p i =
          if j = i then R.frame.p i else 0 := by
        split_ifs with h
        · subst j; exact R.frame.orthIdem.idem i
        · exact R.frame.orthIdem.orth j i h
      simp [d, Finset.sum_mul, smul_mul_assoc, hp, smul_ite]
    have dsq (r : Fin R.n → ℝ) : d r * d r = d (fun i => r i * r i) := by
      change d r * (∑ i, r i • R.frame.p i) = ∑ i, (r i * r i) • R.frame.p i
      simp only [Finset.mul_sum, mul_smul_comm, hd, smul_smul]
    have hcoef (w : J) (hw : Positive w) (r : Fin R.n → ℝ) (he : w = d r)
        (i : Fin R.n) : 0 ≤ r i := by
      apply nonneg_coeff_of_inner_nonneg jmulₗ_inner_assoc R.frame.orthIdem.idem
        R.frame.orthIdem.orth he (R.frame.primitive i).ne_zero
      rw [real_inner_comm]
      exact (square_cone_selfdual w).mp hw _ ⟨_, R.frame.orthIdem.idem i⟩
    have hlo (i : Fin R.n) : 0 ≤ R.eigenvalue i := hcoef x hx.1 _ R.equation i
    have hcompl : 1 - x = d (fun i => 1 - R.eigenvalue i) := by
      simp only [d, sub_smul, one_smul, Finset.sum_sub_distrib, R.frame.complete, ← R.equation]
    have hhi (i : Fin R.n) : R.eigenvalue i ≤ 1 :=
      sub_nonneg.mp (hcoef (1 - x) hx.2 _ hcompl i)
    let r (i : Fin R.n) := Real.sqrt (R.eigenvalue i)
    refine ⟨?_, ⟨d (fun i => Real.sqrt (r i - R.eigenvalue i)), ?_⟩⟩
    · change d r * d r = x
      rw [dsq, show (fun i => r i * r i) = R.eigenvalue by
        funext i; exact Real.mul_self_sqrt (hlo i)]
      exact R.equation.symm
    · rw [dsq]
      have h (i : Fin R.n) : 0 ≤ r i - R.eigenvalue i :=
        sub_nonneg.mpr (Real.le_sqrt_self_iff.mpr (hhi i))
      simp only [Real.mul_self_sqrt (h _)]
      change (∑ i, (r i - R.eigenvalue i) • R.frame.p i) = d r - x
      simp only [sub_smul, Finset.sum_sub_distrib, d, ← R.equation]
  have inner_nonneg (x : J) (hx : Positive x) (z : J) : 0 ≤ inner ℝ (x * z) z := by
    rw [EuclideanJordanAlgebra.inner_assoc']
    exact (square_cone_selfdual x).mp hx _ ⟨z, rfl⟩
  have mul_eq_zero_of_inner (x z : J) (hx : Positive x)
      (hz : inner ℝ (x * z) z = 0) : x * z = 0 := by
    let w := x * z
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    change inner ℝ w w = 0
    by_contra hn
    let t := -(inner ℝ (x * w) w + 1) / (2 * inner ℝ w w)
    have h := inner_nonneg x hx (t • z + w)
    simp only [mul_add, mul_smul_comm, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, hz, mul_zero, zero_add,
      EuclideanJordanAlgebra.inner_assoc x w z] at h
    change 0 ≤ t * inner ℝ w w + (t * inner ℝ w w + inner ℝ (x * w) w) at h
    have ht : t * (2 * inner ℝ w w) = -(inner ℝ (x * w) w + 1) :=
      div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hn)
    linarith only [h, ht]
  -- Lift commutation of effects to their spectral square roots.
  have commute_root (x y : J) (hx : IsEffect x) (h : Commute (jmulₗ J x) (jmulₗ J y)) :
      Commute (jmulₗ J (sqrt x)) (jmulₗ J y) := by
    obtain ⟨hs, hp⟩ := root_spec x hx
    let s := sqrt x
    change s * s = x at hs
    have hj (u : J) : s * (x * u) = x * (s * u) := by
      rw [← hs]
      exact EuclideanJordanAlgebra.jordan s u
    have hd : D s y x = 0 := by
      rw [D_apply, mul_comm y x, hj, mul_comm s y, (comm_iff x y).mp h s, mul_comm x s,
        sub_self]
    let z := D s y s
    have hz : s * z = 0 := by
      have he := D_der s y s s
      change D s y (s * s) = z * s + s * z at he
      rw [hs, hd, mul_comm z s] at he
      linear_combination (norm := module) (-(1 / 2 : ℝ)) • he
    have hxz : x * z = 0 := by
      apply mul_eq_zero_of_inner x z hx.1
      have h' := inner_nonneg (s - x) hp z
      simp only [sub_mul, hz, zero_sub, inner_neg_left] at h'
      exact le_antisymm (neg_nonneg.mp h') (inner_nonneg x hx.1 z)
    have he : z = s * (s * y) - x * y := by
      change D s y s = _
      rw [D_apply, mul_comm y s, hs, mul_comm y x]
    have hz' : z = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      calc
        inner ℝ z z = inner ℝ (s * (s * y) - x * y) z :=
          congrArg (fun u : J => inner ℝ u z) he
        _ = 0 := by
          rw [inner_sub_left, EuclideanJordanAlgebra.inner_assoc s,
            EuclideanJordanAlgebra.inner_assoc x, hz, hxz, inner_zero_right, inner_zero_right, sub_self]
    apply commute_of_assoc
    rw [hs, ← sub_eq_zero, ← he]
    exact hz'
  have commute_roots (x y : J) (hx : IsEffect x) (hy : IsEffect y)
      (h : Commute (jmulₗ J x) (jmulₗ J y)) :
      Commute (jmulₗ J (sqrt x)) (jmulₗ J (sqrt y)) :=
    (commute_root y (sqrt x) hy (commute_root x y hx h).symm).symm
  let u := sqrt a
  let S : Submodule ℝ J := LinearMap.ker (jmulₗ J u * jmulₗ J u - jmulₗ J (u * u))
  have hS (x : J) : x ∈ S ↔ Commute (jmulₗ J u) (jmulₗ J x) := by
    change u * (u * x) - (u * u) * x = 0 ↔ _
    rw [sub_eq_zero]
    exact ⟨commute_of_assoc u x, assoc_of_commute u x⟩
  have hSmul {x y : J} (hx : x ∈ S) (hy : y ∈ S) : x * y ∈ S :=
    (hS _).mpr (commute_mul u x y ((hS _).mp hx) ((hS _).mp hy))
  have hsb := (hS (sqrt b)).mpr (commute_roots a b ha hb hab)
  have hsc := (hS (sqrt c)).mpr (commute_roots a c ha hc hac)
  have hq : Q (sqrt b) (sqrt c * sqrt c) ∈ S := by
    unfold Q
    exact S.sub_mem (S.smul_mem _ (hSmul hsb (hSmul hsb (hSmul hsc hsc))))
      (hSmul (hSmul hsb hsb) (hSmul hsc hsc))
  simpa only [(root_spec a ha).1, (root_spec c hc).1, luders, u] using
    commute_sq u _ ((hS _).mp hq)

-- mthm:omnibus
theorem luders_sufficiency : ∃ P : SequentialProduct J, Agrees P.sp luders := by
  refine ⟨{
    sp := luders
    closed := luders_closed
    S1 := fun a b c _ _ _ _ => luders_add a b c
    S2 := luders_continuous
    S3 := luders_unit
    S4 := luders_zero_reverse
    S5 := fun a b c ha hb hc hab =>
      luders_assoc a b c ha hb hc ((luders_compatible_iff a b ha hb).1 hab)
    S6_compl := ?_
    S6_sum := ?_
    S7 := ?_ }, fun _ _ _ _ => rfl⟩
  · intro a b ha hb hab
    have hc : IsEffect (1 - b) := ⟨hb.2, by simpa [Below] using hb.1⟩
    exact (luders_compatible_iff a _ ha hc).2
      (luders_compatible_compl a b ((luders_compatible_iff a b ha hb).1 hab))
  · intro a b c ha hb hc hbc hab hac
    apply (luders_compatible_iff a _ ha hbc).2
    rw [map_add]
    exact ((luders_compatible_iff a b ha hb).1 hab).add_right
      ((luders_compatible_iff a c ha hc).1 hac)
  · intro a b c ha hb hc hab hac
    exact (luders_compatible_iff a _ ha (luders_closed b c hb hc)).2
      (luders_compatible_product a b c ha hb hc
        ((luders_compatible_iff a b ha hb).1 hab)
        ((luders_compatible_iff a c ha hc).1 hac))

end SequentialRules.ProofSupply
