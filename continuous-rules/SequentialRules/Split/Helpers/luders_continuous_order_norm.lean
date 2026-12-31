module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import SequentialRules.PhysicsDefinitions

@[expose] public section


noncomputable section
open scoped BigOperators
open EuclideanJordan
namespace SequentialRules.Split.Helpers.Core

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

theorem luders_continuous_order_norm (f : J → J) (a : J) (ha : IsEffect a)
    (hf : ContinuousOn f {x | IsEffect x}) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a', IsEffect a' → ouNorm (a' - a) < δ → ouNorm (f a' - f a) < ε := by
  have hcomm (x y : J) : x * y = y * x := mul_comm x y
  have haddL (x y z : J) : (x + y) * z = x * z + y * z := add_mul x y z
  have haddR (x y z : J) : x * (y + z) = x * y + x * z := by
    rw [hcomm x (y + z), haddL, hcomm y x, hcomm z x]
  have hsmulL (r : ℝ) (x y : J) : (r • x) * y = r • (x * y) := smul_mul_assoc r x y
  have hsmulR (r : ℝ) (x y : J) : x * (r • y) = r • (x * y) := by
    rw [hcomm x (r • y), hsmulL, hcomm y x]
  have hunitL (x : J) : (1 : J) * x = x := by exact?
  have hunitR (x : J) : x * (1 : J) = x := by
    rw [hcomm, hunitL]
  have hinner (x y z : J) : inner ℝ (x * y) z = inner ℝ x (y * z) := by
    exact?
  let L : J → J →ₗ[ℝ] J := fun x =>
    { toFun := fun y => x * y
      map_add' := fun y z => haddR x y z
      map_smul' := by
        intro r y
        change x * (r • y) = r • (x * y)
        exact hsmulR r x y }
  let B₀ : J →ₗ[ℝ] (J →L[ℝ] J) :=
    { toFun := fun x => ⟨L x, (L x).continuous_of_finiteDimensional⟩
      map_add' := by
        intro x y
        ext z
        exact haddL x y z
      map_smul' := by
        intro r x
        ext y
        change (r • x) * y = r • (x * y)
        exact hsmulL r x y }
  let B : J →L[ℝ] (J →L[ℝ] J) := ⟨B₀, B₀.continuous_of_finiteDimensional⟩
  let e₀ : J ≃ₗ[ℝ] J :=
    { toFun := fun x => (2 : ℝ) • x
      invFun := fun x => (1 / 2 : ℝ) • x
      left_inv := by
        intro x
        norm_num [smul_smul]
      right_inv := by
        intro x
        norm_num [smul_smul]
      map_add' := fun x y => smul_add _ _ _
      map_smul' := by
        intro r x
        simp [smul_smul, mul_comm] }
  let e : J ≃L[ℝ] J :=
    { toLinearEquiv := e₀
      continuous_toFun := by
        change Continuous (fun x : J => (2 : ℝ) • x)
        exact continuous_const.smul continuous_id
      continuous_invFun := by
        change Continuous (fun x : J => (1 / 2 : ℝ) • x)
        exact continuous_const.smul continuous_id }
  have hBd : HasStrictFDerivAt (fun x : J => B x) B (1 : J) := B.hasStrictFDerivAt
  have hsq : HasStrictFDerivAt (fun x : J => x * x) (e : J →L[ℝ] J) (1 : J) := by
    have hs := hBd.clm_apply (hasStrictFDerivAt_id (𝕜 := ℝ) (1 : J))
    have he :
        (B (1 : J)).comp (ContinuousLinearMap.id ℝ J) + B.flip (1 : J) =
          (e : J →L[ℝ] J) := by
      apply ContinuousLinearMap.ext
      intro x
      change (1 : J) * x + x * (1 : J) = (2 : ℝ) • x
      rw [hunitL, hunitR, two_smul]
    first
    | simpa only [he] using hs
    | convert hs using 1 <;>
        first
        | rfl
        | ext x
          simp [B, B₀, L, e, e₀, hunitL, hunitR, two_smul]
  have hrange : Set.range (fun x : J => x * x) ∈ nhds (1 : J) := by
    have hmap :
        Filter.map (fun x : J => x * x) (nhds (1 : J)) = nhds ((1 : J) * 1) :=
      HasStrictFDerivAt.map_nhds_eq_of_equiv hsq
    have h : Set.range (fun x : J => x * x) ∈
        Filter.map (fun x : J => x * x) (nhds (1 : J)) := by
      change ∀ᶠ x : J in nhds (1 : J), ∃ y : J, y * y = x * x
      exact Filter.Eventually.of_forall fun x => ⟨x, rfl⟩
    rw [hmap] at h
    simpa only [hunitL] using h
  obtain ⟨δsq, hδsq, hball⟩ := Metric.mem_nhds_iff.mp hrange
  have hlocal (x : J) (hx : ‖x‖ < δsq) : Positive (1 + x) := by
    apply hball
    change dist (1 + x) (1 : J) < δsq
    simpa [dist_eq_norm] using hx
  have hscale (r : ℝ) (hr : 0 ≤ r) {x : J} (hx : Positive x) : Positive (r • x) := by
    obtain ⟨y, rfl⟩ := hx
    refine ⟨Real.sqrt r • y, ?_⟩
    simp only [hsmulL, hsmulR, smul_smul, Real.mul_self_sqrt hr]
  have hzero : Positive (0 : J) := ⟨0, (L 0).map_zero⟩
  let C : ℝ := 2 / δsq
  have hC : 0 < C := by
    dsimp [C]
    exact div_pos (by norm_num) hδsq
  have hfeas (x : J) :
      0 ≤ C * ‖x‖ ∧ Below (-(C * ‖x‖) • (1 : J)) x ∧
        Below x ((C * ‖x‖) • (1 : J)) := by
    by_cases hx : x = 0
    · subst x
      simpa [Below] using
        (show 0 ≤ (0 : ℝ) ∧ Positive (0 : J) ∧ Positive (0 : J) from
          ⟨le_rfl, hzero, hzero⟩)
    let r : ℝ := C * ‖x‖
    have hr : 0 < r := mul_pos hC (norm_pos_iff.mpr hx)
    have hrne : r ≠ 0 := ne_of_gt hr
    have hlength : ‖r⁻¹ • x‖ = δsq / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      dsimp [r, C]
      field_simp [ne_of_gt hδsq, norm_ne_zero_iff.mpr hx]
    have hsmall : ‖r⁻¹ • x‖ < δsq := by rw [hlength]; linarith
    have hp := hscale r hr.le (hlocal (r⁻¹ • x) hsmall)
    have hm := hscale r hr.le
      (hlocal (-(r⁻¹ • x)) (by simpa only [norm_neg] using hsmall))
    change 0 ≤ r ∧ Below (-r • (1 : J)) x ∧ Below x (r • (1 : J))
    refine ⟨hr.le, ?_, ?_⟩
    · simpa [Below, smul_add, smul_smul, hrne, add_comm] using hp
    · simpa [Below, smul_add, smul_smul, hrne, sub_eq_add_neg] using hm
  have htrace (x : J) : inner ℝ (x * x) (1 : J) = ‖x‖ ^ 2 := by
    rw [hinner, hunitR]
    exact real_inner_self_eq_norm_sq x
  let M : ℝ := ‖B‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hBM : ‖B‖ ≤ M := by dsimp [M]; linarith
  have hmul (x y : J) : ‖x * y‖ ≤ M * ‖x‖ * ‖y‖ := by
    calc
      ‖x * y‖ = ‖B x y‖ := rfl
      _ ≤ ‖B x‖ * ‖y‖ := (B x).le_opNorm y
      _ ≤ (‖B‖ * ‖x‖) * ‖y‖ :=
        mul_le_mul_of_nonneg_right (B.le_opNorm x) (norm_nonneg y)
      _ ≤ M * ‖x‖ * ‖y‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hBM (norm_nonneg x)) (norm_nonneg y)
  let K : ℝ := 2 * M * ‖(1 : J)‖ ^ 2 + ‖(1 : J)‖ + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hbound (x : J) (r : ℝ) (hr : 0 ≤ r)
      (hp : Below (-r • (1 : J)) x) (hm : Below x (r • (1 : J))) : ‖x‖ ≤ K * r := by
    obtain ⟨u, hu⟩ := hp
    obtain ⟨v, hv⟩ := hm
    change u * u = x - (-r • (1 : J)) at hu
    change v * v = r • (1 : J) - x at hv
    have hsum : u * u + v * v = (2 * r) • (1 : J) := by
      calc
        u * u + v * v = (x + r • (1 : J)) + (r • (1 : J) - x) := by
          rw [hu, hv]
          simp only [neg_smul, sub_neg_eq_add]
        _ = r • (1 : J) + r • (1 : J) := by abel
        _ = (2 * r) • (1 : J) := by rw [two_mul, add_smul]
    have hsumtrace : ‖u‖ ^ 2 + ‖v‖ ^ 2 = (2 * r) * ‖(1 : J)‖ ^ 2 := by
      calc
        ‖u‖ ^ 2 + ‖v‖ ^ 2 = inner ℝ (u * u + v * v) (1 : J) := by
          rw [inner_add_left, htrace, htrace]
        _ = (2 * r) * ‖(1 : J)‖ ^ 2 := by
          rw [hsum, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hu2 : ‖u‖ ^ 2 ≤ (2 * r) * ‖(1 : J)‖ ^ 2 := by
      nlinarith [sq_nonneg ‖v‖]
    have hx : x = u * u - r • (1 : J) := by
      rw [hu]
      simp [neg_smul]
    calc
      ‖x‖ = ‖u * u - r • (1 : J)‖ := congrArg norm hx
      _ ≤ ‖u * u‖ + ‖r • (1 : J)‖ := norm_sub_le _ _
      _ = ‖u * u‖ + r * ‖(1 : J)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
      _ ≤ M * ‖u‖ * ‖u‖ + r * ‖(1 : J)‖ := add_le_add (hmul u u) le_rfl
      _ = M * ‖u‖ ^ 2 + r * ‖(1 : J)‖ := by ring
      _ ≤ M * ((2 * r) * ‖(1 : J)‖ ^ 2) + r * ‖(1 : J)‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hu2 hM.le) le_rfl
      _ = (2 * M * ‖(1 : J)‖ ^ 2 + ‖(1 : J)‖) * r := by ring
      _ ≤ K * r := by dsimp [K]; nlinarith
  let S : J → Set ℝ := fun x =>
    {r | 0 ≤ r ∧ Below (-r • (1 : J)) x ∧ Below x (r • (1 : J))}
  have hSne (x : J) : (S x).Nonempty := ⟨C * ‖x‖, hfeas x⟩
  have hSbdd (x : J) : BddBelow (S x) := ⟨0, fun _ hr => hr.1⟩
  have hlower (x : J) : ‖x‖ ≤ K * ouNorm x := by
    have hl : ‖x‖ / K ≤ sInf (S x) := by
      apply le_csInf (hSne x)
      intro r hr
      apply (div_le_iff₀ hK).mpr
      simpa only [mul_comm] using hbound x r hr.1 hr.2.1 hr.2.2
    have hh := (div_le_iff₀ hK).mp hl
    change ‖x‖ ≤ K * sInf (S x)
    simpa only [mul_comm] using hh
  have hupper (x : J) : ouNorm x ≤ C * ‖x‖ := by
    change sInf (S x) ≤ C * ‖x‖
    exact csInf_le (hSbdd x) (hfeas x)
  have hcont := (Metric.continuousOn_iff.mp hf) a ha
  obtain ⟨ρ, hρ, hρball⟩ := hcont (ε / C) (div_pos hε hC)
  let d : ℝ := ρ / K
  refine ⟨d, ?_, ?_⟩
  · dsimp [d]
    exact div_pos hρ hK
  · intro a' ha' hsmall
    have hnorm : ‖a' - a‖ < ρ := by
      calc
        ‖a' - a‖ ≤ K * ouNorm (a' - a) := hlower (a' - a)
        _ < K * (ρ / K) := mul_lt_mul_of_pos_left hsmall hK
        _ = ρ := by field_simp [ne_of_gt hK]
    have houtput := hρball a' ha' (by simpa [dist_eq_norm] using hnorm)
    have hout : ‖f a' - f a‖ < ε / C := by
      simpa [dist_eq_norm] using houtput
    calc
      ouNorm (f a' - f a) ≤ C * ‖f a' - f a‖ := hupper (f a' - f a)
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hout hC
      _ = ε := by field_simp [ne_of_gt hC]


end SequentialRules.Split.Helpers.Core
