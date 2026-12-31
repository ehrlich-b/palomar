module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import SequentialRules.PhysicsDefinitions


@[expose] public section

noncomputable section
open scoped BigOperators
open EuclideanJordan
open scoped ComplexOrder
namespace SequentialRules.Split.Helpers.Core

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

theorem singular_twist_product_limit {n : ℕ} (M : ComplexModel J n) (P : SequentialProduct J) (a b : J) (ha : IsEffect a) (hb : IsEffect b)
    (x : ℕ → J) (hx : ∀ k, IsEffect (x k)) (hl : Filter.Tendsto x Filter.atTop (nhds a)) :
    Filter.Tendsto (fun k => M.map (P.sp (x k) b)) Filter.atTop (nhds (M.map (P.sp a b))) := by
  have hcomm (x y : J) : x * y = y * x := mul_comm x y
  have haddL (x y z : J) : (x + y) * z = x * z + y * z := add_mul x y z
  have haddR (x y z : J) : x * (y + z) = x * y + x * z := by
    rw [hcomm x (y + z), haddL, hcomm y x, hcomm z x]
  have hsmulL (r : ℝ) (x y : J) : (r • x) * y = r • (x * y) := smul_mul_assoc r x y
  have hsmulR (r : ℝ) (x y : J) : x * (r • y) = r • (x * y) := by
    rw [hcomm x (r • y), hsmulL, hcomm y x]
  have hunitL (x : J) : (1 : J) * x = x := EuclideanJordanAlgebra.one_mul x
  have hunitR (x : J) : x * (1 : J) = x := by
    rw [hcomm, hunitL]
  have hinner (x y z : J) : inner ℝ (x * y) z = inner ℝ x (y * z) := by
    rw [hcomm x y]
    exact EuclideanJordanAlgebra.inner_assoc y x z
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
      left_inv := by intro x; norm_num [smul_smul]
      right_inv := by intro x; norm_num [smul_smul]
      map_add' := fun x y => smul_add _ _ _
      map_smul' := by intro r x; simp [smul_smul, mul_comm] }
  let e : J ≃L[ℝ] J :=
    { toLinearEquiv := e₀
      continuous_toFun := by change Continuous (fun x : J => (2 : ℝ) • x); exact continuous_const.smul continuous_id
      continuous_invFun := by change Continuous (fun x : J => (1 / 2 : ℝ) • x); exact continuous_const.smul continuous_id }
  have hBd : HasStrictFDerivAt (fun x : J => B x) B (1 : J) := B.hasStrictFDerivAt
  have hsq : HasStrictFDerivAt (fun x : J => x * x) (e : J →L[ℝ] J) (1 : J) := by
    have hs := hBd.clm_apply (hasStrictFDerivAt_id (𝕜 := ℝ) (1 : J))
    have he : (B (1 : J)).comp (ContinuousLinearMap.id ℝ J) + B.flip (1 : J) =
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
  have hmap : Filter.map (fun x : J => x * x) (nhds (1 : J)) = nhds ((1 : J) * 1) :=
    HasStrictFDerivAt.map_nhds_eq_of_equiv hsq
  have hrange : Set.range (fun x : J => x * x) ∈ nhds (1 : J) := by
    have h : Set.range (fun x : J => x * x) ∈ Filter.map (fun x : J => x * x) (nhds (1 : J)) := by
      change ∀ᶠ x : J in nhds (1 : J), ∃ y : J, y * y = x * x
      exact Filter.Eventually.of_forall fun x => ⟨x, rfl⟩
    rw [hmap] at h
    simpa only [hunitL] using h
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hrange
  have hlocal (x : J) (hx : ‖x‖ < δ) : Positive (1 + x) := by
    apply hball
    change dist (1 + x) (1 : J) < δ
    simpa [dist_eq_norm] using hx
  have hscale (r : ℝ) (hr : 0 ≤ r) {x : J} (hx : Positive x) : Positive (r • x) := by
    obtain ⟨y, rfl⟩ := hx
    refine ⟨Real.sqrt r • y, ?_⟩
    simp only [hsmulL, hsmulR, smul_smul, Real.mul_self_sqrt hr]
  have hzero : Positive (0 : J) := ⟨0, (L 0).map_zero⟩
  let C : ℝ := 2 / δ
  have hC : 0 < C := by dsimp [C]; exact div_pos (by norm_num) hδ
  have hfeas (x : J) : 0 ≤ C * ‖x‖ ∧ Below (-(C * ‖x‖) • (1 : J)) x ∧ Below x ((C * ‖x‖) • (1 : J)) := by
    by_cases hx : x = 0
    · subst x
      simpa [Below] using (show 0 ≤ (0 : ℝ) ∧ Positive (0 : J) ∧ Positive (0 : J) from ⟨le_rfl, hzero, hzero⟩)
    let r : ℝ := C * ‖x‖
    have hr : 0 < r := mul_pos hC (norm_pos_iff.mpr hx)
    have hrne : r ≠ 0 := ne_of_gt hr
    have hlength : ‖r⁻¹ • x‖ = δ / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      dsimp [r, C]
      field_simp [ne_of_gt hδ, norm_ne_zero_iff.mpr hx]
    have hsmall : ‖r⁻¹ • x‖ < δ := by rw [hlength]; linarith
    have hp := hscale r hr.le (hlocal (r⁻¹ • x) hsmall)
    have hm := hscale r hr.le (hlocal (-(r⁻¹ • x)) (by simpa only [norm_neg] using hsmall))
    change 0 ≤ r ∧ Below (-r • (1 : J)) x ∧ Below x (r • (1 : J))
    refine ⟨hr.le, ?_, ?_⟩
    · simpa [Below, smul_add, smul_smul, hrne, add_comm] using hp
    · simpa [Below, smul_add, smul_smul, hrne, sub_eq_add_neg] using hm
  let S : J → Set ℝ := fun z => {r | 0 ≤ r ∧ Below (-r • (1 : J)) z ∧ Below z (r • (1 : J))}
  have hSne (z : J) : (S z).Nonempty := ⟨C * ‖z‖, hfeas z⟩
  have hnonneg (z : J) : 0 ≤ ouNorm z := by
    change 0 ≤ sInf (S z)
    exact le_csInf (hSne z) fun _ hr => hr.1
  have hupper (z : J) : ouNorm z ≤ C * ‖z‖ := by
    change sInf (S z) ≤ C * ‖z‖
    exact csInf_le ⟨0, fun _ hr => hr.1⟩ (hfeas z)
  have htrace (z : J) : inner ℝ (z * z) (1 : J) = ‖z‖ ^ 2 := by
    rw [hinner, hunitR]
    exact real_inner_self_eq_norm_sq z
  let Cmul : ℝ := ‖B‖ + 1
  have hCmul : 0 < Cmul := by dsimp [Cmul]; positivity
  have hBm : ‖B‖ ≤ Cmul := by dsimp [Cmul]; linarith
  have hmul (z w : J) : ‖z * w‖ ≤ Cmul * ‖z‖ * ‖w‖ := by
    calc
      ‖z * w‖ = ‖B z w‖ := rfl
      _ ≤ ‖B z‖ * ‖w‖ := (B z).le_opNorm w
      _ ≤ (‖B‖ * ‖z‖) * ‖w‖ :=
        mul_le_mul_of_nonneg_right (B.le_opNorm z) (norm_nonneg w)
      _ ≤ Cmul * ‖z‖ * ‖w‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hBm (norm_nonneg z)) (norm_nonneg w)
  let K : ℝ := 2 * Cmul * ‖(1 : J)‖ ^ 2 + ‖(1 : J)‖ + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hbound (z : J) (r : ℝ) (hr : 0 ≤ r)
      (hp : Below (-r • (1 : J)) z) (hm : Below z (r • (1 : J))) :
      ‖z‖ ≤ K * r := by
    obtain ⟨u, hu⟩ := hp
    obtain ⟨v, hv⟩ := hm
    change u * u = z - (-r • (1 : J)) at hu
    change v * v = r • (1 : J) - z at hv
    have hsum : u * u + v * v = (2 * r) • (1 : J) := by
      calc
        u * u + v * v = (z + r • (1 : J)) + (r • (1 : J) - z) := by
          rw [hu, hv]
          simp only [neg_smul, sub_neg_eq_add]
        _ = r • (1 : J) + r • (1 : J) := by abel
        _ = (2 * r) • (1 : J) := by rw [two_mul, add_smul]
    have hsumtrace :
        ‖u‖ ^ 2 + ‖v‖ ^ 2 = (2 * r) * ‖(1 : J)‖ ^ 2 := by
      calc
        ‖u‖ ^ 2 + ‖v‖ ^ 2 = inner ℝ (u * u + v * v) (1 : J) := by
          rw [inner_add_left, htrace, htrace]
        _ = (2 * r) * ‖(1 : J)‖ ^ 2 := by
          rw [hsum, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hu2 : ‖u‖ ^ 2 ≤ (2 * r) * ‖(1 : J)‖ ^ 2 := by
      nlinarith [sq_nonneg ‖v‖]
    have hz : z = u * u - r • (1 : J) := by
      rw [hu]
      simp [neg_smul]
    calc
      ‖z‖ = ‖u * u - r • (1 : J)‖ := congrArg norm hz
      _ ≤ ‖u * u‖ + ‖r • (1 : J)‖ := norm_sub_le _ _
      _ = ‖u * u‖ + r * ‖(1 : J)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
      _ ≤ Cmul * ‖u‖ * ‖u‖ + r * ‖(1 : J)‖ :=
        add_le_add (hmul u u) le_rfl
      _ = Cmul * ‖u‖ ^ 2 + r * ‖(1 : J)‖ := by ring
      _ ≤ Cmul * ((2 * r) * ‖(1 : J)‖ ^ 2) + r * ‖(1 : J)‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hu2 hCmul.le) le_rfl
      _ = (2 * Cmul * ‖(1 : J)‖ ^ 2 + ‖(1 : J)‖) * r := by ring
      _ ≤ K * r := by dsimp [K]; nlinarith
  have hlower (z : J) : ‖z‖ ≤ K * ouNorm z := by
    have hl : ‖z‖ / K ≤ sInf (S z) := by
      apply le_csInf (hSne z)
      intro r hr
      apply (div_le_iff₀ hK).mpr
      simpa only [mul_comm] using hbound z r hr.1 hr.2.1 hr.2.2
    have hh := (div_le_iff₀ hK).mp hl
    change ‖z‖ ≤ K * sInf (S z)
    simpa only [mul_comm] using hh
  have hin : Filter.Tendsto (fun k => ouNorm (x k - a)) Filter.atTop (nhds 0) := by
    have hn := tendsto_iff_norm_sub_tendsto_zero.mp hl
    apply squeeze_zero (fun k => hnonneg (x k - a)) (fun k => hupper (x k - a))
    simpa using hn.const_mul C
  have hout : Filter.Tendsto (fun k => ouNorm (P.sp (x k) b - P.sp a b)) Filter.atTop (nhds 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ', hδ', hS⟩ := P.S2 b hb a ha ε hε
    filter_upwards [hin.eventually (Metric.ball_mem_nhds 0 hδ')] with k hk
    have hs := hS (x k) (hx k) ((abs_lt.mp (by simpa using hk)).2)
    simpa [abs_of_nonneg (hnonneg (P.sp (x k) b - P.sp a b))] using hs
  have hsp : Filter.Tendsto (fun k => P.sp (x k) b) Filter.atTop (nhds (P.sp a b)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun k => norm_nonneg (P.sp (x k) b - P.sp a b))
      (fun k => hlower (P.sp (x k) b - P.sp a b))
    simpa using hout.const_mul K
  exact (M.map.continuous_of_finiteDimensional.tendsto (P.sp a b)).comp hsp

end SequentialRules.Split.Helpers.Core
