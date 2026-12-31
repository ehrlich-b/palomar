module

public import SequentialRules.Omnibus.Components
public import SequentialRules.Split.Analysis.spin_s4
public import SequentialRules.Split.Analysis.spin_s5
public import SequentialRules.Split.Classification.SpinClassification


@[expose] public section

noncomputable section
open EuclideanJordan
namespace SequentialRules.Omnibus
open SpinCompatibility

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J] {d : ℕ}

omit [FiniteDimensional ℝ J] in
theorem spin_effect (M : SpinModel J d) (hd : 2 ≤ d) (a : J) :
    IsEffect a ↔ spinEffect (M.equiv a) := by
  have pos (x : J) : Positive x ↔ spinPositive (M.equiv x) := by
    rw [(spin_geometry hd _).1]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨M.equiv y, (M.mul y y).symm⟩
    · rintro ⟨y, hy⟩
      exact ⟨M.equiv.symm y, M.equiv.injective (by rw [M.mul, M.equiv.apply_symm_apply, hy])⟩
  rw [IsEffect, Below, pos, pos, map_sub, M.unit]
  rfl

-- Lorentz cone calculation for spin effects.
theorem spin_positive (A : AxisField d) (a b : Spin d)
    (ha : spinPositive a) (hb : spinPositive b) :
    spinPositive (spinProduct A a b) := by
  by_cases hx : a.2 = 0
  · have ha0 : 0 ≤ a.1 := by
      simpa [spinPositive, hx] using ha
    rw [spinProduct, if_pos hx]
    change ‖a.1 • b.2‖ ≤ a.1 * b.1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha0]
    exact mul_le_mul_of_nonneg_left hb ha0
  · let r : ℝ := ‖a.2‖
    let u : Vec d := ‖a.2‖⁻¹ • a.2
    let z : ℝ := inner ℝ u b.2
    let q : Vec d := b.2 - z • u
    let δ : ℝ := a.1^2 - r^2
    let c : ℝ := Real.sqrt δ
    let α : ℝ := b.1 * r + a.1 * z
    let C : ℝ := a.1 * b.1 + r * z
    let w : Vec d := spinRotation A a q
    have hru : r • u = a.2 := by
      dsimp [r, u]
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt (norm_pos_iff.mpr hx)), one_smul]
    have hu : ‖u‖ = 1 := by
      dsimp [u]
      exact SpinCompatibility.unit_axis a.2 hx
    have hsr : r ≤ a.1 := by
      simpa [spinPositive, r] using ha
    have ht : ‖b.2‖ ≤ b.1 := hb
    have ht0 : 0 ≤ b.1 := le_trans (norm_nonneg b.2) ht
    have hzabs : |z| ≤ ‖b.2‖ := by
      dsimp [z]
      calc
        |inner ℝ u b.2| ≤ ‖u‖ * ‖b.2‖ := abs_real_inner_le_norm _ _
        _ = ‖b.2‖ := by rw [hu]; ring
    have hzlo : -‖b.2‖ ≤ z := (abs_le.mp hzabs).1
    have hdelta : 0 ≤ δ := by
      dsimp [δ]
      nlinarith [mul_nonneg (sub_nonneg.mpr hsr)
        (add_nonneg (le_trans (norm_nonneg a.2) hsr) (norm_nonneg a.2))]
    have hc2 : c^2 = δ := by
      dsimp [c]
      exact Real.sq_sqrt hdelta
    have hqnorm : ‖q‖^2 = ‖b.2‖^2 - z^2 := by
      have hcross : inner ℝ b.2 (z • u) = z^2 := by
        rw [real_inner_smul_right]
        rw [real_inner_comm]
        dsimp [z]
        ring
      have hznorm : ‖z • u‖^2 = z^2 := by
        rw [norm_smul, hu, mul_one, Real.norm_eq_abs]
        exact sq_abs z
      change ‖b.2 - z • u‖^2 = _
      rw [norm_sub_sq_real, hcross, hznorm]
      ring
    have hw_norm : ‖w‖ = ‖q‖ := by
      dsimp [w]
      exact spinRotation_norm A a q
    have hwu : inner ℝ w u = 0 := by
      change inner ℝ (spinRotation A a (SpinCompatibility.perp a.2 b.2))
        (SpinCompatibility.axis a.2) = 0
      exact SpinCompatibility.perp_rotation_inner A a hx b.2
    have hV : ‖α • u + c • w‖^2 = α^2 + c^2 * ‖q‖^2 := by
      have huw : inner ℝ u w = 0 := by rw [real_inner_comm]; exact hwu
      have hfirst : ‖α • u‖^2 = α^2 := by
        rw [norm_smul, hu, mul_one, Real.norm_eq_abs]
        exact sq_abs α
      have hsecond : ‖c • w‖^2 = c^2 * ‖q‖^2 := by
        rw [norm_smul, hw_norm, Real.norm_eq_abs, mul_pow, sq_abs]
      have hcross : inner ℝ (α • u) (c • w) = 0 := by
        rw [real_inner_smul_left, real_inner_smul_right, huw]
        ring
      rw [norm_add_sq_real, hfirst, hsecond, hcross]
      ring
    have hscalar : (spinProduct A a b).1 = C := by
      simp only [spinProduct, if_neg hx]
      change a.1 * b.1 + inner ℝ a.2 b.2 = C
      rw [← hru, real_inner_smul_left]
    have hvector : (spinProduct A a b).2 = α • u + c • w := by
      simp only [spinProduct, if_neg hx]
      change b.1 • a.2 + (a.1 * z) • u +
        Real.sqrt (a.1^2 - r^2) • spinRotation A a q = α • u + c • w
      rw [← hru]
      simp only [smul_smul]
      dsimp [α, c, w]
      module
    have htplusz : 0 ≤ b.1 + z := by nlinarith
    have hC0 : 0 ≤ C := by
      have h1 := mul_nonneg (sub_nonneg.mpr hsr) ht0
      have h2 := mul_nonneg (norm_nonneg a.2) htplusz
      dsimp [C]
      nlinarith
    have hbnorm : 0 ≤ b.1^2 - ‖b.2‖^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr ht) (add_nonneg ht0 (norm_nonneg b.2))]
    have hgap : 0 ≤ C^2 - α^2 - c^2 * ‖q‖^2 := by
      rw [hc2]
      rw [hqnorm, show C^2 - α^2 - δ * (‖b.2‖^2 - z^2) =
        δ * (b.1^2 - ‖b.2‖^2) by dsimp [C, α, δ]; ring]
      exact mul_nonneg hdelta hbnorm
    have hnormsq : ‖(spinProduct A a b).2‖^2 ≤ C^2 := by
      rw [hvector, hV]
      nlinarith [hgap]
    have hnorm : ‖(spinProduct A a b).2‖ ≤ C :=
      (sq_le_sq₀ (norm_nonneg _) hC0).mp hnormsq
    simpa [spinPositive, hscalar] using hnorm


theorem spin_add (A : AxisField d) (a b c : Spin d) :
    spinProduct A a (b + c) = spinProduct A a b + spinProduct A a c := by
  by_cases h : a.2 = 0
  · simp only [spinProduct, if_pos h, smul_add]
  apply Prod.ext
  · simp only [spinProduct, if_neg h, Prod.fst_add, Prod.snd_add, inner_add_right]
    ring
  · simp only [spinProduct, if_neg h, Prod.fst_add, Prod.snd_add, inner_add_right,
      smul_add, smul_sub, map_add, map_sub, map_smul]
    module

theorem spin_closed (A : AxisField d) (a b : Spin d) (ha : spinEffect a) (hb : spinEffect b) :
    spinEffect (spinProduct A a b) := by
  have unit : spinProduct A a (spinUnit d) = a := by
    by_cases h : a.2 = 0
    · exact Prod.ext (by simp [spinProduct, spinUnit, h]) (by simp [spinProduct, spinUnit, h])
    · simp [spinProduct, spinUnit, h]
  have eq := spin_add A a (spinUnit d - b) b
  rw [sub_add_cancel, unit] at eq
  have h := spin_positive A a (spinUnit d - b) ha.1 hb.2
  rw [eq_sub_of_add_eq eq.symm] at h
  refine ⟨spin_positive A a b ha.1 hb.1, ?_⟩
  rw [show spinUnit d - spinProduct A a b =
    (spinUnit d - a) + (a - spinProduct A a b) by abel]
  exact (norm_add_le _ _).trans (add_le_add ha.2 h)

theorem scalar_compatible (A : AxisField d) (a b : Spin d) (ha : a.2 = 0) :
    spinProduct A a b = spinProduct A b a := by
  by_cases hb : b.2 = 0
  · apply Prod.ext <;> simp [spinProduct, ha, hb, mul_comm]
  · apply Prod.ext <;> simp [spinProduct, ha, hb, mul_comm]

/-- The commutant of a nonscalar spin effect consists of its frame plane. -/
theorem spin_commutant (A : AxisField d) (a b : Spin d) (ha : spinEffect a) (h : a.2 ≠ 0) :
    spinProduct A a b = spinProduct A b a ↔ ∃ r : ℝ, b.2 = r • a.2 := by
  by_cases hb : b.2 = 0
  · exact iff_of_true (scalar_compatible A b a hb).symm ⟨0, by simp [hb]⟩
  exact ⟨fun he => compatible_implies_collinear A b a ha hb h he.symm,
    fun he => (collinear_implies_compatible A b a hb h he).symm⟩

theorem spin_stability (A : AxisField d) (a b c : Spin d)
    (ha : spinEffect a) (hab : spinProduct A a b = spinProduct A b a)
    (hac : spinProduct A a c = spinProduct A c a) :
    spinProduct A a (spinUnit d - b) = spinProduct A (spinUnit d - b) a ∧
    spinProduct A a (b + c) = spinProduct A (b + c) a ∧
    spinProduct A a (spinProduct A b c) = spinProduct A (spinProduct A b c) a := by
  by_cases h : a.2 = 0
  · exact ⟨scalar_compatible A a _ h, scalar_compatible A a _ h, scalar_compatible A a _ h⟩
  obtain ⟨r, hr⟩ := (spin_commutant A a b ha h).mp hab
  obtain ⟨s, hs⟩ := (spin_commutant A a c ha h).mp hac
  simp only [spin_commutant A a _ ha h]
  refine ⟨⟨-r, by simp [spinUnit, hr]⟩, ⟨r + s, by simp [hr, hs, add_smul]⟩, ?_⟩
  by_cases hb : b.2 = 0
  · exact ⟨b.1 * s, by simp [spinProduct, hb, hs, smul_smul]⟩
  have hr0 : r ≠ 0 := fun h0 => hb (by simp [hr, h0])
  have perp0 : perp b.2 c.2 = 0 := by
    have hc : c.2 = (s * r⁻¹) • b.2 := by rw [hr, smul_smul, inv_mul_cancel_right₀ hr0, hs]
    rw [hc, perp_smul, perp_same, smul_zero]
  refine ⟨c.1 * r + b.1 * s, ?_⟩
  rw [product_snd A b c hb, perp0, map_zero, smul_zero, smul_zero, add_zero, add_zero,
    hr, hs, smul_smul, smul_smul, add_smul]

/-- Realize a field using S4 and S5 in spin coordinates and the frame commutant
for S6 and S7. -/
theorem spin_realize (M : SpinModel J d) (hd : 2 ≤ d) (A : AxisField d) :
    ∃ P : SequentialProduct J, Agrees P.sp (spinOn M A) := by
  have he := spin_effect M hd
  have hmap (a b : J) : M.equiv (spinOn M A a b) = spinProduct A (M.equiv a) (M.equiv b) :=
    M.equiv.apply_symm_apply _
  have comm (a b : J) :
      Compatible (spinOn M A) a b ↔
        spinProduct A (M.equiv a) (M.equiv b) = spinProduct A (M.equiv b) (M.equiv a) := by
    rw [← hmap a b, ← hmap b a, M.equiv.injective.eq_iff]
    rfl
  refine ⟨⟨spinOn M A, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ _ _ _ => rfl⟩
  · intro a b ha hb
    rw [he, hmap]
    exact spin_closed A _ _ ((he a).mp ha) ((he b).mp hb)
  · intro a b c _ _ _ _
    apply M.equiv.injective
    rw [hmap, map_add, map_add, hmap, hmap, spin_add]
  · intro b hb a ha
    apply order_continuity (fun x => spinOn M A x b) a
    intro x hx ht
    have lim : Filter.Tendsto (fun n => M.equiv (x n)) Filter.atTop
        (nhdsWithin (M.equiv a) {z | spinEffect z}) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((M.equiv.continuous_of_finiteDimensional.tendsto a).comp ht)
        (Filter.Eventually.of_forall fun n => (he _).mp (hx n))
    have hc := spin_s2 A _ ((he b).mp hb) (M.equiv a) ((he a).mp ha)
    exact (M.equiv.symm.continuous_of_finiteDimensional.tendsto _).comp (hc.tendsto.comp lim)
  · intro a _
    apply M.equiv.injective
    rw [hmap, M.unit]
    simp [spinProduct, spinUnit]
  · intro a b ha hb hz
    apply M.equiv.injective
    rw [hmap, map_zero]
    apply ProofSupply.spin_s4_helpers.spin_s4 A _ _ ((he a).mp ha) ((he b).mp hb)
    rw [← hmap, hz, map_zero]
  · intro a b c ha hb hc hab
    apply M.equiv.injective
    simp only [hmap]
    exact ProofSupply.spin_s5_helpers.spin_s5 A _ _ _ ((he a).mp ha) ((he b).mp hb)
      ((he c).mp hc) ((comm a b).mp hab)
  · intro a b ha _ hab
    have h := (comm a b).mp hab
    rw [comm, map_sub, M.unit]
    exact (spin_stability A _ _ _ ((he a).mp ha) h h).1
  · intro a b c ha _ _ _ hab hac
    rw [comm, map_add]
    exact (spin_stability A _ _ _ ((he a).mp ha) ((comm a b).mp hab) ((comm a c).mp hac)).2.1
  · intro a b c ha _ _ hab hac
    rw [comm, hmap]
    exact (spin_stability A _ _ _ ((he a).mp ha) ((comm a b).mp hab) ((comm a c).mp hac)).2.2

end SequentialRules.Omnibus
