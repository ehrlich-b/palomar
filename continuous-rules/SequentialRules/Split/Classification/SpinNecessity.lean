module

public import SequentialRules.Spec.SpinNecessityTypes
public import SequentialRules.Split.Analysis.principal_skew_log
public import SequentialRules.Split.Helpers.Assemblies
public import SequentialRules.Split.Steps.spin_cone_normalization_1
public import SequentialRules.Split.Steps.spin_cone_normalization_2
public import SequentialRules.Split.Steps.spin_cone_normalization_3
public import SequentialRules.Split.Steps.spin_cone_normalization_4
public import SequentialRules.Split.Steps.spin_frame_group_2
public import SequentialRules.Split.Steps.spin_frame_group_3
public import SequentialRules.Split.Helpers.spin_frame_group_exponential_axis
public import SequentialRules.Split.Helpers.spin_frame_group_law
public import SequentialRules.Split.Helpers.spin_frame_group_isometry
public import SequentialRules.Split.Helpers.spin_generator_sample_time
public import SequentialRules.Split.Helpers.spin_generator_sample_sample
public import SequentialRules.Split.Helpers.spin_generator_sample_basis
public import SequentialRules.Split.Helpers.spin_generator_formula_scalar
public import SequentialRules.Split.Helpers.spin_generator_formula_operator
public import SequentialRules.Split.Helpers.spin_generator_formula_quadrature
public import SequentialRules.Split.Helpers.spin_generator_uniform_compact
public import SequentialRules.Split.Helpers.spin_generator_uniform_pointwise


@[expose] public section

noncomputable section
open EuclideanJordan
open SequentialRules.Spec.SpinNecessity (coneLeft coneTheta frameElement IsGenerator)
namespace SequentialRules.ProofSupply

open SequentialRules.Split.Helpers.Core

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

-- sec:spin-nec
theorem spin_cone_normalization (P : SequentialProduct J) :
    (∀ x : J, StrictPositive x → ∀ s : ℝ, 0 < s → ouNorm x ≤ s →
      IsEffect (s⁻¹ • x) ∧ StrictPositive (s⁻¹ • x) ∧
        coneLeft P x = s • leftMap P (s⁻¹ • x)) ∧
    (∀ x : J, StrictPositive x → ∀ c : ℝ, 0 < c → ∀ y, coneTheta P (c • x) y = coneTheta P x y) ∧
    ∀ x : J, StrictPositive x → IsEffect x → ∀ y, coneTheta P x y = theta P x y := by
  have hn (x : J) (hx : StrictPositive x) (s : ℝ) (hs : 0 < s) (hxs : ouNorm x ≤ s) :=
    spin_cone_normalization_1 P x hx s hs hxs
  have hleft (x : J) (hx : StrictPositive x) (s : ℝ) (hs : 0 < s) (hxs : ouNorm x ≤ s) :
      coneLeft P x = s • leftMap P (s⁻¹ • x) := (hn x hx s hs hxs).2.2
  refine ⟨hn, ?_, ?_⟩
  · intro x hx c hc y
    have hscale : coneLeft P (c • x) = c • coneLeft P x :=
      spin_cone_normalization_2 P hleft x hx c hc
    unfold coneTheta
    rw [hscale]
    exact spin_cone_normalization_3 x hx c hc (coneLeft P x y)
  · intro x hx he y
    have hagree : coneLeft P x = leftMap P x := spin_cone_normalization_4 P hleft x hx he
    unfold coneTheta theta
    rw [hagree]

-- sec:spin-nec
theorem spin_frame_group (P : SequentialProduct J) {d : ℕ} (M : SpinModel J d)
    (hd : 2 ≤ d) (v : sphere d)
    (hscale : ∀ x : J, StrictPositive x → ∀ c : ℝ, 0 < c →
      ∀ y, coneTheta P (c • x) y = coneTheta P x y)
    (heffect : ∀ x : J, StrictPositive x → IsEffect x → ∀ y, coneTheta P x y = theta P x y) :
    ∃ O : ℝ → (Vec d →L[ℝ] Vec d), Continuous O ∧
      O 0 = ContinuousLinearMap.id ℝ (Vec d) ∧
      (∀ s t, O (s + t) = (O s).comp (O t)) ∧
      (∀ s x, ‖O s x‖ = ‖x‖) ∧ (∀ s, O s v.val = v.val) ∧
      ∀ lp lm : ℝ, 0 < lp → 0 < lm → ∀ y : J,
        M.equiv (coneTheta P (frameElement M v.val lp lm) y) =
          ((M.equiv y).1, O (Real.log (lp / lm)) (M.equiv y).2) := by
  obtain ⟨O, hexp⟩ := spin_frame_group_exponential_axis P M hd v
  have hO := spin_frame_group_2 P M v O hexp hscale
  obtain ⟨hzero, hmul⟩ := spin_frame_group_law P M v O hO heffect
  obtain ⟨hisom, hfix⟩ := spin_frame_group_isometry P M v O hO heffect
  exact ⟨O, spin_frame_group_3 P M v O hO heffect, hzero, hmul, hisom, hfix, hO⟩

-- sec:spin-nec
theorem spin_skew_generator {d : ℕ} (v : sphere d) (O : ℝ → (Vec d →L[ℝ] Vec d))
    (hcont : Continuous O) (hzero : O 0 = ContinuousLinearMap.id ℝ (Vec d))
    (hmul : ∀ s t, O (s + t) = (O s).comp (O t))
    (hisom : ∀ s x, ‖O s x‖ = ‖x‖) (hfix : ∀ s, O s v.val = v.val) :
    ∃ B : Vec d →L[ℝ] Vec d, (∀ x y, inner ℝ x (B y) = -inner ℝ (B x) y) ∧
      B v.val = 0 ∧ ∀ s, O s = NormedSpace.exp (s • B) := by
  exact SequentialRules.Split.Helpers.spin_skew_generator v O hcont hzero hmul hisom hfix

-- sec:spin-nec
theorem spin_generator_reversal (P : SequentialProduct J) {d : ℕ} (M : SpinModel J d)
    (v : sphere d) (B C : Vec d →L[ℝ] Vec d)
    (hB : IsGenerator P M v.val B) (hC : IsGenerator P M (-v.val) C) :
    C = -B := by
  exact SequentialRules.Split.Helpers.spin_generator_reversal P M v B C hB hC

-- sec:spin-nec
theorem spin_generator_uniform (P : SequentialProduct J) {d : ℕ} (M : SpinModel J d)
    (hd : 2 ≤ d) (A : sphere d → (Vec d →L[ℝ] Vec d))
    (hA : ∀ v, IsGenerator P M v.val (A v))
    (heffect : ∀ x : J, StrictPositive x → IsEffect x → ∀ y, coneTheta P x y = theta P x y) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ v t, |t| < δ →
      ‖NormedSpace.exp (t • A v) - ContinuousLinearMap.id ℝ (Vec d)‖ < ε := by
  let O (q : sphere d × ℝ) := NormedSpace.exp (q.2 • A q.1)
  have hc (v : sphere d) : ContinuousAt O (v, 0) :=
    spin_generator_uniform_pointwise P M hd A hA heffect v
  have hzero (v : sphere d) : O (v, 0) = ContinuousLinearMap.id ℝ (Vec d) := by
    change NormedSpace.exp ((0 : ℝ) • A v) = ContinuousLinearMap.id ℝ (Vec d)
    rw [zero_smul ℝ (A v), NormedSpace.exp_zero, ContinuousLinearMap.one_def]
  exact spin_generator_uniform_compact O hc hzero

-- sec:spin-nec
theorem spin_generator_sample (P : SequentialProduct J) {d : ℕ} (M : SpinModel J d)
    (hd : 2 ≤ d) (A : sphere d → (Vec d →L[ℝ] Vec d))
    (hA : ∀ v, IsGenerator P M v.val (A v))
    (heffect : ∀ x : J, StrictPositive x → IsEffect x → ∀ y, coneTheta P x y = theta P x y)
    (K : ℝ) (hK : 0 ≤ K) :
    ∃ s : ℝ, 0 < s ∧ s * K < Real.pi ∧
      Continuous (fun v => NormedSpace.exp (s • A v)) := by
  obtain ⟨s, hs, hsmall, hK'⟩ := spin_generator_sample_time K hK
  exact ⟨s, hs, hK', spin_generator_sample_basis _
    (spin_generator_sample_sample P M hd A hA heffect s hs hsmall)⟩

-- sec:spin-nec
theorem spin_generator_formula (P : SequentialProduct J) {d : ℕ} (M : SpinModel J d)
    (hd : 2 ≤ d) (A : AxisField d) (hA : ∀ v : sphere d, IsGenerator P M v.val (A.A v.val))
    (heffect : ∀ x : J, StrictPositive x → IsEffect x → ∀ y, coneTheta P x y = theta P x y) :
    ∀ a b, IsEffect a → StrictPositive a → IsEffect b → P.sp a b = spinOn M A a b := by
  intro a b ha hi hb
  by_cases hs : (M.equiv a).2 = 0
  · exact spin_generator_formula_scalar P M A a b ha hb hs
  · obtain ⟨y, hy, hcoord⟩ := spin_generator_formula_operator P M hd A hA heffect a b ha hi hb hs
    exact hy.trans (spin_generator_formula_quadrature M A a b y hi hs hcoord)

-- sec:spin-nec
theorem spin_generator_continuous (P : SequentialProduct J) {d : ℕ} (M : SpinModel J d) (hd : 2 ≤ d) : ∃ A : AxisField d, ∀ a b, IsEffect a → StrictPositive a → IsEffect b → P.sp a b = spinOn M A a b := by
  classical
  obtain ⟨_, hscale, heffect⟩ := spin_cone_normalization P
  have hex (v : sphere d) : ∃ B, IsGenerator P M v.val B := by
    obtain ⟨O, hc, h0, hm, hi, hf, hrep⟩ := spin_frame_group P M hd v hscale heffect
    obtain ⟨B, hs, hz, hexp⟩ := spin_skew_generator v O hc h0 hm hi hf
    refine ⟨B, hs, hz, ?_⟩
    intro lp lm hlp hlm y
    rw [hrep lp lm hlp hlm y, hexp]
  choose A hA using hex
  obtain ⟨K, hK⟩ := spin_generator_bound A (fun v => (hA v).1)
    (spin_generator_uniform P M hd A hA heffect)
  let K' := max K 0
  have hK' (v : sphere d) : ‖A v‖ ≤ K' := (hK v).trans (le_max_left _ _)
  obtain ⟨s, hs, hsK, hsample⟩ :=
    spin_generator_sample P M hd A hA heffect K' (le_max_right _ _)
  obtain ⟨L, hL, hInv⟩ := SequentialRules.ProofSupply.principal_skew_log_helpers.principal_skew_log d
  have hsmall (v : sphere d) : ‖s • A v‖ < Real.pi := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    exact (mul_le_mul_of_nonneg_left (hK' v) hs.le).trans_lt hsK
  have hskew (v : sphere d) (x y : Vec d) :
      inner ℝ x ((s • A v) y) = -inner ℝ ((s • A v) x) y := by
    simp only [smul_apply, real_inner_smul_left, real_inner_smul_right]
    rw [(hA v).1 x y, mul_neg]
  have hLA (v : sphere d) : L (NormedSpace.exp (s • A v)) = s • A v :=
    hInv (s • A v) (hskew v) (hsmall v)
  have hc : Continuous A := by
    have hComp : Continuous (fun v => L (NormedSpace.exp (s • A v))) :=
      hL.comp_continuous hsample (fun v => ⟨s • A v, hskew v, hsmall v, rfl⟩)
    apply (hComp.const_smul s⁻¹).congr
    intro v
    change s⁻¹ • L (NormedSpace.exp (s • A v)) = A v
    rw [hLA, inv_smul_smul₀ hs.ne']
  let extA (v : Vec d) : Vec d →L[ℝ] Vec d := if hv : ‖v‖ = 1 then A ⟨v, hv⟩ else 0
  have hExt (v : sphere d) : extA v.val = A v := by simp [extA, v.property]
  let field : AxisField d := {
    A := extA
    continuous := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact hc.congr (fun v => (hExt v).symm)
    skew := fun v hv x y => by
      rw [show extA v = A ⟨v, hv⟩ from hExt ⟨v, hv⟩]
      exact (hA ⟨v, hv⟩).1 x y
    fixes := fun v hv => by
      rw [show extA v = A ⟨v, hv⟩ from hExt ⟨v, hv⟩]
      exact (hA ⟨v, hv⟩).2.1
    odd := fun v hv => by
      have hv' : ‖-v‖ = 1 := by simpa using hv
      rw [show extA v = A ⟨v, hv⟩ from hExt ⟨v, hv⟩,
        show extA (-v) = A ⟨-v, hv'⟩ from hExt ⟨-v, hv'⟩]
      exact spin_generator_reversal P M ⟨v, hv⟩ _ _ (hA ⟨v, hv⟩) (hA ⟨-v, hv'⟩) }
  refine ⟨field, spin_generator_formula P M hd field ?_ heffect⟩
  intro v
  change IsGenerator P M v.val (extA v.val)
  rw [hExt]
  exact hA v

end SequentialRules.ProofSupply
