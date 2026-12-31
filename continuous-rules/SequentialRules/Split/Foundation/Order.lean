module

public import SequentialRules.Lib.Established


@[expose] public section

noncomputable section
open scoped BigOperators
open EuclideanJordan
namespace SequentialRules.Split

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

/-- prop:theta, via the midpoint criterion for extreme effects. -/
theorem idempotent_iff_midpoint_rigid (p : J) :
    Idempotent p ↔ IsEffect p ∧ ∀ x y : J, IsEffect x → IsEffect y →
      (1 / 2 : ℝ) • (x + y) = p → x = y := by
  have mul_unit (a : J) : a * (1 : J) = a :=
    (EuclideanJordanAlgebra.mul_comm _ _).trans (EuclideanJordanAlgebra.one_mul a)
  have effect_compl {a : J} (ha : IsEffect a) : IsEffect (1 - a) :=
    ⟨ha.2, by simpa only [Below, sub_sub_cancel] using ha.1⟩
  constructor
  · intro hp
    change p * p = p at hp
    have hc : (1 - p) * (1 - p) = 1 - p := by
      simp only [sub_mul, mul_sub, EuclideanJordanAlgebra.one_mul, mul_unit, hp]
      abel
    refine ⟨⟨⟨p, hp⟩, ⟨1 - p, hc⟩⟩, ?_⟩
    intro x y hx hy hmid
    -- Pairing an effect with its complement bounds its squared norm by its pairing with 1.
    have hx₀ := (square_cone_selfdual x).mp hx.1 (1 - x) hx.2
    have hy₀ := (square_cone_selfdual y).mp hy.1 (1 - y) hy.2
    simp only [inner_sub_right] at hx₀ hy₀
    have hp₀ : inner ℝ p (1 : J) = inner ℝ p p := by
      simpa only [hp, mul_unit] using EuclideanJordanAlgebra.inner_assoc p p (1 : J)
    have hlin := congrArg (fun a : J => inner ℝ a (1 : J)) hmid
    have hquad := congrArg (fun a : J => inner ℝ a a) hmid
    simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right]
      at hlin hquad
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    have hd : 0 ≤ inner ℝ (x - y) (x - y) := real_inner_self_nonneg
    simp only [inner_sub_left, inner_sub_right] at hd ⊢
    linarith only [hx₀, hy₀, hp₀, hlin, hquad, hd]
  · rintro ⟨hp, hrigid⟩
    have effect_square (a : J) (ha : IsEffect a) : IsEffect (a * a) := by
      classical
      obtain ⟨n, q, lam, hfam, hsum, heq⟩ := spectral_resolution_complete' a
      have hcomp : (1 : J) - a = ∑ i, (1 - lam i) • q i := by
        rw [heq, ← hsum]
        simp only [sub_smul, one_smul, Finset.sum_sub_distrib]
      have hsq : a * a = ∑ i, (lam i * lam i) • q i := by
        rw [heq, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum, Finset.sum_eq_single i]
        · simp [smul_mul_assoc, mul_smul_comm, hfam.idem i, smul_smul]
        · intro j _ hji
          simp [smul_mul_assoc, mul_smul_comm, hfam.orth i j (Ne.symm hji)]
        · simp
      refine ⟨⟨a, rfl⟩, ?_⟩
      change Positive (1 - a * a)
      rw [hsq, ← hsum, ← Finset.sum_sub_distrib]
      apply (square_cone_selfdual _).2
      intro z hz
      rw [sum_inner]
      apply Finset.sum_nonneg
      intro i _
      by_cases hi : q i = 0
      · simp [hi]
      · have hqi : Positive (q i) := ⟨q i, hfam.idem i⟩
        have h₀ : 0 ≤ lam i := by
          apply nonneg_coeff_of_inner_nonneg jmulₗ_inner_assoc hfam.idem hfam.orth heq hi
          rw [real_inner_comm]
          exact (square_cone_selfdual a).1 ha.1 _ hqi
        have h₁ : lam i ≤ 1 := by
          apply sub_nonneg.mp
          apply nonneg_coeff_of_inner_nonneg jmulₗ_inner_assoc hfam.idem hfam.orth hcomp hi
          rw [real_inner_comm]
          exact (square_cone_selfdual (1 - a)).1 ha.2 _ hqi
        have hdiff : q i - (lam i * lam i) • q i = (1 - lam i * lam i) • q i := by
          rw [sub_smul, one_smul]
        rw [hdiff, real_inner_smul_left]
        exact mul_nonneg (sub_nonneg.mpr (mul_le_one₀ h₁ h₀ h₁))
          ((square_cone_selfdual _).1 hqi z hz)
    -- The square and the complement of the complementary square have midpoint p.
    have hmid : (1 / 2 : ℝ) • (p * p + (1 - (1 - p) * (1 - p))) = p := by
      simp only [sub_mul, mul_sub, EuclideanJordanAlgebra.one_mul, mul_unit]
      module
    have he := hrigid _ _ (effect_square p hp)
      (effect_compl (effect_square _ (effect_compl hp))) hmid
    simpa only [Idempotent, ← he, ← two_smul ℝ, smul_smul,
      one_div_mul_cancel (two_ne_zero : (2 : ℝ) ≠ 0), one_smul] using hmid

/-- prop:theta. Preserving all idempotents determines the square on each frame. -/
theorem square_of_map_preserving_idempotents (g : J ≃ₗ[ℝ] J)
    (hg : ∀ p : J, Idempotent p → Idempotent (g p)) (x : J) :
    g (x * x) = g x * g x := by
  classical
  obtain ⟨n, q, lam, hfam, _, hx⟩ := spectral_resolution_complete' x
  have hsq : x * x = ∑ i, (lam i * lam i) • q i := by
    rw [hx, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · simp [smul_mul_assoc, mul_smul_comm, hfam.idem i, smul_smul]
    · intro j hj hji
      simp [smul_mul_assoc, mul_smul_comm, hfam.orth i j (Ne.symm hji)]
    · simp
  have hidem (i : Fin n) : g (q i) * g (q i) = g (q i) :=
    hg (q i) (hfam.idem i)
  have horth (i j : Fin n) (hij : i ≠ j) : g (q i) * g (q j) = 0 := by
    let a := g (q i)
    let b := g (q j)
    have hab : a * b + b * a = 0 := by
      have hsum : Idempotent (q i + q j) := by
        change (q i + q j) * (q i + q j) = q i + q j
        simp [add_mul, mul_add, hfam.idem i, hfam.idem j,
          hfam.orth i j hij, hfam.orth j i (Ne.symm hij)]
      have hsum' : (a + b) * (a + b) = a + b := by
        have ht := hg (q i + q j) hsum
        change g (q i + q j) * g (q i + q j) = g (q i + q j) at ht
        simpa [a, b, map_add] using ht
      have ha : a * a = a := hidem i
      have hb : b * b = b := hidem j
      have hdistrib : (a + b) * (a + b) = a * a + a * b + b * a + b * b := by
        simp only [add_mul, mul_add]
        abel
      calc
        a * b + b * a = a * a + a * b + b * a + b * b - a * a - b * b := by abel
        _ = (a + b) * (a + b) - a * a - b * b := by rw [hdistrib]
        _ = (a + b) - a - b := by rw [hsum', ha, hb]
        _ = 0 := by abel
    have hab' : a * b + a * b = 0 := by
      simpa [EuclideanJordanAlgebra.mul_comm] using hab
    have hz : (2 : ℝ) • (a * b) = 0 := by
      simpa [two_smul] using hab'
    have hzero := (smul_eq_zero.mp hz).resolve_left (by norm_num)
    simpa [a, b] using hzero
  have hout : g x = ∑ i, lam i • g (q i) := by
    rw [hx, map_sum]
    simp only [map_smul]
  have hleft : g (x * x) = ∑ i, (lam i * lam i) • g (q i) := by
    rw [hsq, map_sum]
    simp only [map_smul]
  have hright : g x * g x = ∑ i, (lam i * lam i) • g (q i) := by
    rw [hout, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · simp [smul_mul_assoc, mul_smul_comm, hidem i, smul_smul]
    · intro j hj hji
      simp [smul_mul_assoc, mul_smul_comm, horth i j (Ne.symm hji)]
    · simp
  exact hleft.trans hright.symm

/-- prop:theta. Transport midpoint rigidity and polarize squares. -/
theorem order_auto_jordan (g : J ≃ₗ[ℝ] J) (hu : g 1 = 1) (ho : ∀ x, Positive (g x) ↔ Positive x) : JordanAuto g := by
  have he (p : J) : IsEffect (g p) ↔ IsEffect p := by
    have h := ho ((1 : J) - p)
    rw [map_sub, hu] at h
    exact and_congr (ho p) h
  have hidem (p : J) (hp : Idempotent p) : Idempotent (g p) := by
    obtain ⟨hpe, hmid⟩ := (idempotent_iff_midpoint_rigid p).mp hp
    apply (idempotent_iff_midpoint_rigid (g p)).mpr
    refine ⟨(he p).mpr hpe, ?_⟩
    intro x y hx hy hm
    have hx' : IsEffect (g.symm x) := (he _).mp (by simpa using hx)
    have hy' : IsEffect (g.symm y) := (he _).mp (by simpa using hy)
    have hm' : (1 / 2 : ℝ) • (g.symm x + g.symm y) = p := by
      simpa only [map_smul, map_add, LinearEquiv.symm_apply_apply] using congrArg g.symm hm
    exact g.symm.injective (hmid _ _ hx' hy' hm')
  have hsq := square_of_map_preserving_idempotents g hidem
  refine ⟨hu, fun x y => ?_⟩
  have h := hsq (x + y)
  simp only [mul_add, add_mul, map_add, hsq x, hsq y,
    EuclideanJordanAlgebra.mul_comm y x,
    EuclideanJordanAlgebra.mul_comm (g y) (g x)] at h
  linear_combination (norm := module) (1 / 2 : ℝ) • h

/-- lem:homog. A positive linear map attains its norm at the unit. -/
theorem left_norm (P : SequentialProduct J) (a : J) (ha : IsEffect a) : sSup {r : ℝ | ∃ x : J, ouNorm x ≤ 1 ∧ r = ouNorm (leftMap P a x)} = ouNorm a := by
  let S : J → Set ℝ := fun x =>
    {r | 0 ≤ r ∧ Below (-r • (1 : J)) x ∧ Below x (r • (1 : J))}
  let := orderUnitSpaceOfBilinear (jmulₗ J) (jmulₗ_comm (J := J)) jmulₗ_jordan
    jmulₗ_formallyReal (1 : J) jmulₗ_one_mul
  have hpos (z : J) : 0 ≤ z ↔ Positive z := by
    change IsSoS (jmulₗ J) (z - 0) ↔ Positive z
    rw [sub_zero, isSoS_iff_exists_sq (jmulₗ_comm (J := J)) jmulₗ_jordan
      jmulₗ_formallyReal jmulₗ_inner_assoc (1 : J) jmulₗ_one_mul]
    constructor <;> rintro ⟨y, hy⟩ <;> exact ⟨y, hy.symm⟩
  have hcomm (x y : J) : x * y = y * x := EuclideanJordanAlgebra.mul_comm x y
  have hsmulL (r : ℝ) (x y : J) : (r • x) * y = r • (x * y) :=
    smul_mul_assoc r x y
  have hsmulR (r : ℝ) (x y : J) : x * (r • y) = r • (x * y) := by
    rw [hcomm x (r • y), hsmulL, hcomm y x]
  have hscale (r : ℝ) (hr : 0 ≤ r) {z : J} (hz : Positive z) :
      Positive (r • z) := by
    obtain ⟨y, hy⟩ := hz
    refine ⟨Real.sqrt r • y, ?_⟩
    rw [hsmulL, hsmulR, smul_smul, Real.mul_self_sqrt hr, hy]
  have hzero : Positive (0 : J) := ⟨0, by simp⟩
  have hsumNonneg {x y : J} (hx : (0 : J) ≤ x) (hy : (0 : J) ≤ y) :
      (0 : J) ≤ x + y := by
    have h := OrderUnitSpace.add_le_add_left (0 : J) y hy x
    exact hx.trans (by simpa only [add_zero] using h)
  have hposadd {x y : J} (hx : Positive x) (hy : Positive y) : Positive (x + y) := by
    apply (square_cone_selfdual (x + y)).2
    intro z hz
    rw [inner_add_left]
    exact add_nonneg ((square_cone_selfdual x).1 hx z hz)
      ((square_cone_selfdual y).1 hy z hz)
  have hclosed : IsClosed {x : J | Positive x} := by
    have heq : {x : J | Positive x} = ⋂ b : J, ⋂ (_ : Positive b),
        {x : J | 0 ≤ inner ℝ x b} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact square_cone_selfdual x
    rw [heq]
    exact isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_id.inner continuous_const)
  have hfeas (x : J) : (S x).Nonempty := by
    obtain ⟨r, hr, hrx⟩ := OrderUnitSpace.archimedean x
    obtain ⟨s, hs, hsx⟩ := OrderUnitSpace.archimedean (-x)
    have hxs : (0 : J) ≤ x + s • (OrderUnitSpace.ousUnit : J) := by
      have h := OrderUnitSpace.add_le_add_left (-x) (s • (OrderUnitSpace.ousUnit : J)) hsx x
      rwa [add_neg_cancel] at h
    have hru : (0 : J) ≤ r • (OrderUnitSpace.ousUnit : J) :=
      OrderUnitSpace.smul_nonneg' hr (OrderUnitSpace.ousUnit_nonneg (V := J))
    have hrs : (0 : J) ≤ s • (OrderUnitSpace.ousUnit : J) :=
      OrderUnitSpace.smul_nonneg' hs (OrderUnitSpace.ousUnit_nonneg (V := J))
    have hrx' : (0 : J) ≤ r • (OrderUnitSpace.ousUnit : J) - x :=
      OrderUnitSpace.sub_nonneg_of_le hrx
    have hp1le : (0 : J) ≤ x - (-(r + s) • (1 : J)) := by
      have hh := hsumNonneg hxs hru
      have heq : x + s • (OrderUnitSpace.ousUnit : J) + r • (OrderUnitSpace.ousUnit : J) =
          x - (-(r + s) • (1 : J)) := by module
      rw [← heq]
      exact hh
    have hp1 : Positive (x - (-(r + s) • (1 : J))) := (hpos _).mp hp1le
    have hp2le : (0 : J) ≤ (r + s) • (1 : J) - x := by
      have hh := hsumNonneg hrx' hrs
      have heq : r • (OrderUnitSpace.ousUnit : J) - x + s • (OrderUnitSpace.ousUnit : J) =
          (r + s) • (1 : J) - x := by module
      rw [← heq]
      exact hh
    have hp2 : Positive ((r + s) • (1 : J) - x) := (hpos _).mp hp2le
    refine ⟨r + s, ?_⟩
    change 0 ≤ r + s ∧ Below (-(r + s) • (1 : J)) x ∧ Below x ((r + s) • (1 : J))
    exact ⟨add_nonneg hr hs, hp1, hp2⟩
  have hclosedS (x : J) : IsClosed (S x) := by
    change IsClosed ({r : ℝ | 0 ≤ r} ∩
      ({r | Positive (x - (-r • (1 : J)))} ∩ {r | Positive (r • (1 : J) - x)}))
    refine isClosed_Ici.inter (IsClosed.inter ?_ ?_)
    · exact hclosed.preimage (by fun_prop)
    · exact hclosed.preimage (by fun_prop)
  have hattain (x : J) : ouNorm x ∈ S x := by
    unfold ouNorm
    exact (hclosedS x).csInf_mem (hfeas x) ⟨0, fun _ hr => hr.1⟩
  have hhalf (x : J) (r : ℝ) (hr : r ∈ S x) :
      r / 2 ∈ S ((1 / 2 : ℝ) • x) := by
    rcases hr with ⟨hr0, hp, hm⟩
    change Positive (x - (-(r : ℝ) • (1 : J))) at hp
    change Positive ((r : ℝ) • (1 : J) - x) at hm
    change 0 ≤ r / 2 ∧
      Below (-(r / 2) • (1 : J)) ((1 / 2 : ℝ) • x) ∧
      Below ((1 / 2 : ℝ) • x) ((r / 2) • (1 : J))
    refine ⟨by positivity, ?_, ?_⟩
    · change Positive ((1 / 2 : ℝ) • x - (-(r / 2) • (1 : J)))
      have heq : (1 / 2 : ℝ) • x - (-(r / 2) • (1 : J)) =
          (1 / 2 : ℝ) • (x - (-(r : ℝ) • (1 : J))) := by module
      rw [heq]
      exact hscale (1 / 2) (by norm_num) hp
    · change Positive ((r / 2) • (1 : J) - (1 / 2 : ℝ) • x)
      have heq : (r / 2) • (1 : J) - (1 / 2 : ℝ) • x =
          (1 / 2 : ℝ) • ((r : ℝ) • (1 : J) - x) := by module
      rw [heq]
      exact hscale (1 / 2) (by norm_num) hm
  have hhalfNorm (x : J) : ouNorm ((1 / 2 : ℝ) • x) ≤ ouNorm x / 2 := by
    change sInf (S ((1 / 2 : ℝ) • x)) ≤ ouNorm x / 2
    exact csInf_le ⟨0, fun _ hr => hr.1⟩ (hhalf x (ouNorm x) (hattain x))
  have hunitSq : (1 : J) * 1 = 1 := EuclideanJordanAlgebra.one_mul (1 : J)
  have hone : IsEffect (1 : J) := ⟨⟨1, hunitSq⟩, ⟨0, by simp⟩⟩
  have hunitPos : Positive (1 : J) := ⟨1, hunitSq⟩
  have hunitFeas : (1 : ℝ) ∈ S (1 : J) := by
    change 0 ≤ (1 : ℝ) ∧ Positive ((1 : J) - (-(1 : ℝ) • (1 : J))) ∧
      Positive ((1 : ℝ) • (1 : J) - (1 : J))
    refine ⟨by norm_num, ?_, ?_⟩
    · have heq : (1 : J) - (-(1 : ℝ) • (1 : J)) = (2 : ℝ) • (1 : J) := by module
      rw [heq]
      exact hscale 2 (by norm_num) hunitPos
    · have heq : (1 : ℝ) • (1 : J) - (1 : J) = 0 := by module
      rw [heq]
      exact hzero
  have hunitNorm : ouNorm (1 : J) ≤ 1 := by
    unfold ouNorm
    exact csInf_le ⟨0, fun _ hr => hr.1⟩ hunitFeas
  have hAFeas : (1 : ℝ) ∈ S a := by
    change 0 ≤ (1 : ℝ) ∧ Positive (a - (-(1 : ℝ) • (1 : J))) ∧
      Positive ((1 : ℝ) • (1 : J) - a)
    refine ⟨by norm_num, ?_, ?_⟩
    · have heq : a - (-(1 : ℝ) • (1 : J)) = a + 1 := by module
      rw [heq]
      exact hposadd ha.1 hunitPos
    · have h : Positive ((1 : J) - a) := ha.2
      simpa only [one_smul] using h
  let T : J →L[ℝ] J := leftMap P a
  have hT1 : T 1 = a := by
    dsimp [T]
    rw [(leftMap_spec P a ha).1 1 hone]
    exact (zero_unit P a 1 ha hone).2.2.1
  have hnormBound (x : J) (hx : ouNorm x ≤ 1) : ouNorm (T x) ≤ ouNorm a := by
    have hhalfBound : ouNorm ((1 / 2 : ℝ) • x) ≤ 1 / 2 := by
      exact (hhalfNorm x).trans (by nlinarith)
    let e : J := (1 / 2 : ℝ) • (1 : J) + (1 / 2 : ℝ) • x
    have he : IsEffect e := by
      simpa [e] using (SequentialRules.span (J := J)).1 ((1 / 2 : ℝ) • x) hhalfBound
    have hTe : T e = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • T x := by
      simp [e, map_add, map_smul, hT1]
    have hcomp : (1 : J) - e = (1 / 2 : ℝ) • (1 : J) - (1 / 2 : ℝ) • x := by
      dsimp [e]
      module
    have hTc : T ((1 : J) - e) = (1 / 2 : ℝ) • a - (1 / 2 : ℝ) • T x := by
      rw [hcomp, map_sub, map_smul, map_smul, hT1]
    have hTePos : Positive (T e) := (leftMap_spec P a ha).2.1 e he.1
    have hTcPos : Positive (T ((1 : J) - e)) := (leftMap_spec P a ha).2.1 _ he.2
    have hplus : Positive (a + T x) := by
      have heq : (2 : ℝ) • T e = a + T x := by rw [hTe]; module
      rw [← heq]
      exact hscale 2 (by norm_num) hTePos
    have hminus : Positive (a - T x) := by
      have heq : (2 : ℝ) • T ((1 : J) - e) = a - T x := by rw [hTc]; module
      rw [← heq]
      exact hscale 2 (by norm_num) hTcPos
    have hTxFeas (r : ℝ) (hr : r ∈ S a) : r ∈ S (T x) := by
      rcases hr with ⟨hr0, _, hrhi⟩
      change Positive (r • (1 : J) - a) at hrhi
      refine ⟨hr0, ?_, ?_⟩
      · change Positive (T x - (-(r : ℝ) • (1 : J)))
        have heq : T x - (-(r : ℝ) • (1 : J)) = (T x + a) + (r • (1 : J) - a) := by
          module
        rw [heq]
        have hplus' : Positive (T x + a) := by simpa [add_comm] using hplus
        exact hposadd hplus' hrhi
      · change Positive ((r : ℝ) • (1 : J) - T x)
        have heq : (r : ℝ) • (1 : J) - T x = (a - T x) + (r • (1 : J) - a) := by
          abel
        rw [heq]
        exact hposadd hminus hrhi
    change sInf (S (T x)) ≤ sInf (S a)
    apply le_csInf ⟨1, hAFeas⟩
    intro r hr
    exact csInf_le ⟨0, fun _ hs => hs.1⟩ (hTxFeas r hr)
  have hmem : ouNorm a ∈ {r : ℝ | ∃ x : J, ouNorm x ≤ 1 ∧
      r = ouNorm (leftMap P a x)} := by
    refine ⟨1, hunitNorm, ?_⟩
    simpa [T] using (congrArg ouNorm hT1).symm
  have hupper (r : ℝ) (hr : r ∈ {r : ℝ | ∃ x : J, ouNorm x ≤ 1 ∧
      r = ouNorm (leftMap P a x)}) : r ≤ ouNorm a := by
    rcases hr with ⟨x, hx, rfl⟩
    exact hnormBound x hx
  have hbounded : BddAbove {r : ℝ | ∃ x : J, ouNorm x ≤ 1 ∧
      r = ouNorm (leftMap P a x)} := ⟨ouNorm a, hupper⟩
  apply le_antisymm
  · apply csSup_le ⟨_, hmem⟩
    exact hupper
  · exact le_csSup hbounded hmem

/-- lem:continuity. Pass from S2 on an effect basis to operator continuity. -/
theorem continuity (P : SequentialProduct J) : ContinuousOn (leftMap P) {a | IsEffect a} := by
  rw [continuousOn_clm_apply]
  have hsp (b : J) (hb : IsEffect b) :
      ContinuousOn (fun a : J => P.sp a b) {a | IsEffect a} := by
    intro a ha
    rw [ContinuousWithinAt]
    apply Filter.tendsto_iff_seq_tendsto.mpr
    intro u hu
    have hua : Filter.Tendsto u Filter.atTop (nhds a) := hu.mono_right nhdsWithin_le_nhds
    have hevent : ∀ᶠ n in Filter.atTop, IsEffect (u n) := by
      filter_upwards [hu.eventually self_mem_nhdsWithin] with n hn
      exact hn
    have hin : Filter.Tendsto (fun n => ouNorm (u n - a)) Filter.atTop (nhds 0) :=
      (SequentialRules.order_norm_topology u a).2 hua
    have hnonneg (z : J) : 0 ≤ ouNorm z := by
      change 0 ≤ sInf {r : ℝ | 0 ≤ r ∧ Below (-r • (1 : J)) z ∧ Below z (r • (1 : J))}
      exact Real.sInf_nonneg fun r hr => hr.1
    have hout : Filter.Tendsto (fun n => ouNorm (P.sp (u n) b - P.sp a b)) Filter.atTop (nhds 0) := by
      apply tendsto_order.mpr
      constructor
      · intro c hc
        filter_upwards with n
        exact lt_of_lt_of_le hc (hnonneg _)
      · intro ε hε
        obtain ⟨δ, hδ, hbound⟩ := P.S2 b hb a ha ε hε
        have hsmall : ∀ᶠ n in Filter.atTop, ouNorm (u n - a) < δ :=
          (tendsto_order.mp hin).2 δ hδ
        filter_upwards [hevent, hsmall] with n hn hdist
        exact hbound (u n) hn hdist
    have hlim : Filter.Tendsto (fun n => P.sp (u n) b) Filter.atTop (nhds (P.sp a b)) :=
      (SequentialRules.order_norm_topology (fun n => P.sp (u n) b) (P.sp a b)).1 hout
    exact hlim
  intro x
  have hxspan : x ∈ Submodule.span ℝ {b : J | IsEffect b} := by
    rw [SequentialRules.span.2]
    exact Submodule.mem_top
  refine Submodule.span_induction
    (p := fun y _ => ContinuousOn (fun a : J => leftMap P a y) {a | IsEffect a})
    ?_ ?_ ?_ ?_ hxspan
  · intro y hy
    exact (hsp y hy).congr fun a ha => (leftMap_spec P a ha).1 y hy
  · simpa only [ContinuousLinearMap.map_zero] using
      (continuousOn_const : ContinuousOn (fun _ : J => (0 : J)) {a | IsEffect a})
  · intro y z _ _ hy hz
    have hpair : ContinuousOn
        (fun a : J => (leftMap P a y, leftMap P a z)) {a | IsEffect a} := hy.prodMk hz
    have hadd : ContinuousOn (fun p : J × J => p.1 + p.2) Set.univ :=
      continuous_add.continuousOn
    have hcomp := hadd.comp hpair (by intro a ha; trivial)
    exact hcomp.congr fun a ha => (leftMap P a).map_add y z
  · intro r y _ hy
    exact (hy.const_smul r).congr fun a ha => by
      change (leftMap P a) (r • y) = r • (leftMap P a y)
      exact (leftMap P a).map_smul r y


end SequentialRules.Split
