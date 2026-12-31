module

public import SequentialRules.Lib.Established


@[expose] public section

noncomputable section
open EuclideanJordan
namespace SequentialRules.ProofSupply

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

/-- A concrete normalization_cn1; no choice of a positive-cone extension is assumed. -/
def normalization_cn1 (x : J) : ℝ := max 1 (ouNorm x)

/-- Extend the left map using the order-unit normalization_cn1. -/
def coneLeft_1 (P : SequentialProduct J) (x : J) : J →L[ℝ] J :=
  normalization_cn1 x • leftMap P ((normalization_cn1 x)⁻¹ • x)


-- sec:spin-nec.
-- Compare normalizations using the first-slot scalar law.
theorem spin_cone_normalization_1 (P : SequentialProduct J) (x : J) (hx : StrictPositive x)
    (s : ℝ) (hs : 0 < s) (hxs : ouNorm x ≤ s) :
    IsEffect (s⁻¹ • x) ∧ StrictPositive (s⁻¹ • x) ∧
      coneLeft_1 P x = s • leftMap P (s⁻¹ • x) := by
  have hsos (z : J) : IsSoS (jmulₗ J) z ↔ Positive z := by
    rw [isSoS_iff_exists_sq (jmulₗ_comm (J := J)) jmulₗ_jordan jmulₗ_formallyReal
      jmulₗ_inner_assoc (1 : J) jmulₗ_one_mul]
    exact exists_congr fun _ => eq_comm
  have hsmul {r : ℝ} (hr : 0 ≤ r) {z : J} (hz : Positive z) : Positive (r • z) :=
    (hsos _).mp (((hsos _).mpr hz).smul hr)
  have hadd {y z : J} (hy : Positive y) (hz : Positive z) : Positive (y + z) :=
    (hsos _).mp (((hsos _).mpr hy).add ((hsos _).mpr hz))
  have hone : Positive (1 : J) := ⟨1, EuclideanJordanAlgebra.one_mul 1⟩
  have hxpos : Positive x := by
    obtain ⟨ε, hε, hxε⟩ := hx
    change Positive (x - ε • (1 : J)) at hxε
    simpa only [sub_add_cancel] using hadd hxε (hsmul hε.le hone)
  have hbound : Below x (ouNorm x • (1 : J)) := by
    have hclosed : IsClosed {z : J | Positive z} := by
      have heq : {z : J | Positive z} = ⋂ b : J, ⋂ (_ : Positive b),
          {z : J | 0 ≤ inner ℝ z b} := by
        ext z
        simpa only [Set.mem_ofPred_eq, Set.mem_iInter] using square_cone_selfdual z
      rw [heq]
      exact isClosed_iInter fun b => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_id.inner continuous_const)
    let S : Set ℝ := {r | 0 ≤ r ∧ Below (-r • (1 : J)) x ∧ Below x (r • (1 : J))}
    have hSclosed : IsClosed S := by
      change IsClosed (Set.Ici 0 ∩ ({r : ℝ | Positive (x - (-r • (1 : J)))} ∩
        {r : ℝ | Positive (r • (1 : J) - x)}))
      exact isClosed_Ici.inter ((hclosed.preimage (by fun_prop)).inter
        (hclosed.preimage (by fun_prop)))
    have hSne : S.Nonempty := by
      let := orderUnitSpaceOfBilinear (jmulₗ J) (jmulₗ_comm (J := J))
        jmulₗ_jordan jmulₗ_formallyReal (1 : J) jmulₗ_one_mul
      obtain ⟨r, hr, hxr⟩ := OrderUnitSpace.archimedean x
      change IsSoS (jmulₗ J) (r • (1 : J) - x) at hxr
      refine ⟨r, hr, ?_, (hsos _).mp hxr⟩
      change Positive (x - (-r • (1 : J)))
      rw [neg_smul, sub_neg_eq_add]
      exact hadd hxpos (hsmul hr hone)
    exact (hSclosed.csInf_mem hSne ⟨0, fun _ hr => hr.1⟩).2.2
  have heffect (r : ℝ) (hr : 0 < r) (hxr : ouNorm x ≤ r) : IsEffect (r⁻¹ • x) := by
    refine ⟨hsmul (inv_pos.mpr hr).le hxpos, ?_⟩
    have hdiff : Positive (r • (1 : J) - x) := by
      change Positive (ouNorm x • (1 : J) - x) at hbound
      have h := hadd hbound (hsmul (sub_nonneg.mpr hxr) hone)
      rw [sub_smul, sub_add_sub_cancel'] at h
      exact h
    change Positive ((1 : J) - r⁻¹ • x)
    simpa only [smul_sub, smul_smul, inv_mul_cancel₀ hr.ne', one_smul] using
      hsmul (inv_pos.mpr hr).le hdiff
  refine ⟨heffect s hs hxs, ?_, ?_⟩
  · obtain ⟨ε, hε, hxε⟩ := hx
    refine ⟨s⁻¹ * ε, mul_pos (inv_pos.mpr hs) hε, ?_⟩
    change Positive (s⁻¹ • x - (s⁻¹ * ε) • (1 : J))
    rw [← smul_smul, ← smul_sub]
    exact hsmul (inv_pos.mpr hs).le hxε
  · have h1 : IsEffect (1 : J) := ⟨hone, by
        change Positive ((1 : J) - 1)
        rw [sub_self]
        exact ⟨0, by simp⟩⟩
    have hsp {a b : J} (ha : IsEffect a) (hb : IsEffect b) :
        P.sp a b = leftMap P a b :=
      ((leftMap_spec P a ha).1 b hb).symm
    have hunit {a : J} (ha : IsEffect a) : leftMap P a 1 = a :=
      (hsp ha h1).symm.trans (zero_unit P a 1 ha h1).2.2.1
    have hscale {q : ℝ} (hq : q ∈ Set.Icc 0 1) {a : J} (ha : IsEffect a) :
        IsEffect (q • a) := by
      refine ⟨hsmul hq.1 ha.1, ?_⟩
      change Positive ((1 : J) - q • a)
      have h := hadd (hsmul hq.1 ha.2) (hsmul (sub_nonneg.mpr hq.2) hone)
      convert h using 1
      module
    -- Scalar left maps act by scaling on each idempotent, hence on every element.
    have hscalar (q : ℝ) (hq : q ∈ Set.Icc 0 1) (y : J) :
        leftMap P (q • (1 : J)) y = q • y := by
      have hq1 := hscale hq h1
      have hzcomp {a b : J} (ha : IsEffect a) (hb : IsEffect b) (hz : P.sp a b = 0) :
          P.sp a (q • b) = P.sp (q • b) a := by
        have hbq := hscale hq hb
        have heq : P.sp a (q • b) = 0 := by
          rw [hsp ha hbq, map_smul, ← hsp ha hb, hz, smul_zero]
        exact heq.trans (P.S4 _ _ ha hbq heq).symm
      have hpfix (p : J) (hp : Idempotent p) : leftMap P (q • (1 : J)) p = q • p := by
        let c : J := 1 - p
        have hpc : p * c = 0 := by
          change p * p = p at hp
          change p * (1 - p) = 0
          rw [mul_sub, EuclideanJordanAlgebra.mul_comm p 1,
            EuclideanJordanAlgebra.one_mul, hp, sub_self]
        have hcp : c * p = 0 := (EuclideanJordanAlgebra.mul_comm _ _).trans hpc
        have hc : Idempotent c := by
          change c * (1 - p) = c
          rw [mul_sub, EuclideanJordanAlgebra.mul_comm c 1,
            EuclideanJordanAlgebra.one_mul, hcp, sub_zero]
        have hcc : (1 : J) - c = p := by simp [c]
        have hep : IsEffect p := ⟨⟨p, hp⟩, ⟨c, hc⟩⟩
        have hec : IsEffect c := ⟨⟨c, hc⟩, by rw [Below, hcc]; exact hep.1⟩
        have hcompat : P.sp p c = P.sp c p := P.S6_compl p p hep hep rfl
        have hu := zero_unit P p c hep hec
        have hz : P.sp p c = 0 := orth_idem p c _ hp hc hpc hu.2.2.2.1 hu.2.2.2.2 (by
          rw [hcompat]
          exact (zero_unit P c p hec hep).2.2.2.2)
        have hpq := hscale hq hep
        have hcq := hscale hq hec
        have hpqp : Compatible P.sp p (q • p) := by
          have h : P.sp (q • p) (1 - c) = P.sp (1 - c) (q • p) :=
            P.S6_compl _ _ hpq hec (hzcomp hec hep (hcompat.symm.trans hz)).symm
          simpa only [Compatible, hcc] using h.symm
        have hsum : q • p + q • c = q • (1 : J) := by
          rw [← smul_add, show p + c = 1 by dsimp [c]; abel]
        have hcomm : P.sp p (q • (1 : J)) = P.sp (q • (1 : J)) p := by
          have h := P.S6_sum p _ _ hep hpq hcq (by rwa [hsum]) hpqp (hzcomp hep hec hz)
          simpa only [Compatible, hsum] using h
        rw [← hsp hq1 hep, ← hcomm, hsp hep hq1, map_smul, hunit hep]
      obtain ⟨n, p, l, hp, _, hy⟩ := spectral_resolution_complete' y
      rw [hy, map_sum, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, hpfix (p i) (hp.idem i), smul_comm]
    have hhom {q : ℝ} (hq : q ∈ Set.Icc 0 1) {a : J} (ha : IsEffect a) :
        leftMap P (q • a) = q • leftMap P a := by
      have hq1 := hscale hq h1
      have hqa : P.sp (q • (1 : J)) a = q • a := (hsp hq1 ha).trans (hscalar q hq a)
      have haq : P.sp a (q • (1 : J)) = q • a := by
        rw [hsp ha hq1, map_smul, hunit ha]
      symm
      apply (leftMap_spec P _ (hscale hq ha)).2.2
      intro b hb
      have h := P.S5 (q • (1 : J)) a b hq1 ha hb (hqa.trans haq.symm)
      rw [hqa, hsp hq1 (P.closed a b ha hb), hscalar q hq] at h
      simpa only [smul_apply, ← hsp ha hb] using h
    -- Scale the effect with the smaller denominator down to the other one.
    have hcompare (r t : ℝ) (hr : 0 < r) (hrt : r ≤ t) (he : IsEffect (r⁻¹ • x)) :
        t • leftMap P (t⁻¹ • x) = r • leftMap P (r⁻¹ • x) := by
      have ht := hr.trans_le hrt
      have hq : r / t ∈ Set.Icc 0 1 := ⟨div_nonneg hr.le ht.le, (div_le_one₀ ht).mpr hrt⟩
      have harg : (r / t) • (r⁻¹ • x) = t⁻¹ • x := by
        rw [smul_smul, div_eq_mul_inv, mul_right_comm r t⁻¹ r⁻¹, mul_inv_cancel₀ hr.ne', one_mul]
      rw [← harg, hhom hq he, smul_smul, mul_comm t (r / t), div_mul_cancel₀ _ ht.ne']
    have hn : 0 < normalization_cn1 x := zero_lt_one.trans_le (le_max_left _ _)
    unfold coneLeft_1
    rcases le_total s (normalization_cn1 x) with h | h
    · exact hcompare s _ hs h (heffect s hs hxs)
    · exact (hcompare _ s hn h (heffect _ hn (le_max_right _ _))).symm
