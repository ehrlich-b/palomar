module

public import SequentialRules.PhysicsDefinitions


@[expose] public section

noncomputable section
open scoped BigOperators
open EuclideanJordan
namespace SequentialRules.Split.Helpers.Core

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

theorem spin_generator_formula_scalar (P : SequentialProduct J) {d : ℕ} (M : SpinModel J d) (A : AxisField d) (a b : J)
    (ha : IsEffect a) (hb : IsEffect b) (hs : (M.equiv a).2 = 0) :
    P.sp a b = spinOn M A a b := by
  classical
  let r := (M.equiv a).1
  have ha' : a = r • (1 : J) := by
    apply M.equiv.injective
    rw [map_smul, M.unit]
    exact Prod.ext (by simp [r, spinUnit]) (by simpa [spinUnit] using hs)
  rw [show spinOn M A a b = r • b by simp [r, spinOn, spinProduct, hs]]
  have hfst {x : J} (hx : Positive x) : 0 ≤ (M.equiv x).1 := by
    obtain ⟨y, rfl⟩ := hx
    rw [M.mul]
    exact add_nonneg (mul_self_nonneg _) real_inner_self_nonneg
  have hr0 : 0 ≤ r := hfst ha.1
  have hr1 : r ≤ 1 := by
    have h := hfst ha.2
    rw [map_sub, M.unit] at h
    exact sub_nonneg.mp h
  have hsos (x : J) : IsSoS (jmulₗ J) x ↔ Positive x := by
    rw [isSoS_iff_exists_sq jmulₗ_comm jmulₗ_jordan jmulₗ_formallyReal
      jmulₗ_inner_assoc (1 : J) jmulₗ_one_mul]
    exact exists_congr fun _ => eq_comm
  have hz : Positive (0 : J) := ⟨0, zero_mul 0⟩
  have ho : Positive (1 : J) := ⟨1, EuclideanJordanAlgebra.one_mul 1⟩
  have hzero : IsEffect (0 : J) := ⟨hz, by simpa only [Below, sub_zero] using ho⟩
  have hone : IsEffect (1 : J) := ⟨ho, by simpa only [Below, sub_self] using hz⟩
  have hcompl {x : J} (hx : IsEffect x) : IsEffect (1 - x) :=
    ⟨hx.2, by simpa only [Below, sub_sub_cancel] using hx.1⟩
  have hscale {x : J} (hx : IsEffect x) : IsEffect (r • x) := by
    refine ⟨(hsos _).mp (((hsos _).mpr hx.1).smul hr0), ?_⟩
    change Positive (1 - r • x)
    rw [show (1 : J) - r • x = (1 - r) • (1 : J) + r • ((1 : J) - x) by module]
    exact (hsos _).mp ((((hsos _).mpr ho).smul (sub_nonneg.mpr hr1)).add
      (((hsos _).mpr hx.2).smul hr0))
  have hagree {x y : J} (hx : IsEffect x) (hy : IsEffect y) :
      leftMap P x y = P.sp x y := (leftMap_spec P x hx).1 y hy
  have hright1 {x : J} (hx : IsEffect x) : P.sp x 1 = x := by
    have h0 : P.sp x 0 = 0 := by rw [← hagree hx hzero, map_zero]
    have h : Compatible P.sp x 0 := h0.trans (P.S4 x 0 hx hzero h0).symm
    simpa only [Compatible, sub_zero, P.S3 x hx] using P.S6_compl x 0 hx hzero h
  have hright_smul {x y : J} (hx : IsEffect x) (hy : IsEffect y) :
      P.sp x (r • y) = r • P.sp x y := by
    rw [← hagree hx (hscale hy), map_smul, hagree hx hy]
  have hbound {x y : J} (hx : IsEffect x) (hy : IsEffect y) :
      Positive (x - P.sp x y) := by
    simpa only [map_sub, hagree hx hone, hagree hx hy, hright1 hx] using
      (leftMap_spec P x hx).2.1 (1 - y) hy.2
  have hmul_one (x : J) : x * 1 = x :=
    (EuclideanJordanAlgebra.mul_comm x 1).trans (EuclideanJordanAlgebra.one_mul x)
  have hpair {e x : J} (he : e * e = e) (hx : Positive x) : 0 ≤ inner ℝ x e := by
    obtain ⟨y, rfl⟩ := hx
    rw [real_inner_comm, ← EuclideanJordanAlgebra.inner_assoc']
    exact inner_mul_self_nonneg_of_idem jmulₗ_comm jmulₗ_jordan jmulₗ_inner_assoc he y
  have hrorth {x y : J} (hx : IsEffect x) (hy : IsEffect y) (hxy : P.sp x y = 0) :
      Compatible P.sp x (r • y) := by
    have h : P.sp x (r • y) = 0 := by rw [hright_smul hx hy, hxy, smul_zero]
    exact h.trans (P.S4 x (r • y) hx (hscale hy) h).symm
  -- An idempotent and its complement have disjoint positive intervals.
  have hsharp {p : J} (hp : p * p = p) : leftMap P a p = r • p := by
    let c : J := 1 - p
    have hc : c * c = c := by
      simp only [c, sub_mul, mul_sub, EuclideanJordanAlgebra.one_mul, hmul_one, hp,
        sub_self, sub_zero]
    have hpE : IsEffect p := ⟨⟨p, hp⟩, ⟨c, hc⟩⟩
    have hcE : IsEffect c := hcompl hpE
    have hip : inner ℝ p c = 0 := by
      rw [← hmul_one c, ← EuclideanJordanAlgebra.inner_assoc,
        EuclideanJordanAlgebra.mul_comm c p]
      simp only [c, mul_sub, hmul_one, hp, sub_self, inner_zero_left]
    have hsum : p + c = 1 := by simp [c, add_comm p]
    have hcompat : P.sp p c = P.sp c p := P.S6_compl p p hpE hpE rfl
    have hpc0 : P.sp p c = 0 := by
      have hl := hpair hp (hbound hcE hpE)
      have hr := hpair hc (hbound hpE hcE)
      simp only [← hcompat, inner_sub_left, real_inner_comm p c, hip] at hl
      simp only [inner_sub_left, hip] at hr
      have hxu : inner ℝ (P.sp p c) (1 : J) ≤ 0 := by
        rw [← hsum, inner_add_right]
        linarith
      obtain ⟨y, hy⟩ := (P.closed p c hpE hcE).1
      rw [← hy, EuclideanJordanAlgebra.inner_assoc, hmul_one] at hxu
      rw [← hy, inner_self_eq_zero.mp (le_antisymm hxu real_inner_self_nonneg), zero_mul]
    have hsc := hrorth hpE hcE hpc0
    have hsp : Compatible P.sp p (r • p) := by
      have h := hrorth hcE hpE (hcompat.symm.trans hpc0)
      have h' := P.S6_compl (r • p) c (hscale hpE) hcE h.symm
      simpa only [Compatible, c, sub_sub_cancel] using h'.symm
    have hsa : r • p + r • c = a := by rw [← smul_add, hsum, ← ha']
    have hpa := P.S6_sum p (r • p) (r • c) hpE (hscale hpE) (hscale hcE)
      (hsa.symm ▸ ha) hsp hsc
    rw [hsa] at hpa
    change P.sp p a = P.sp a p at hpa
    rw [hagree ha hpE, ← hpa, ha', hright_smul hpE hone, hright1 hpE]
  obtain ⟨n, p, l, hp, _, h⟩ := spectral_resolution_complete' b
  rw [← hagree ha hb, h, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, hsharp (hp.idem i), smul_comm (l i) r (p i)]

end SequentialRules.Split.Helpers.Core
