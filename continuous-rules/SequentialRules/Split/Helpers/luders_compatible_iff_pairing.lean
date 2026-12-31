module

public import SequentialRules.PhysicsDefinitions

@[expose] public section


noncomputable section
open scoped BigOperators
open EuclideanJordan
namespace SequentialRules.Split.Helpers.Core

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

theorem luders_compatible_iff_pairing (a b : J) (ha : IsEffect a) (hb : IsEffect b) (h : Compatible luders a b) :
    inner ℝ (a * a) b = inner ℝ a (Q (sqrt b) a) := by
  classical
  have hsq (z : J) (hz : Positive z) : sqrt z * sqrt z = z := by
    let r := resolve z
    have hpos : IsSoS (jmulₗ J) z := by
      rw [isSoS_iff_exists_sq jmulₗ_comm jmulₗ_jordan jmulₗ_formallyReal
        jmulₗ_inner_assoc (1 : J) jmulₗ_one_mul]
      obtain ⟨x, hx⟩ := hz
      exact ⟨x, hx.symm⟩
    have hn (i : Fin r.n) : 0 ≤ r.eigenvalue i :=
      nonneg_coeff_of_isSoS jmulₗ_comm jmulₗ_jordan jmulₗ_inner_assoc
        r.frame.orthIdem.idem r.frame.orthIdem.orth r.equation hpos (r.frame.primitive i).ne_zero
    refine Eq.trans ?_ r.equation.symm
    change (∑ i, Real.sqrt (r.eigenvalue i) • r.frame.p i) *
      (∑ i, Real.sqrt (r.eigenvalue i) • r.frame.p i) = _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_smul_comm, Finset.sum_mul, Finset.sum_eq_single i]
    · rw [smul_mul_assoc, r.frame.orthIdem.idem i, smul_smul, Real.mul_self_sqrt (hn i)]
    · intro j _ hji
      rw [smul_mul_assoc, r.frame.orthIdem.orth j i hji, smul_zero]
    · simp
  have hsa := hsq a ha.1
  have hsb := hsq b hb.1
  -- In the two quadratic representations, the ordinary product terms cancel.
  have hprod : (2 : ℝ) • (sqrt a * (sqrt a * b)) = (2 : ℝ) • (sqrt b * (sqrt b * a)) := by
    simpa only [Compatible, luders, Q, hsa, hsb, mul_comm b a, sub_left_inj] using h
  have hleft := EuclideanJordanAlgebra.jordan (sqrt a) (sqrt a)
  rw [hsa, mul_comm a (sqrt a)] at hleft
  have hpair : inner ℝ a (sqrt a * (sqrt a * b)) = inner ℝ (a * a) b := by
    rw [← EuclideanJordanAlgebra.inner_assoc, ← EuclideanJordanAlgebra.inner_assoc, hleft]
  rw [Q, hsb, ← hprod, inner_sub_right, real_inner_smul_right, hpair, mul_comm b a,
    ← EuclideanJordanAlgebra.inner_assoc a a b, two_mul, add_sub_cancel_right]

end SequentialRules.Split.Helpers.Core
