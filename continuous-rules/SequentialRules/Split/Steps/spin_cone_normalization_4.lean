module

public import SequentialRules.Lib.Established


@[expose] public section

noncomputable section
open EuclideanJordan
namespace SequentialRules.ProofSupply

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

/-- A concrete normalization_cn4; no choice of a positive-cone extension is assumed. -/
def normalization_cn4 (x : J) : ℝ := max 1 (ouNorm x)

/-- Extend the left map using the order-unit normalization_cn4. -/
def coneLeft_4 (P : SequentialProduct J) (x : J) : J →L[ℝ] J :=
  normalization_cn4 x • leftMap P ((normalization_cn4 x)⁻¹ • x)


-- sec:spin-nec.
-- Use the effect bound to set the admissible denominator to one.
theorem spin_cone_normalization_4 (P : SequentialProduct J)
    (hn : ∀ x : J, StrictPositive x → ∀ s : ℝ, 0 < s → ouNorm x ≤ s →
      coneLeft_4 P x = s • leftMap P (s⁻¹ • x))
    (x : J) (hx : StrictPositive x) (he : IsEffect x) :
    coneLeft_4 P x = leftMap P x := by
  have hadd {a b : J} (ha : Positive a) (hb : Positive b) : Positive (a + b) := by
    apply (square_cone_selfdual (a + b)).2
    intro z hz
    rw [inner_add_left]
    exact add_nonneg ((square_cone_selfdual a).1 ha z hz)
      ((square_cone_selfdual b).1 hb z hz)
  have hone : Positive (1 : J) := ⟨1, EuclideanJordanAlgebra.one_mul 1⟩
  have hleft : Below (-(1 : ℝ) • (1 : J)) x := by
    simpa [Below] using hadd he.1 hone
  have hmem : 1 ∈ {r : ℝ | 0 ≤ r ∧ Below (-r • (1 : J)) x ∧ Below x (r • (1 : J))} := by
    change 0 ≤ (1 : ℝ) ∧ Below (-(1 : ℝ) • (1 : J)) x ∧ Below x ((1 : ℝ) • (1 : J))
    refine ⟨by norm_num, hleft, ?_⟩
    simpa using he.2
  have hnorm : ouNorm x ≤ 1 := by
    change sInf {r : ℝ | 0 ≤ r ∧ Below (-r • (1 : J)) x ∧ Below x (r • (1 : J))} ≤ 1
    exact csInf_le ⟨0, fun r hr => hr.1⟩ hmem
  calc
    coneLeft_4 P x = 1 • leftMap P (1⁻¹ • x) := hn x hx 1 (by norm_num) hnorm
    _ = leftMap P x := by simp

end SequentialRules.ProofSupply
