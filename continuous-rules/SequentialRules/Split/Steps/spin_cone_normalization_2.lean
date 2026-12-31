module

public import SequentialRules.Lib.Established


@[expose] public section

noncomputable section
open EuclideanJordan
namespace SequentialRules.ProofSupply

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

/-- A concrete normalization_cn2; no choice of a positive-cone extension is assumed. -/
def normalization_cn2 (x : J) : ℝ := max 1 (ouNorm x)

/-- Extend the left map using the order-unit normalization_cn2. -/
def coneLeft_2 (P : SequentialProduct J) (x : J) : J →L[ℝ] J :=
  normalization_cn2 x • leftMap P ((normalization_cn2 x)⁻¹ • x)


-- sec:spin-nec.
-- Compare the admissible denominators s and c*s.
theorem spin_cone_normalization_2 (P : SequentialProduct J)
    (hn : ∀ x : J, StrictPositive x → ∀ s : ℝ, 0 < s → ouNorm x ≤ s →
      coneLeft_2 P x = s • leftMap P (s⁻¹ • x))
    (x : J) (hx : StrictPositive x) (c : ℝ) (hc : 0 < c) :
    coneLeft_2 P (c • x) = c • coneLeft_2 P x := by
  have hsmulL (r : ℝ) (a b : J) : (r • a) * b = r • (a * b) := by
    exact smul_mul_assoc r a b
  have hcomm (a b : J) : a * b = b * a := by
    exact mul_comm a b
  have hsmulR (r : ℝ) (a b : J) : a * (r • b) = r • (a * b) := by
    rw [hcomm a (r • b), hsmulL, hcomm b a]
  have hscale (r : ℝ) (hr : 0 ≤ r) {y : J} (hy : Positive y) :
      Positive (r • y) := by
    obtain ⟨z, rfl⟩ := hy
    refine ⟨Real.sqrt r • z, ?_⟩
    calc
      (Real.sqrt r • z) * (Real.sqrt r • z) =
          Real.sqrt r • (Real.sqrt r • (z * z)) := by rw [hsmulL, hsmulR]
      _ = r • (z * z) := by rw [smul_smul, Real.mul_self_sqrt hr]
  have hxorig := hx
  rcases hx with ⟨ε, hε, hbelow⟩
  have hbelow' : Below ((c * ε) • (1 : J)) (c • x) := by
    change Positive (c • x - (c * ε) • (1 : J))
    have hpos : Positive (x - ε • (1 : J)) := hbelow
    have hscaled := hscale c hc.le hpos
    have heq : c • (x - ε • (1 : J)) = c • x - (c * ε) • (1 : J) := by
      simp [smul_sub, smul_smul]
    rw [← heq]
    exact hscaled
  have hcx : StrictPositive (c • x) := ⟨c * ε, mul_pos hc hε, hbelow'⟩
  have hn1 : 0 < normalization_cn2 x := by
    dsimp [normalization_cn2]
    exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let s : ℝ := max (normalization_cn2 x) (normalization_cn2 (c • x) / c)
  have hs : 0 < s := by
    dsimp [s]
    exact lt_of_lt_of_le hn1 (le_max_left _ _)
  have hsx : ouNorm x ≤ s := by
    have h₁ : ouNorm x ≤ normalization_cn2 x := le_max_right 1 (ouNorm x)
    have h₂ : normalization_cn2 x ≤ s := by
      dsimp [s]
      exact le_max_left _ _
    exact le_trans h₁ h₂
  have hcxnorm : ouNorm (c • x) ≤ c * s := by
    have h₁ : ouNorm (c • x) ≤ normalization_cn2 (c • x) := le_max_right 1 _
    have h₂ : normalization_cn2 (c • x) / c ≤ s := by
      dsimp [s]
      exact le_max_right _ _
    have h₃ : normalization_cn2 (c • x) ≤ c * s := by
      have h := (div_le_iff₀ hc).mp h₂
      simpa [mul_comm] using h
    exact le_trans h₁ h₃
  have h₁ := hn x hxorig s hs hsx
  have h₂ := hn (c • x) hcx (c * s) (mul_pos hc hs) hcxnorm
  have harg : (c * s)⁻¹ • (c • x) = s⁻¹ • x := by
    rw [smul_smul]
    apply congrArg (fun r : ℝ => r • x)
    field_simp [ne_of_gt hc, ne_of_gt hs]
  rw [h₂, h₁, harg, smul_smul]

end SequentialRules.ProofSupply
