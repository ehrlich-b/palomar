module

public import SequentialRules.Lib.Established


@[expose] public section

noncomputable section
open EuclideanJordan
namespace SequentialRules.ProofSupply

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

/-- A concrete normalization_fg2; no choice of a positive-cone extension is assumed. -/
def normalization_fg2 (x : J) : ℝ := max 1 (ouNorm x)

/-- Extend the left map using the order-unit normalization_fg2. -/
def coneLeft_fg2 (P : SequentialProduct J) (x : J) : J →L[ℝ] J :=
  normalization_fg2 x • leftMap P ((normalization_fg2 x)⁻¹ • x)

/-- Comparison on the interior of the cone, using the original Jordan Q. -/
def coneTheta_2 (P : SequentialProduct J) (x y : J) : J :=
  Q (inverseSqrt x) (coneLeft_fg2 P x y)

/-- Diagonal data in a fixed spin frame; eigenvalues need not be ordered. -/
def frameElement_fg2 {d : ℕ} (M : SpinModel J d) (v : Vec d) (lp lm : ℝ) : J :=
  M.equiv.symm (lp • spinAtom v + lm • spinAtom (-v))


-- sec:spin-nec.
-- Rescale the canonical frame with eigenvalues (exp s,1) by the second eigenvalue.
theorem spin_frame_group_2 (P : SequentialProduct J) {d : ℕ} (M : SpinModel J d) (v : sphere d)
    (O : ℝ → (Vec d →L[ℝ] Vec d))
    (hO : ∀ s : ℝ, ∀ y : J,
      M.equiv (coneTheta_2 P (frameElement_fg2 M v.val (Real.exp s) 1) y) =
        ((M.equiv y).1, O s (M.equiv y).2))
    (hs : ∀ x : J, StrictPositive x → ∀ c : ℝ, 0 < c →
      ∀ y, coneTheta_2 P (c • x) y = coneTheta_2 P x y) :
    ∀ lp lm : ℝ, 0 < lp → 0 < lm → ∀ y : J,
      M.equiv (coneTheta_2 P (frameElement_fg2 M v.val lp lm) y) =
        ((M.equiv y).1, O (Real.log (lp / lm)) (M.equiv y).2) := by
  intro lp lm hlp hlm y
  let s : ℝ := Real.log (lp / lm)
  have hratio : 0 < lp / lm := div_pos hlp hlm
  have hexp : Real.exp s = lp / lm := Real.exp_log hratio
  let p : J := M.equiv.symm (spinAtom v.val)
  let q : J := M.equiv.symm (spinAtom (-v.val))
  let x : J := frameElement_fg2 M v.val (Real.exp s) 1
  have hx : StrictPositive x := by
    let e : ℝ := min (Real.exp s) 1 / 2
    have hepos : 0 < e := by
      dsimp [e]
      positivity
    have heexp : e < Real.exp s := by
      dsimp [e]
      have hmin : min (Real.exp s) 1 ≤ Real.exp s := min_le_left _ _
      have hminpos : 0 < min (Real.exp s) 1 := lt_min (Real.exp_pos s) (by norm_num)
      linarith
    have heone : e < 1 := by
      dsimp [e]
      have hmin : min (Real.exp s) 1 ≤ 1 := min_le_right _ _
      have hminpos : 0 < min (Real.exp s) 1 := lt_min (Real.exp_pos s) (by norm_num)
      linarith
    let z : J := Real.sqrt (Real.exp s - e) • p + Real.sqrt (1 - e) • q
    have hspin (a b : ℝ) :
        spinMul (a • spinAtom v.val + b • spinAtom (-v.val))
          (a • spinAtom v.val + b • spinAtom (-v.val)) =
        a ^ 2 • spinAtom v.val + b ^ 2 • spinAtom (-v.val) := by
      have hvec (a b : ℝ) :
          a • (1 / 2 : ℝ) • v.val + -(b • (1 / 2 : ℝ) • v.val) =
            ((a - b) / 2) • v.val := by
        module
      have hnormsq (a b : ℝ) :
          ‖a • (1 / 2 : ℝ) • v.val + -(b • (1 / 2 : ℝ) • v.val)‖ ^ 2 =
            ((a - b) / 2) ^ 2 := by
        rw [hvec a b, norm_smul, Real.norm_eq_abs, v.property, mul_one, sq_abs]
      apply Prod.ext
      · simp [spinMul, spinAtom]
        rw [show ‖a • (2 : ℝ)⁻¹ • v.val + -(b • (2 : ℝ)⁻¹ • v.val)‖ ^ 2 =
          ((a - b) / 2) ^ 2 by simpa using hnormsq a b]
        ring
      · simp [spinMul, spinAtom]
        module
    have hz : z * z = x - e • (1 : J) := by
      apply M.equiv.injective
      rw [M.mul]
      simp only [map_sub, map_smul]
      simp only [z, map_add, map_smul, p, q, M.equiv.apply_symm_apply,
        x, frameElement_fg2, map_add, map_smul, M.unit]
      rw [hspin]
      rw [Real.sq_sqrt (le_of_lt (sub_pos.mpr heexp)),
        Real.sq_sqrt (le_of_lt (sub_pos.mpr heone))]
      rw [(spin_atoms v.val v.property).2.2.symm]
      module
    exact ⟨e, hepos, by
      change Positive (x - e • (1 : J))
      exact ⟨z, hz⟩⟩
  have hframe : frameElement_fg2 M v.val lp lm = lm • x := by
    apply M.equiv.injective
    simp only [frameElement_fg2, x, M.equiv.map_smul,
      M.equiv.apply_symm_apply]
    rw [hexp]
    simp only [smul_add, smul_smul, one_smul]
    have hc : lm * (lp / lm) = lp := by
      field_simp [ne_of_gt hlm]
    rw [hc]
  have hscale := hs x hx lm hlm y
  rw [hframe, hscale]
  exact hO s y

end SequentialRules.ProofSupply
