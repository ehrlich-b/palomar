module

public import SequentialRules.Lib.Established
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import EuclideanJordan.TraceForm


@[expose] public section

noncomputable section
open scoped BigOperators ComplexOrder
open EuclideanJordan

namespace SequentialRules.ProofSupply.spin_s4_helpers

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]


/-- If the spin product of two effects is zero, the product in reverse order is zero. -/
theorem spin_s4 {d : ℕ} (A : AxisField d) (a b : Spin d) (ha : spinEffect a) (hb : spinEffect b) (h : spinProduct A a b = 0) : spinProduct A b a = 0 := by
  rcases a with ⟨s, x⟩
  rcases b with ⟨t, y⟩
  have hax : ‖x‖ ≤ s := by simpa [spinPositive] using ha.1
  have hby : ‖y‖ ≤ t := by simpa [spinPositive] using hb.1
  have hsnonneg : 0 ≤ s := le_trans (norm_nonneg x) hax
  have htnonneg : 0 ≤ t := le_trans (norm_nonneg y) hby
  by_cases hs : s = 0
  · have hx : x = 0 := norm_eq_zero.mp (le_antisymm (by simpa [hs] using hax) (norm_nonneg x))
    subst s
    simp [spinProduct, hx]
  · by_cases ht : t = 0
    · have hy : y = 0 := norm_eq_zero.mp (le_antisymm (by simpa [ht] using hby) (norm_nonneg y))
      subst t
      simp [spinProduct, hy]
    · have hspos : 0 < s := lt_of_le_of_ne hsnonneg (Ne.symm hs)
      have htpos : 0 < t := lt_of_le_of_ne htnonneg (Ne.symm ht)
      have hscalar : s * t + inner ℝ x y = 0 := by
        have hh := congrArg Prod.fst h
        by_cases hx : x = 0 <;> simpa [spinProduct, hx] using hh
      have hlow : s * t ≤ ‖x‖ * ‖y‖ := by
        have hi := (abs_le.mp (abs_real_inner_le_norm x y)).1
        linarith
      have hup : ‖x‖ * ‖y‖ ≤ s * t :=
        mul_le_mul hax hby (norm_nonneg y) (le_trans (norm_nonneg x) hax)
      have hprod : ‖x‖ * ‖y‖ = s * t := le_antisymm hup hlow
      have hxtle : ‖x‖ * t ≤ s * t := mul_le_mul_of_nonneg_right hax htnonneg
      have hxtge : s * t ≤ ‖x‖ * t := by
        calc
          s * t = ‖x‖ * ‖y‖ := hprod.symm
          _ ≤ ‖x‖ * t := mul_le_mul_of_nonneg_left hby (norm_nonneg x)
      have hxt : ‖x‖ * t = s * t := le_antisymm hxtle hxtge
      have hnx : ‖x‖ = s := by
        by_contra hn
        have hlt : ‖x‖ < s := lt_of_le_of_ne hax hn
        have hlt' := mul_lt_mul_of_pos_right hlt htpos
        rw [hxt] at hlt'
        exact (lt_irrefl _ hlt')
      have hst : s * ‖y‖ = s * t := by simpa [hnx] using hprod
      have hny : ‖y‖ = t := by
        by_contra hn
        have hlt : ‖y‖ < t := lt_of_le_of_ne hby hn
        have hlt' := mul_lt_mul_of_pos_left hlt hspos
        rw [hst] at hlt'
        exact (lt_irrefl _ hlt')
      have hinner : inner ℝ x y = -(s * t) := by linarith
      have hsq : ‖t • x + s • y‖ ^ 2 = 0 := by
        rw [norm_add_sq_real]
        simp only [norm_smul, Real.norm_eq_abs, abs_of_pos htpos, abs_of_pos hspos,
          real_inner_smul_left, real_inner_smul_right]
        simp only [hnx, hny, hinner]
        ring
      have hsum : t • x + s • y = 0 := by
        apply norm_eq_zero.mp
        have hz : ‖t • x + s • y‖ = 0 := by
          nlinarith [sq_nonneg ‖t • x + s • y‖]
        exact hz
      let v : Vec d := s⁻¹ • x
      have hv : ‖v‖ = 1 := by
        dsimp [v]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hspos), hnx]
        simp [hspos.ne']
      have hxrep : x = s • v := by
        dsimp [v]
        simp [smul_smul, hspos.ne']
      have hsum' : s • (t • v + y) = 0 := by
        calc
          s • (t • v + y) = (s * t) • v + s • y := by rw [smul_add, smul_smul]
          _ = t • (s • v) + s • y := by module
          _ = t • x + s • y := by rw [hxrep]
          _ = 0 := hsum
      have htvy : t • v + y = 0 := (smul_eq_zero.mp hsum').resolve_left hspos.ne'
      have hyrep : y = -(t • v) := eq_neg_of_add_eq_zero_left (by simpa [add_comm] using htvy)
      have hbRep : (t, y) = (2 * t) • spinAtom (-v) := by
        apply Prod.ext
        · change t = (2 * t) * (1 / 2 : ℝ)
          ring
        · change y = (2 * t) • ((1 / 2 : ℝ) • (-v))
          rw [hyrep, ← smul_neg, smul_smul]
          congr 1
          ring
      have hneg : inner ℝ (-v) v = -1 := by
        rw [inner_neg_left, real_inner_self_eq_norm_sq, hv]
        norm_num
      have hcoef : s + inner ℝ (-v) x = 0 := by
        rw [hxrep, real_inner_smul_right, hneg]
        ring
      have hcoef' : (2 * t) * ((s, x).1 + inner ℝ (-v) (s, x).2) = 0 := by
        change (2 * t) * (s + inner ℝ (-v) x) = 0
        rw [hcoef]
        ring
      rw [hbRep, spin_singular_formula A (-v) (by simpa using hv) (2 * t) (by positivity) (s, x)]
      rw [hcoef']
      simp


end SequentialRules.ProofSupply.spin_s4_helpers
