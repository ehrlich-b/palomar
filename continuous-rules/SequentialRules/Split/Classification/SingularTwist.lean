module

public import SequentialRules.Split.Helpers.singular_twist_approximation
public import SequentialRules.Split.Helpers.singular_twist_product_limit
public import SequentialRules.Split.Helpers.singular_twist_factor_limit


@[expose] public section

noncomputable section

open EuclideanJordan
open SequentialRules.Split.Helpers.Core

namespace SequentialRules.Split

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

theorem singular_twist (P : SequentialProduct J) {n : ℕ} (M : ComplexModel J n) (t : ℝ) (h : ∀ a b, IsEffect a → StrictPositive a → IsEffect b → M.map (P.sp a b) = twistFactor M t a*M.map b*(twistFactor M t a).conjTranspose) : Twist M t P.sp := by
  intro a b ha hb
  obtain ⟨x, hx, hlim⟩ := singular_twist_approximation a ha
  have heffect (k : ℕ) := (hx k).1
  have hproduct := singular_twist_product_limit M P a b ha hb x heffect hlim
  have hfactor := singular_twist_factor_limit M t a b ha x heffect hlim
  have hterms : (fun k => M.map (P.sp (x k) b)) =
      fun k => twistFactor M t (x k) * M.map b * (twistFactor M t (x k)).conjTranspose :=
    funext fun k => h (x k) b (heffect k) (hx k).2 hb
  rw [← hterms] at hfactor
  exact tendsto_nhds_unique hproduct hfactor

end SequentialRules.Split
