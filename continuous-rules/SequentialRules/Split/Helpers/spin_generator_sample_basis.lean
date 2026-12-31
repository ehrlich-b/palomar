module

public import SequentialRules.PhysicsDefinitions


@[expose] public section

noncomputable section
open scoped BigOperators
open EuclideanJordan
namespace SequentialRules.Split.Helpers.Core

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

theorem spin_generator_sample_basis {d : ℕ} (O : sphere d → (Vec d →L[ℝ] Vec d)) (h : ∀ z, Continuous (fun v => O v z)) :
    Continuous O := by
  have hterm (i : Fin d) :
      Continuous (fun v : sphere d => (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight
        (O v (EuclideanSpace.single i 1))) := by
    let L : Vec d →ₗ[ℝ] (Vec d →L[ℝ] Vec d) :=
      { toFun := fun w => (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight w
        map_add' := fun x y => by ext z; simp [ContinuousLinearMap.smulRight_apply, smul_add]
        map_smul' := fun r x => by ext z; simp [ContinuousLinearMap.smulRight_apply]; ring }
    exact L.continuous_of_finiteDimensional.comp (h (EuclideanSpace.single i 1))
  have hsum : Continuous (fun v : sphere d =>
      ∑ i : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (O v (EuclideanSpace.single i 1))) :=
    continuous_finsetSum Finset.univ (fun i hi => hterm i)
  have hO (v : sphere d) : O v =
      ∑ i : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (O v (EuclideanSpace.single i 1)) := by
    apply ContinuousLinearMap.ext
    intro x
    calc
      O v x = O v (∑ i : Fin d, x i • EuclideanSpace.single i 1) := by
        congr 1
        simpa using (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x |>.symm
      _ = ∑ i : Fin d, x i • O v (EuclideanSpace.single i 1) := by simp
      _ = (∑ i : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight
          (O v (EuclideanSpace.single i 1))) x := by
        simp [ContinuousLinearMap.smulRight_apply]
  exact hsum.congr fun v => (hO v).symm

end SequentialRules.Split.Helpers.Core
