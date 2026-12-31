module

public import Mathlib.Analysis.Analytic.Uniqueness
public import SequentialRules.PhysicsDefinitions


@[expose] public section

noncomputable section
open scoped BigOperators
open EuclideanJordan
namespace SequentialRules.Split.Helpers.Core

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

theorem spin_generator_reversal_unique {d : ℕ} (B C : Vec d →L[ℝ] Vec d)
    (h : ∀ s : ℝ, NormedSpace.exp (s • C) = NormedSpace.exp (s • (-B))) : C = -B := by
  let A := Vec d →L[ℝ] Vec d
  let uC : ℝ →L[ℝ] A := (1 : ℝ →L[ℝ] ℝ).smulRight C
  let uB : ℝ →L[ℝ] A := (1 : ℝ →L[ℝ] ℝ).smulRight (-B)
  let pC := (NormedSpace.expSeries ℝ A).compContinuousLinearMap uC
  let pB := (NormedSpace.expSeries ℝ A).compContinuousLinearMap uB
  have hc : HasFPowerSeriesAt (fun s : ℝ => NormedSpace.exp (s • C)) pC 0 := by
    have hbase : HasFPowerSeriesAt NormedSpace.exp (NormedSpace.expSeries ℝ A) (uC 0) := by
      simpa [uC] using (NormedSpace.exp_hasFPowerSeriesAt_zero (𝕂 := ℝ) (𝔸 := A))
    simpa [pC, uC, Function.comp_def] using hbase.compContinuousLinearMap (u := uC)
  have hb : HasFPowerSeriesAt (fun s : ℝ => NormedSpace.exp (s • (-B))) pB 0 := by
    have hbase : HasFPowerSeriesAt NormedSpace.exp (NormedSpace.expSeries ℝ A) (uB 0) := by
      simpa [uB] using (NormedSpace.exp_hasFPowerSeriesAt_zero (𝕂 := ℝ) (𝔸 := A))
    simpa [pB, uB, Function.comp_def] using hbase.compContinuousLinearMap (u := uB)
  have heq := funext h
  rw [heq] at hc
  have hs : pC = pB := hc.eq_formalMultilinearSeries hb
  have hcoeff : pC 1 (fun _ : Fin 1 => (1 : ℝ)) = pB 1 (fun _ : Fin 1 => (1 : ℝ)) :=
    congrArg (fun p : FormalMultilinearSeries ℝ ℝ A => p 1 (fun _ : Fin 1 => (1 : ℝ))) hs
  simpa [pC, pB, uC, uB, FormalMultilinearSeries.coeff,
    FormalMultilinearSeries.compContinuousLinearMap, NormedSpace.expSeries,
    ContinuousLinearMap.smulRight_apply] using hcoeff

end SequentialRules.Split.Helpers.Core
