module

public import SequentialRules.PhysicsDefinitions


@[expose] public section

noncomputable section
open scoped BigOperators
open EuclideanJordan
open scoped ContinuousMap
namespace SequentialRules.Split.Helpers.Core

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

theorem qubit_classification_quotient_injective (t u : C(RP2, ℝ)) :
    FieldEq (fieldOfFrameFunction t) (fieldOfFrameFunction u) → u = t := by
  intro h
  ext x
  induction x using Quotient.inductionOn with
  | h v =>
    change u (rp2Class v) = t (rp2Class v)
    let e (i : Fin 3) : Vec 3 := EuclideanSpace.basisFun (Fin 3) ℝ i
    have ht (w : Vec 3) :
        (fieldOfFrameFunction t).A v.val w =
          -(t (rp2Class v)) • WithLp.toLp 2 (crossProduct v.val w) := by
      simp [fieldOfFrameFunction, v.property]
    have hu (w : Vec 3) :
        (fieldOfFrameFunction u).A v.val w =
          -(u (rp2Class v)) • WithLp.toLp 2 (crossProduct v.val w) := by
      simp [fieldOfFrameFunction, v.property]
    have heq := h v.val v.property
    have h12 := congrArg (fun A : Vec 3 →L[ℝ] Vec 3 => (A (e 1)) 2) heq
    have h20 := congrArg (fun A : Vec 3 →L[ℝ] Vec 3 => (A (e 2)) 0) heq
    have h01 := congrArg (fun A : Vec 3 →L[ℝ] Vec 3 => (A (e 0)) 1) heq
    simp [ht, hu, e, EuclideanSpace.basisFun_apply, cross_apply,
      PiLp.smul_apply, smul_eq_mul] at h12 h20 h01
    have hn := EuclideanSpace.real_norm_sq_eq v.val
    rw [v.property] at hn
    have hnorm : v.val 0 ^ 2 + v.val 1 ^ 2 + v.val 2 ^ 2 = 1 := by
      simpa [Fin.sum_univ_succ, add_assoc] using hn.symm
    rcases h12 with htu | hz0
    · exact htu.symm
    rcases h20 with htu | hz1
    · exact htu.symm
    rcases h01 with htu | hz2
    · exact htu.symm
    nlinarith

end SequentialRules.Split.Helpers.Core
