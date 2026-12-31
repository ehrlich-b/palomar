module

public import SequentialRules.PhysicsDefinitions


@[expose] public section

noncomputable section
open scoped BigOperators
open EuclideanJordan
namespace SequentialRules.Split.Helpers.Core

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

local notation "normalization" => (fun (x : J) => max 1 (ouNorm x))
local notation "coneLeft" =>
  (fun (P : SequentialProduct J) (x : J) =>
    normalization x • leftMap P ((normalization x)⁻¹ • x))
local notation "coneTheta" =>
  (fun (P : SequentialProduct J) (x y : J) => Q (inverseSqrt x) (coneLeft P x y))
set_option quotPrecheck false in
local notation "frameElement" =>
  (fun {d : ℕ} (M : SpinModel J d) (v : Vec d) (lp lm : ℝ) =>
    M.equiv.symm (lp • spinAtom v + lm • spinAtom (-v)))
set_option quotPrecheck false in
local notation "IsGenerator" =>
  (fun {d : ℕ} (P : SequentialProduct J) (M : SpinModel J d)
      (v : Vec d) (B : Vec d →L[ℝ] Vec d) =>
    (∀ x y, inner ℝ x (B y) = -inner ℝ (B x) y) ∧ B v = 0 ∧
      ∀ lp lm : ℝ, 0 < lp → 0 < lm → ∀ y : J,
        M.equiv (coneTheta P (frameElement M v lp lm) y) =
          ((M.equiv y).1, NormedSpace.exp (Real.log (lp / lm) • B) (M.equiv y).2))

theorem spin_generator_reversal_reversed_exp (P : SequentialProduct J) {d : ℕ} (M : SpinModel J d) (v : sphere d) (B C : Vec d →L[ℝ] Vec d)
    (hB : IsGenerator P M v.val B) (hC : IsGenerator P M (-v.val) C) :
    ∀ s : ℝ, NormedSpace.exp (s • C) = NormedSpace.exp (s • (-B)) := by
  intro s
  have hlogB : Real.log (1 / Real.exp s) = -s := by
    rw [← Real.exp_zero, ← Real.exp_sub, Real.log_exp]
    simp
  have hlogC : Real.log (Real.exp s / 1) = s := by simp
  have harg : (-s) • B = s • (-B) := by
    calc
      (-s) • B = -(s • B) := neg_smul s B
      _ = s • (-B) := (smul_neg s B).symm
  have hframe : frameElement M v.val 1 (Real.exp s) =
      frameElement M (-v.val) (Real.exp s) 1 := by
    change M.equiv.symm
        (1 • spinAtom v.val + Real.exp s • spinAtom (-v.val)) =
      M.equiv.symm
        (Real.exp s • spinAtom (-v.val) + 1 • spinAtom (-(-v.val)))
    apply congrArg M.equiv.symm
    simp only [neg_neg]
    exact add_comm _ _
  have hcoord : ∀ z : Vec d,
      NormedSpace.exp (s • C) z = NormedSpace.exp (s • (-B)) z := by
    intro z
    have hb := hB.2.2 1 (Real.exp s) one_pos (Real.exp_pos s)
      (M.equiv.symm (0, z))
    have hc := hC.2.2 (Real.exp s) 1 (Real.exp_pos s) one_pos
      (M.equiv.symm (0, z))
    rw [hlogB] at hb
    rw [hlogC] at hc
    rw [← hframe] at hc
    have heq := hb.symm.trans hc
    have hsnd := congrArg Prod.snd heq
    rw [harg] at hsnd
    simpa using hsnd.symm
  apply ContinuousLinearMap.ext
  intro z
  exact hcoord z

end SequentialRules.Split.Helpers.Core
