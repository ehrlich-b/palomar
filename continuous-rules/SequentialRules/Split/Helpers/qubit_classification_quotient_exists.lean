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

theorem qubit_classification_quotient_exists (A : AxisField 3) : ∃ t : C(RP2, ℝ), FieldEq A (fieldOfFrameFunction t) := by
  let e : Fin 3 → Vec 3 := fun i => EuclideanSpace.basisFun (Fin 3) ℝ i
  let cross : Vec 3 → Vec 3 → Vec 3 :=
    fun v w => WithLp.toLp 2 (crossProduct v w)
  let omega : Vec 3 → Vec 3 := fun v =>
    WithLp.toLp 2 ![(A.A v (e 1)) 2, (A.A v (e 2)) 0, (A.A v (e 0)) 1]
  let scalar : Vec 3 → ℝ := fun v =>
    v 0 * (A.A v (e 1)) 2 + v 1 * (A.A v (e 2)) 0 + v 2 * (A.A v (e 0)) 1
  have norm_coordinates (v : Vec 3) (hv : ‖v‖ = 1) :
      v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq v
    rw [hv] at h
    simpa [Fin.sum_univ_succ, add_assoc] using h.symm
  have skew_cross (v : Vec 3) (hv : ‖v‖ = 1) (w : Vec 3) :
      A.A v w = cross (omega v) w := by
    have hs (i j : Fin 3) : (A.A v (e j)) i = -(A.A v (e i)) j := by
      simpa only [e, EuclideanSpace.basisFun_inner, EuclideanSpace.inner_basisFun_real] using
        A.skew v hv (e i) (e j)
    have hd (i : Fin 3) : (A.A v (e i)) i = 0 := by linarith [hs i i]
    have hw : w = ∑ i : Fin 3, w i • e i :=
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w |>.symm
    conv_lhs => rw [hw, map_sum]
    ext i
    fin_cases i <;>
      simp [cross, omega, cross_apply, Fin.sum_univ_succ, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul] <;>
      simp only [hd, hs 0 1, hs 0 2, hs 1 2]
      <;> ring
  have omega_axis (v : Vec 3) (hv : ‖v‖ = 1) : omega v = scalar v • v := by
    have hf : crossProduct (WithLp.ofLp (omega v)) (WithLp.ofLp v) = 0 := by
      have h := (skew_cross v hv v).symm.trans (A.fixes v hv)
      exact congrArg WithLp.ofLp h
    have h := cross_cross_eq_smul_sub_smul (WithLp.ofLp (omega v))
      (WithLp.ofLp v) (WithLp.ofLp v)
    have hn : dotProduct (WithLp.ofLp v) (WithLp.ofLp v) = 1 := by
      simpa [dotProduct, Fin.sum_univ_succ, pow_two, add_assoc] using norm_coordinates v hv
    have hc : dotProduct (WithLp.ofLp (omega v)) (WithLp.ofLp v) = scalar v := by
      simp [omega, scalar, e, dotProduct, Fin.sum_univ_succ]
      ring
    rw [hf, map_zero, LinearMap.zero_apply, hn, hc, one_smul] at h
    exact WithLp.ofLp_injective 2 ((sub_eq_zero.mp h.symm).symm)
  have axis_formula (v : Vec 3) (hv : ‖v‖ = 1) (w : Vec 3) :
      A.A v w = scalar v • cross v w := by
    rw [skew_cross v hv w, omega_axis v hv]
    simp [cross]
  have scalar_continuous : Continuous (fun v : sphere 3 => scalar v.val) := by
    have hA : Continuous (fun v : sphere 3 => A.A v.val) :=
      continuousOn_iff_continuous_domRestrict.mp A.continuous
    have hcoord (i : Fin 3) : Continuous (fun v : sphere 3 => v.val i) :=
      (EuclideanSpace.proj i).continuous.comp continuous_subtype_val
    have hop (i j : Fin 3) : Continuous (fun v : sphere 3 => (A.A v.val (e i)) j) :=
      (EuclideanSpace.proj j).continuous.comp (hA.clm_apply continuous_const)
    exact ((hcoord 0 |>.mul (hop 1 2)).add (hcoord 1 |>.mul (hop 2 0))).add
      (hcoord 2 |>.mul (hop 0 1))
  have scalar_even (v : Vec 3) (hv : ‖v‖ = 1) : scalar (-v) = scalar v := by
    simp [scalar, A.odd v hv]
  let f : sphere 3 → ℝ := fun v => -scalar v.val
  have hf : ∀ a b : sphere 3, Antipodal.r a b → f a = f b := by
    intro a b hab
    rcases hab with hab | hab
    · simp [f, hab]
    · simp [f, hab, scalar_even b.val b.property]
  let g : RP2 → ℝ := Quotient.lift f hf
  have hg : Continuous g := by
    change @Continuous RP2 ℝ
      (TopologicalSpace.coinduced (Quotient.mk Antipodal) inferInstance) _ g
    apply continuous_coinduced_dom.mpr
    change Continuous f
    exact scalar_continuous.neg
  let t : C(RP2, ℝ) := ⟨g, hg⟩
  refine ⟨t, ?_⟩
  intro v hv
  apply ContinuousLinearMap.ext
  intro w
  simpa [fieldOfFrameFunction, t, g, f, rp2Class, cross, hv] using
    axis_formula v hv w

end SequentialRules.Split.Helpers.Core
