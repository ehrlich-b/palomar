/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under the Apache License, Version 2.0, as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NoncommRing
public import OneRule.Basic

/-!
# Two effects on which a twisted rule goes wrong

For every `t ≠ 0` there are effects `a`, `b` on `ℓ² ⊕ ℓ²` with `a ∘ b = b ∘ a` under the twisted
rule although `a b ≠ b a` (`Twist.pair`). The pair is found with the implicit function theorem,
starting from a unitary that maps one copy of `ℓ²` into itself but not onto itself.
-/

@[expose] public section

universe u v w

/- 1. Remove the singularity in (f(εv) − f(0))/ε and set up the real Banach IFT. -/
noncomputable section
namespace Twist
open Filter Topology

variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

-- Shift the series by one slot. The new series takes values in continuous linear maps.
lemma split_series {f : E → F} (hf : AnalyticAt ℝ f 0) :
    ∃ g : E → E →L[ℝ] F, ContDiffAt ℝ 1 g 0 ∧ ∀ᶠ x in 𝓝 0, f x = f 0 + g x x := by
  obtain ⟨p, r, hp⟩ := hf
  have hq := p.shift.hasFPowerSeriesOnBall (p.radius_shift.symm ▸ hp.radius_pos)
  refine ⟨p.shift.sum, hq.analyticAt.contDiffAt, ?_⟩
  filter_upwards [hp.eventually_hasSum, hq.eventually_hasSum] with x h k
  rw [zero_add] at h k
  have h1 := (hasSum_nat_add_iff' 1).mpr h
  rw [Finset.sum_range_one, hp.coeff_zero] at h1
  have k1 := k.mapL (ContinuousLinearMap.apply ℝ F x)
  have e (n : ℕ) : (p.shift n (fun _ => x)) x = p (n+1) (fun _ => x) := by
    rw [FormalMultilinearSeries.shift, ContinuousMultilinearMap.curryRight_apply]
    congr 1
    funext i
    cases i using Fin.lastCases <;> simp
  change HasSum (fun n => (p.shift n (fun _ => x)) x) (p.shift.sum x x) at k1
  simp_rw [e] at k1
  rw [add_comm]
  exact sub_eq_iff_eq_add.mp (h1.unique k1)

lemma desing {B : Type w} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : E → F} (hf : AnalyticAt ℝ f 0) {v : B → E} (hv : ContDiffAt ℝ 1 v 0)
    (d : B → F) (hd : ∀ h, HasDerivAt (fun s : ℝ => f (s • v h)) (d h) 0) :
    ∃ R : ℝ × B → F, ContDiffAt ℝ 1 R 0 ∧ (∀ h, R (0,h) = d h) ∧
    ∀ᶠ u in 𝓝 (0 : ℝ × B), f (u.1 • v u.2) = f 0 + u.1 • R u := by
  obtain ⟨g,cg,eg⟩ := split_series hf
  let a : ℝ × B → E := fun u => u.1 • v u.2
  have a0 : a 0 = 0 := zero_smul _ _
  have cv : ContDiffAt ℝ 1 (fun u : ℝ × B => v u.2) 0 := hv.comp (0 : ℝ × B) (f := Prod.snd) contDiffAt_snd
  have ca : ContDiffAt ℝ 1 a 0 := contDiffAt_fst.smul cv
  refine ⟨fun u => g (a u) (v u.2), ((show ContDiffAt ℝ 1 g (a 0) by rw [a0]; exact cg).comp _ ca).clm_apply cv, ?_, ?_⟩
  · intro h
    have c : ContDiffAt ℝ 1 (fun s : ℝ => g (s • v h) (v h)) 0 :=
      (ContDiffAt.comp _ (f := fun s : ℝ => s • v h) (by simpa using cg)
        (contDiffAt_id.smul_const _)).clm_apply contDiffAt_const
    have l := (hasDerivAt_id' (0 : ℝ)).smul (c.differentiableAt one_ne_zero).hasDerivAt
    rw [zero_smul, zero_add, one_smul] at l
    apply HasDerivAt.unique _ (hd h)
    apply (l.const_add (f 0)).congr_of_eventuallyEq
    have lim : Tendsto (fun s : ℝ => s • v h) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0)).smul_const (v h)
    filter_upwards [lim.eventually eg] with s hs
    exact hs.trans (congrArg (f 0 + ·) (map_smul _ _ _))
  · have lim : Tendsto a (𝓝 0) (𝓝 0) := a0 ▸ ca.continuousAt.tendsto
    filter_upwards [lim.eventually eg] with u hu
    exact hu.trans (congrArg (f 0 + ·) (map_smul _ _ _))

lemma implicit_id {f : ℝ × F → F} (cf : ContDiffAt ℝ 1 f 0) (hf : f 0 = 0)
    (df : HasFDerivAt (fun h => f (0,h)) (ContinuousLinearMap.id ℝ F) 0) :
    ∃ g : ℝ → F, Tendsto g (𝓝 0) (𝓝 0) ∧ ∀ᶠ e in 𝓝 0, f (e, g e) = 0 := by
  have h := cf.hasStrictFDerivAt_fderiv one_ne_zero
  let i := ContinuousLinearMap.inr ℝ ℝ F
  have eq : (fderiv ℝ f 0).comp i = ContinuousLinearMap.id ℝ F :=
    (h.hasFDerivAt.comp (0 : F) (f := i) i.hasFDerivAt).unique df
  have hi : ((fderiv ℝ f 0).comp i).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ F, eq.symm⟩
  exact ⟨_, h.tendsto_implicitFunctionOfProdDomain hi,
    (h.eventually_apply_implicitFunctionOfProdDomain hi).mono (fun _ e => e.trans hf)⟩

variable {A : Type u} [CStarAlgebra A]

@[fun_prop] lemma diff_star {f : E → A} {x : E} (hf : ContDiffAt ℝ 1 f x) :
    ContDiffAt ℝ 1 (fun y => star (f y)) x :=
  (starL' ℝ (A := A)).contDiff.contDiffAt.comp _ hf

lemma implicit_quad {f : ℝ × A → A} (cf : ContDiffAt ℝ 1 f 0) {D : A → A}
    (cD : ContDiffAt ℝ 1 D 0) (hD : D 0 = 0)
    (df : ∀ h, f (0,h) = h + D h * star (D h)) :
    ∃ g : ℝ → A, Tendsto g (𝓝 0) (𝓝 0) ∧ ∀ᶠ e in 𝓝 0, f (e, g e) = 0 := by
  apply implicit_id cf
  · change f (0,0) = _
    simp [df, hD]
  · simp_rw [df]
    have h := (cD.differentiableAt one_ne_zero).hasFDerivAt.mul'
      ((diff_star cD).differentiableAt one_ne_zero).hasFDerivAt
    simpa only [hD, star_zero, MulOpposite.op_zero, zero_smul, add_zero] using!
      (hasFDerivAt_id (𝕜 := ℝ) (0 : A)).add h

end Twist
end

/- 2. W = (R + s R*)/(1 − s²). Solve W W* = 1.
Use the full algebra as a real space. Adding the skew-adjoint part of h makes
the partial derivative the identity there. The symmetric part still gives W W* = 1. -/
noncomputable section
namespace Twist
open Filter Topology
variable {A : Type u} [CStarAlgebra A]

def skewMix (s : ℝ) (x : A) := x - s • star x
def unshear (s : ℝ) (x : A) := (1 - s*s)⁻¹ • (x + s • star x)

lemma un_mix {s : ℝ} (hs : 1 - s*s ≠ 0) (x : A) : unshear s (skewMix s x) = x := by
  simp only [unshear, skewMix, star_sub, star_smul, star_trivial, star_star]
  apply (inv_smul_eq_iff₀ hs).mpr
  module

lemma mix_un {s : ℝ} (hs : 1 - s*s ≠ 0) (x : A) : skewMix s (unshear s x) = x := by
  simp only [skewMix, unshear, star_smul, star_trivial, star_add, star_star]
  rw [smul_comm s (1 - s*s)⁻¹, ← smul_sub]
  apply (inv_smul_eq_iff₀ hs).mpr
  module

lemma normal_mix {s : ℝ} {x : A} (h : IsStarNormal x) : IsStarNormal (skewMix s x) := by
  unfold skewMix
  apply Commute.isStarNormal_sub
  rw [star_smul, star_star]
  exact (Commute.refl _).smul_right _

def upper (p h : A) := (4 : ℝ)⁻¹ • (p * (h + star h) + (h + star h) * (1-p))
def trial (p U h : A) := (1 + upper p h) * U

lemma up_zero (p : A) : upper p 0 = 0 := by simp [upper]

lemma up_symm {p : A} (hp : IsSelfAdjoint p) (h : A) :
    upper p h + star (upper p h) = (2 : ℝ)⁻¹ • (h + star h) := by
  simp only [upper, star_smul, star_trivial, star_add, star_mul, hp.star_eq, star_sub,
    star_star, mul_sub, mul_one, add_mul, mul_add]
  module

lemma up_diff (p : A) : ContDiffAt ℝ 1 (upper p) 0 := by unfold upper; fun_prop

lemma normal_solve (s : ℝ) (hs : 1 - s*s ≠ 0) {p U : A} (hp : IsSelfAdjoint p)
    (hu : U ∈ unitary A) (R : ℝ × A → A) (cr : ContDiffAt ℝ 1 R 0)
    (er : ∀ h, R (0,h) = skewMix s (trial p U h)) :
    ∃ g : ℝ → A, Tendsto g (𝓝 0) (𝓝 0) ∧
      ∀ᶠ e in 𝓝 0, IsStarNormal (R (e, g e)) := by
  let W := fun u => unshear s (R u)
  have cw : ContDiffAt ℝ 1 W 0 := by unfold W unshear; fun_prop
  have w0 (h) : W (0,h) = trial p U h := by unfold W; rw [er, un_mix hs]
  let F : ℝ × A → A := fun u =>
    W u * star (W u) - 1 + (u.2 - (2 : ℝ)⁻¹ • (u.2 + star u.2))
  have cf : ContDiffAt ℝ 1 F 0 := by unfold F; fun_prop
  have f0 (h) : F (0,h) = h + upper p h * star (upper p h) := by
    unfold F
    rw [w0, trial, star_mul, ← mul_assoc, mul_assoc _ U, hu.2, mul_one,
      star_add, star_one, add_mul, one_mul, mul_add, mul_one, ← up_symm hp]
    abel
  obtain ⟨g,cg,eg⟩ := implicit_quad cf (up_diff p) (up_zero p) f0
  have lim : Tendsto (fun e => W (e,g e)) (𝓝 0) (𝓝 U) := by
    have h : W 0 = U := by
      change W (0,0) = _
      rw [w0, trial, up_zero, add_zero, one_mul]
    rw [← h]
    exact cw.continuousAt.tendsto.comp (tendsto_id.prodMk_nhds cg)
  have u : IsUnit U := ⟨⟨U, star U, hu.2, hu.1⟩,rfl⟩
  refine ⟨g, cg, ?_⟩
  filter_upwards [eg, lim (Units.isOpen.mem_nhds u)] with e he k
  let w := W (e,g e)
  have hw : IsUnit w := k
  have E : w * star w - 1 + (g e - (2 : ℝ)⁻¹ • (g e + star (g e))) = 0 := he
  have E' := congrArg star E
  simp only [star_add, star_sub, star_mul, star_star, star_one, star_smul, star_trivial,
    star_zero] at E'
  have eq : w * star w = 1 := by
    calc
      _ = (2 : ℝ)⁻¹ • (w * star w - 1 + (g e - (2 : ℝ)⁻¹ • (g e + star (g e)))) +
          (2 : ℝ)⁻¹ • (w * star w - 1 + (star (g e) - (2 : ℝ)⁻¹ • (star (g e) + g e))) + 1 := by module
      _ = _ := by rw [E, E', smul_zero, add_zero, zero_add]
  have eq' : star w * w = 1 := hw.mul_left_cancel (by rw [← mul_assoc, eq, one_mul, mul_one])
  rw [← mix_un hs (R (e,g e))]
  exact normal_mix (show IsStarNormal w from ⟨eq'.trans eq.symm⟩)

end Twist
end

/- 3. Use diagonal exponentials and one unitary rotation. This keeps strict
positivity and reduces powers to functional calculus on commuting elements. -/
noncomputable section
namespace Twist
open NormedSpace Filter Topology
variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {p a b : A}

lemma power_exp (t : ℝ) (ha : IsSelfAdjoint a) :
    power t (exp a) = exp (z t • a) := by
  have na := ha.isStarNormal
  have e : cfc Complex.exp a = exp a := CFC.complex_exp_eq_normedSpace_exp na
  rw [pow_comp t na _ (by fun_prop) e ha.exp_nonneg,
    ← CFC.complex_exp_eq_normedSpace_exp (IsStarNormal.smul (z t) a),
    ← cfc_const_mul_id (z t) a na, ← cfc_comp' _ _ _ (by fun_prop) (by fun_prop) na]
  apply cfc_congr
  intro x hx
  rw [← ha.spectrumRestricts.algebraMap_image] at hx
  obtain ⟨y, _, rfl⟩ := hx
  change Complex.exp (y : ℂ) ^ z t = Complex.exp (z t * (y : ℂ))
  rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), Complex.log_exp, mul_comm] <;>
    simp [Real.pi_pos, Real.pi_pos.le]

lemma power_rot (t : ℝ) (ha : 0 ≤ a) {u : A} (hu : u ∈ unitary A) :
    power t (u * a * star u) = u * power t a * star u := by
  let v : unitary A := ⟨u,hu⟩
  let φ := Unitary.conjStarAlgAut ℂ A v
  have hc : Continuous φ := by
    change Continuous (fun x => u * x * star u)
    fun_prop
  exact (StarAlgHomClass.map_cfc φ _ a (cp_cont t ha) hc ha.isSelfAdjoint.isStarNormal
    (ha.isSelfAdjoint.conjugate u).isStarNormal).symm

omit [PartialOrder A] [StarOrderedRing A] in
lemma block_comm {s : ℝ} (h : Commute p a) : Commute (block p s) a :=
  h.add_left (((Commute.one_left a).sub_left h).smul_left _)

omit [PartialOrder A] [StarOrderedRing A] in
lemma block_sa (hp : IsStarProjection p) (s : ℝ) : IsSelfAdjoint (block p s) := by
  simp [block, IsSelfAdjoint, star_smul, hp.isSelfAdjoint.star_eq]

lemma qpos (t : ℝ) : 0 < q t := Real.exp_pos _

def leftSide (p : A) (t : ℝ) (k l : A) :=
  exp k * (block p (q t) * exp l) * star (exp k)
def rightSide (p : A) (t : ℝ) (m : A) := exp m * block (1-p) (q t)

local instance ratAlg : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A

lemma left_pos (t : ℝ) (hp : IsStarProjection p) {l : A} (hl : IsSelfAdjoint l)
    (cl : Commute p l) (k : A) : IsStrictlyPositive (leftSide p t k l) :=
  ⟨star_right_conjugate_nonneg ((block_comm cl).exp_right.mul_nonneg
    (block_pos hp (qpos t).le) hl.exp_nonneg) _,
   ((isUnit_exp _).mul ((block_strict hp (qpos t)).isUnit.mul (isUnit_exp _))).mul (isUnit_exp _).star⟩

lemma right_pos (t : ℝ) (hp : IsStarProjection p) {m : A} (hm : IsSelfAdjoint m)
    (cm : Commute p m) : IsStrictlyPositive (rightSide p t m) :=
  ⟨(block_comm ((Commute.one_left _).sub_left cm)).exp_right.symm.mul_nonneg
    hm.exp_nonneg (block_pos hp.one_sub (qpos t).le),
    (isUnit_exp _).mul (block_strict hp.one_sub (qpos t)).isUnit⟩

abbrev Triple (A : Type u) := A × A × A
def flow (D G : A) (x : Triple A) :=
  exp x.1 * (D * exp x.2.1) * exp (-x.1) * (G * exp x.2.2)

lemma mixed_curve {t : ℝ} (ht : t ≠ 0) (hp : IsStarProjection p)
    {l m k : A} (hl : IsSelfAdjoint l) (hm : IsSelfAdjoint m)
    (cl : Commute p l) (cm : Commute p m) (hk : star k = -k) :
    mixed t (leftSide p t k l) (rightSide p t m) =
      flow (block p (-r t)) (block (1-p) (-r t)) (k, z t • l, star (z t) • m) := by
  have pl := block_pos hp (qpos t).le
  have pm := block_pos hp.one_sub (qpos t).le
  have c := (block_comm (s := q t) cl).exp_right
  have d := (block_comm (s := q t) ((Commute.one_left _).sub_left cm)).exp_right.symm
  rw [mixed, leftSide, rightSide, power_rot t (c.mul_nonneg pl hl.exp_nonneg)
    (exp_mem_unitary_of_mem_skewAdjoint hk), power_mul t pl hl.exp_nonneg c,
    power_mul t hm.exp_nonneg pm d, power_exp t hl, power_exp t hm,
    block_power ht hp, block_power ht hp.one_sub, star_mul, (block_sa hp.one_sub _).star_eq,
    star_exp, star_exp, hk, star_smul, hm.star_eq]
  rfl

end Twist
end

/- 4. Differentiate the explicit exponential product at zero, then isolate the upper corner. -/
noncomputable section
namespace Twist
open NormedSpace Filter Topology
variable {A : Type u} [CStarAlgebra A]

lemma flow_analytic (D G : A) : AnalyticAt ℝ (flow D G) 0 := by
  have h : AnalyticAt ℝ (fun x : Triple A => x.1) 0 := analyticAt_fst
  have l : AnalyticAt ℝ (fun x : Triple A => x.2.1) 0 := analyticAt_fst.comp analyticAt_snd
  have m : AnalyticAt ℝ (fun x : Triple A => x.2.2) 0 := analyticAt_snd.comp analyticAt_snd
  exact (((exp_analytic _ |>.comp h).mul
    ((analyticAt_const (v := D)).mul ((exp_analytic _).comp l))).mul
    ((exp_analytic _).comp h.neg)).mul
    ((analyticAt_const (v := G)).mul ((exp_analytic _).comp m))

lemma flow_line (D G k l m : A) :
    HasDerivAt (fun s : ℝ => flow D G (s • (k,l,m)))
      ((k*D - D*k)*G + (D*l)*G + D*G*m) 0 := by
  have e (x : A) := hasDerivAt_exp_smul_const x (0 : ℝ)
  have c (x : A) := hasDerivAt_const (0 : ℝ) x
  have h := (((e k).mul ((c D).mul (e l))).mul (e (-k))).mul ((c G).mul (e m))
  simp only [Pi.mul_apply, zero_smul, exp_zero, mul_one, one_mul, zero_add] at h
  simp only [flow, Prod.smul_fst, Prod.smul_snd, ← smul_neg]
  convert h using 1
  noncomm_ring

variable {p x : A}

def corner (p x : A) := p * x * (1-p)
def diagPart (p x : A) := x - corner p x

lemma left_corner (hp : IsStarProjection p) (x : A) : p * corner p x = corner p x := by
  rw [corner, ← mul_assoc, ← mul_assoc, hp.isIdempotentElem.eq]
lemma right_corner (hp : IsStarProjection p) (x : A) : corner p x * p = 0 := by
  rw [corner, mul_assoc, sub_mul, one_mul, hp.isIdempotentElem.eq, sub_self, mul_zero]
lemma left_adj (hp : IsStarProjection p) (x : A) : p * star (corner p x) = 0 := by
  simpa only [star_mul, hp.isSelfAdjoint.star_eq, star_zero] using congrArg star (right_corner hp x)
lemma right_adj (hp : IsStarProjection p) (x : A) :
    star (corner p x) * p = star (corner p x) := by
  simpa only [star_mul, hp.isSelfAdjoint.star_eq] using congrArg star (left_corner hp x)

/-- `x` maps the range of the projection `p` into itself. -/
def UpperTri (p x : A) := p * x * p = x * p

lemma diag_comm (hp : IsStarProjection p) (hx : UpperTri p x) : Commute p (diagPart p x) := by
  rw [Commute, SemiconjBy, diagPart, mul_sub, sub_mul, left_corner hp, right_corner hp, corner,
    mul_sub, mul_one, hx, sub_sub_cancel, sub_zero]

lemma trial_tri {U : A} (hp : IsStarProjection p) (hu : UpperTri p U) (h : A) :
    UpperTri p (trial p U h) := by
  have e : p * upper p h * p = upper p h * p := by
    simp only [upper, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, ← mul_assoc,
      hp.isIdempotentElem.eq]
    simp only [mul_sub, sub_mul, mul_one, mul_assoc, hp.isIdempotentElem.eq, sub_self, add_zero]
  have k : p * (1 + upper p h) * p = (1 + upper p h) * p := by
    rw [mul_add, add_mul, mul_one, hp.isIdempotentElem.eq, e, add_mul, one_mul]
  rw [UpperTri, trial, ← mul_assoc p, mul_assoc _ U, mul_assoc _ U, ← hu,
    mul_assoc p U, ← mul_assoc _ _ (U * p), ← mul_assoc _ _ (U * p), k]

end Twist
end

/- 5. Invert the derivative on upper triangular inputs. The diagonal uses
z and its conjugate as a real basis. The off-diagonal uses the rotation spin. -/
noncomputable section
namespace Twist
open NormedSpace Filter Topology

variable {A : Type u} [CStarAlgebra A] {p x : A}

def coef (t : ℝ) := z t / (z t - star (z t))

def herm (c : ℂ) (y : A) := c • y + star c • star y

lemma herm_sa (c : ℂ) (y : A) : IsSelfAdjoint (herm c y) := by
  simp [IsSelfAdjoint, herm, star_smul, add_comm]

lemma herm_comm {y : A} (hp : IsSelfAdjoint p) (h : Commute p y) (c : ℂ) :
    Commute p (herm c y) := by
  have k : Commute p (star y) := Commute.star_right (by rw [hp.star_eq]; exact h)
  exact (h.smul_right _).add_right (k.smul_right _)

lemma split_basis {t : ℝ} (ht : t ≠ 0) (y : A) :
    z t • herm (coef t) y + star (z t) • herm (star (coef t)) y = y := by
  have h : z t - star (z t) ≠ 0 := by
    intro e
    have := congrArg Complex.im e
    simp [z] at this
    exact ht (by linarith)
  have conjc : star (coef t) = -star (z t) / (z t - star (z t)) := by
    rw [coef, star_div₀, star_sub, star_star, ← neg_sub (z t) (star (z t)), div_neg, neg_div]
  have e : z t + star (z t) = 1 := by apply Complex.ext <;> simp [z]; ring
  have e₁ : z t * coef t + star (z t) * star (coef t) = 1 := by
    rw [conjc, coef]
    field_simp
    linear_combination (z t - star (z t)) * e
  have e₂ : z t * star (coef t) + star (z t) * coef t = 0 := by
    rw [conjc, coef]; ring
  simp only [herm, star_star, smul_add, smul_smul]
  rw [add_add_add_comm, ← add_smul, ← add_smul, e₁, e₂, one_smul, zero_smul, add_zero]

def spin (s : ℝ) (p x : A) := (1+s)⁻¹ • (star (corner p x) - corner p x)
def target (s : ℝ) (p x : A) := (-s)⁻¹ • skewMix s (diagPart p x)
def leftLog (t : ℝ) (p x : A) := herm (coef t) (target (r t) p x)
def rightLog (t : ℝ) (p x : A) := herm (star (coef t)) (target (r t) p x)
def dir (t : ℝ) (p x : A) : Triple A :=
  (spin (r t) p x, z t • leftLog t p x, star (z t) • rightLog t p x)

lemma spin_skew (s : ℝ) (p x : A) : star (spin s p x) = - spin s p x := by
  simp [spin, star_smul, ← smul_neg, neg_sub]

lemma target_comm (s : ℝ) (hp : IsStarProjection p) (hx : UpperTri p x) :
    Commute p (target s p x) := by
  have h := diag_comm hp hx
  have k : Commute p (star (diagPart p x)) := Commute.star_right (by
    rw [hp.isSelfAdjoint.star_eq]; exact h)
  exact (h.sub_right (k.smul_right _)).smul_right _

lemma spin_diff (s : ℝ) (hs : 0 < s) (hp : IsStarProjection p) (x : A) :
    spin s p x * block p (-s) - block p (-s) * spin s p x =
      corner p x + star (corner p x) := by
  unfold spin block
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
  apply (inv_smul_eq_iff₀ (show 1+s ≠ 0 by positivity)).mpr
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, mul_one,
    one_mul, left_corner hp, right_corner hp, left_adj hp, right_adj hp]
  module

lemma flip_block (p : A) (s : ℝ) : block (1-p) s = (1-p) + s • p := by
  rw [block, sub_sub_cancel]

lemma block_pair (s : ℝ) (hp : IsStarProjection p) :
    block p s * block (1-p) s = s • (1 : A) := by
  rw [flip_block, block]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul,
    mul_one, one_mul, hp.isIdempotentElem.eq]
  module

lemma cross_term (s : ℝ) (hp : IsStarProjection p) (x : A) :
    (corner p x + star (corner p x)) * block (1-p) (-s) = skewMix s (corner p x) := by
  rw [flip_block, skewMix]
  simp only [mul_add, add_mul, mul_smul_comm, mul_sub, mul_one, right_corner hp, right_adj hp]
  module

lemma diag_term {t : ℝ} (ht : t ≠ 0) (hp : IsStarProjection p) (hx : UpperTri p x) :
    let D := block p (-r t)
    let G := block (1-p) (-r t)
    D * (z t • leftLog t p x) * G + D * G * (star (z t) • rightLog t p x) =
      skewMix (r t) (diagPart p x) := by
  have k := herm_comm hp.isSelfAdjoint (target_comm (r t) hp hx) (coef t)
  have c : Commute (z t • leftLog t p x) (block (1-p) (-r t)) :=
    (block_comm ((Commute.one_left _).sub_left k)).symm.smul_left _
  dsimp only
  rw [mul_assoc, c.eq, ← mul_assoc, ← mul_add, block_pair _ hp, leftLog, rightLog,
    split_basis ht, smul_mul_assoc, one_mul, target, smul_inv_smul₀ (neg_ne_zero.mpr (rpos t).ne')]

lemma direction_line {t : ℝ} (ht : t ≠ 0) (hp : IsStarProjection p) (hx : UpperTri p x) :
    HasDerivAt (fun e : ℝ => flow (block p (-r t)) (block (1-p) (-r t)) (e • dir t p x))
      (skewMix (r t) x) 0 := by
  have h := flow_line (block p (-r t)) (block (1-p) (-r t))
    (spin (r t) p x) (z t • leftLog t p x) (star (z t) • rightLog t p x)
  rw [spin_diff _ (rpos t) hp, cross_term _ hp, add_assoc, diag_term ht hp hx] at h
  have e : skewMix (r t) (corner p x) + skewMix (r t) (diagPart p x) = skewMix (r t) x := by
    rw [skewMix, skewMix, skewMix, diagPart, star_sub, smul_sub]
    abel
  rw [e] at h
  exact h

lemma dir_diff (t : ℝ) (p U : A) : ContDiffAt ℝ 1 (fun h => dir t p (trial p U h)) 0 := by
  have ct : ContDiffAt ℝ 1 (trial p U) 0 := by unfold trial; have := up_diff p; fun_prop
  have cc : ContDiffAt ℝ 1 (fun h => corner p (trial p U h)) 0 := by unfold corner; fun_prop
  have cy : ContDiffAt ℝ 1 (fun h => target (r t) p (trial p U h)) 0 := by
    unfold target skewMix diagPart; fun_prop
  unfold dir spin leftLog rightLog herm
  fun_prop
end Twist
end

/- 6. A commuting pair would force the normalized residual to commute with b.
At the base point this would make the shift commute with the half-space projection. -/
noncomputable section
namespace Twist
open NormedSpace Filter Topology
variable {A : Type u} [CStarAlgebra A] {p U a b : A}

lemma rdet {t : ℝ} (ht : t ≠ 0) : 1 - r t * r t ≠ 0 :=
  sub_ne_zero.mpr ((mul_le_of_le_one_right (rpos t).le (rlt ht).le).trans_lt (rlt ht)).ne'

lemma comm_unmix {s : ℝ} (hs : 1 - s*s ≠ 0) (hb : IsSelfAdjoint b)
    (hc : Commute (skewMix s a) b) : Commute a b := by
  have k : Commute (star (skewMix s a)) b := Commute.star_left (by rw [hb.star_eq]; exact hc)
  have e : Commute (unshear s (skewMix s a)) b := (hc.add_left (k.smul_left _)).smul_left _
  rwa [un_mix hs] at e

lemma comm_cancel {s : ℝ} (hs : s ≠ 0) (h : Commute (s • a) b) : Commute a b := by
  have e := h.eq
  rw [smul_mul_assoc, mul_smul_comm] at e
  exact smul_right_injective A hs e

lemma shift_obstruction {t : ℝ} (ht : t ≠ 0) (hp : IsStarProjection p)
    (hn : ¬ Commute U p) :
    ¬ Commute (skewMix (r t) U) (block (1-p) (q t)) := by
  intro hc
  have k := comm_unmix (rdet ht) (block_sa hp.one_sub _) hc
  have e : block (1-p) (q t) - 1 = (q t - 1) • p := by
    rw [flip_block, sub_smul, one_smul]; abel
  have l := k.sub_right (Commute.one_right U)
  rw [e] at l
  exact hn (comm_cancel (sub_ne_zero.mpr (by
    rw [← rsq]; exact (sub_ne_zero.mp (rdet ht)).symm)) l.symm).symm

variable [PartialOrder A] [StarOrderedRing A]

lemma unscale_comm {t e : ℝ} (he : e ≠ 0) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {R : A} (h : mixed t a b = (-r t) • (1 : A) + e • R)
    (c : Commute a b) : Commute R b := by
  have k := (comm_power t ha c).mul_left (comm_star_power t hb (.refl b))
  change Commute (mixed t a b) b at k
  rw [h] at k
  have l := k.sub_left ((Commute.one_left b).smul_left (-r t))
  rw [add_sub_cancel_left] at l
  exact comm_cancel he l

lemma scale_pos {s : ℝ} (hs : 0 < s) (ha : IsStrictlyPositive a) : IsStrictlyPositive (s • a) := by
  refine ⟨smul_nonneg hs.le ha.nonneg, ?_⟩
  rw [Algebra.smul_def]
  exact ((isUnit_iff_ne_zero.mpr hs.ne').map (algebraMap ℝ A)).mul ha.isUnit

lemma power_scale (s t : ℝ) (hs : 0 ≤ s) (ha : 0 ≤ a) :
    power t (s • a) = ((s : ℂ) ^ z t) • power t a := by
  have eq : s • a = (s • (1 : A)) * a := by rw [smul_mul_assoc, one_mul]
  rw [eq, power_mul t (smul_nonneg hs zero_le_one) ha ((Commute.one_left a).smul_left s)]
  have e : s • (1 : A) = algebraMap ℂ A (s : ℂ) := by
    rw [Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
  rw [e, power, cfc_algebraMap, Algebra.smul_def]

lemma shrink (x : A) (hx : IsStrictlyPositive x) :
    ∃ s : ℝ, 0 < s ∧ s • x ≤ 1 := by
  have hp : 0 < ‖x‖ + 1 := by positivity
  refine ⟨_, inv_pos.mpr hp, (CStarAlgebra.norm_le_one_iff_of_nonneg _
    (scale_pos (inv_pos.mpr hp) hx).nonneg).mp ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp).le, inv_mul_le_iff₀ hp, mul_one]
  exact le_add_of_nonneg_right zero_le_one

lemma normalize_pair (t : ℝ) (ha : IsStrictlyPositive a) (hb : IsStrictlyPositive b)
    (h : IsStarNormal (mixed t a b)) (ne : ¬ Commute a b) :
    ∃ x y : A, IsStrictlyPositive x ∧ x ≤ 1 ∧ IsStrictlyPositive y ∧ y ≤ 1 ∧
      IsStarNormal (mixed t x y) ∧ ¬ Commute x y := by
  obtain ⟨s,ps,us⟩ := shrink a ha
  obtain ⟨d,pd,ud⟩ := shrink b hb
  refine ⟨_,_,scale_pos ps ha,us,scale_pos pd hb,ud,?_,fun c =>
    ne (comm_cancel pd.ne' (comm_cancel ps.ne' c).symm).symm⟩
  rw [mixed, power_scale s t ps.le ha.nonneg, power_scale d t pd.le hb.nonneg, star_smul,
    smul_mul_assoc, mul_smul_comm]
  exact IsStarNormal.smul _ (_ • mixed t a b)
end Twist
end

/- 7. Apply the IFT, retain noncommutation on a punctured neighbourhood and rescale. -/
noncomputable section
namespace Twist
open NormedSpace Filter Topology

variable {A : Type u} [CStarAlgebra A] {p U : A}

def X (p U : A) (u : ℝ × A) := trial p U u.2
def lhs (p U : A) (t : ℝ) (u : ℝ × A) :=
  leftSide p t (u.1 • spin (r t) p (X p U u)) (u.1 • leftLog t p (X p U u))
def rhs (p U : A) (t : ℝ) (u : ℝ × A) :=
  rightSide p t (u.1 • rightLog t p (X p U u))

lemma rhs_zero (p U : A) (t : ℝ) : rhs p U t 0 = block (1-p) (q t) := by
  simp [rhs, rightSide, exp_zero]

lemma rhs_cont (p U : A) (t : ℝ) : ContinuousAt (rhs p U t) 0 := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  unfold rhs rightSide
  apply ContinuousAt.mul _ continuousAt_const
  apply exp_continuous.continuousAt.comp
  have cx : ContinuousAt (X p U) 0 := by unfold X trial upper; fun_prop
  unfold rightLog herm target skewMix diagPart corner
  fun_prop

lemma nearby {t : ℝ} (ht : t ≠ 0) (hp : IsStarProjection p)
    (hu : U ∈ unitary A) (hu' : UpperTri p U) (hn : ¬ Commute U p) :
    ∃ u : ℝ × A, ∃ y : A, ¬ Commute y (rhs p U t u) ∧
      IsStarNormal y ∧ u.1 ≠ 0 ∧
      flow (block p (-r t)) (block (1-p) (-r t))
        (u.1 • dir t p (X p U u)) = (-r t) • (1:A) + u.1 • y := by
  let D := block p (-r t)
  let G := block (1-p) (-r t)
  obtain ⟨R,cR,eR,split⟩ := desing (flow_analytic D G) (dir_diff t p U)
    (fun h => skewMix (r t) (trial p U h))
    (fun h => direction_line ht hp (trial_tri hp hu' h))
  obtain ⟨g,cg,eg⟩ := normal_solve (r t) (rdet ht) hp.isSelfAdjoint hu R cR eR
  have f0 : flow D G 0 = (-r t) • (1:A) := by
    simp only [flow, Prod.fst_zero, Prod.snd_zero, neg_zero, exp_zero, one_mul, mul_one]
    exact block_pair _ hp
  have r0 : R 0 = skewMix (r t) U := by
    change R (0,0) = _
    rw [eR, trial, up_zero, add_zero, one_mul]
  have h0 : R 0 * rhs p U t 0 - rhs p U t 0 * R 0 ≠ 0 := by
    rw [r0, rhs_zero]
    exact sub_ne_zero.mpr (shift_obstruction ht hp hn)
  have c := cR.continuousAt
  have b := rhs_cont p U t
  have non := ((c.mul b).sub (b.mul c)).eventually_ne h0
  have lim : Tendsto (fun e => (e,g e)) (𝓝[≠] 0) (𝓝 (0 : ℝ × A)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.prodMk_nhds cg)
  have ev : ∀ᶠ e in 𝓝[≠] (0 : ℝ), e ≠ 0 := self_mem_nhdsWithin
  obtain ⟨e, h, k, l, w⟩ := (ev.and ((eg.filter_mono nhdsWithin_le_nhds).and
    ((lim.eventually non).and (lim.eventually split)))).exists
  rw [f0] at w
  exact ⟨(e,g e), R (e,g e), fun eq => l (sub_eq_zero.mpr eq.eq), k, h, w⟩

variable [PartialOrder A] [StarOrderedRing A]

lemma on_curve {t : ℝ} (ht : t ≠ 0) (hp : IsStarProjection p) (hu' : UpperTri p U)
    (u : ℝ × A) :
    IsStrictlyPositive (lhs p U t u) ∧ IsStrictlyPositive (rhs p U t u) ∧
    mixed t (lhs p U t u) (rhs p U t u) =
      flow (block p (-r t)) (block (1-p) (-r t)) (u.1 • dir t p (X p U u)) := by
  let x := X p U u
  have c : Commute p (target (r t) p x) := target_comm _ hp (trial_tri hp hu' _)
  have hl : IsSelfAdjoint (u.1 • leftLog t p x) :=
    IsSelfAdjoint.smul (star_trivial _) (herm_sa _ _)
  have hm : IsSelfAdjoint (u.1 • rightLog t p x) :=
    IsSelfAdjoint.smul (star_trivial _) (herm_sa _ _)
  have cl : Commute p (u.1 • leftLog t p x) :=
    (herm_comm hp.isSelfAdjoint c _).smul_right _
  have cm : Commute p (u.1 • rightLog t p x) :=
    (herm_comm hp.isSelfAdjoint c _).smul_right _
  have hk : star (u.1 • spin (r t) p x) = -(u.1 • spin (r t) p x) := by
    rw [star_smul, star_trivial u.1, spin_skew, smul_neg]
  refine ⟨left_pos t hp hl cl _, right_pos t hp hm cm, ?_⟩
  have h := mixed_curve ht hp hl hm cl cm hk
  rw [smul_comm (z t) u.1, smul_comm (star (z t)) u.1] at h
  exact h

/-- From a unitary `U` that maps the range of `p` into itself but doesn't commute with `p` one gets
two effects that don't commute, although their order doesn't matter under the twisted rule. -/
theorem pair_of_shift {t : ℝ} (ht : t ≠ 0) (hp : IsStarProjection p)
    (hu : U ∈ unitary A) (hu' : UpperTri p U) (hn : ¬ Commute U p) :
    ∃ a b : A, IsStrictlyPositive a ∧ a ≤ 1 ∧ IsStrictlyPositive b ∧ b ≤ 1 ∧
      IsStarNormal (mixed t a b) ∧ ¬ Commute a b := by
  obtain ⟨u, y, ne, ny, he, ey⟩ := nearby ht hp hu hu' hn
  obtain ⟨ha, hb, e⟩ := on_curve ht hp hu' u
  have eq := e.trans ey
  refine normalize_pair t ha hb ?_ (fun h => ne (unscale_comm he ha.nonneg hb.nonneg eq h))
  rw [eq]
  apply Commute.isStarNormal_add
  exact (Commute.one_left _).smul_left _
end Twist
end

/- 8. The infinite-dimensional input. The unilateral shift misses the zeroth basis
vector. Its nonzero defect gives the off-diagonal corner of the bilateral shift. -/
noncomputable section
namespace Twist
open scoped InnerProductSpace lp
open ContinuousLinearMap
abbrev Half := ℓ²(ℕ, ℂ)

lemma proper_isometry : ∃ S : Op Half, star S * S = 1 ∧ S * star S ≠ 1 := by
  let b : HilbertBasis ℕ ℂ Half := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)
  have v := (b.orthonormal.comp Nat.succ Nat.succ_injective).orthogonalFamily
  let S := v.linearIsometry.toContinuousLinearMap
  refine ⟨S, v.linearIsometry.adjoint_comp_self, ?_⟩
  have h (x : Half) : ⟪b 0, S x⟫_ℂ = 0 := by
    have hz (n : ℕ) : ⟪b 0, b n.succ⟫_ℂ = 0 := b.orthonormal.2 (Nat.succ_ne_zero n).symm
    have e := (v.hasSum_linearIsometry x).mapL (innerSL ℂ (b 0))
    simp only [innerSL_apply_apply, LinearIsometry.toSpanSingleton_apply, Function.comp_apply,
      inner_smul_right, hz, mul_zero] at e
    exact e.unique hasSum_zero
  intro he
  have k := h (star S (b 0))
  rw [← mul_apply_eq_comp, he, one_apply_eq_self, inner_self_eq_zero] at k
  exact (b.orthonormal.ne_zero 0) k

def four (a b c d : Op Half) : Op Two :=
  let f : Two →L[ℂ] Half := WithLp.fstL 2 ℂ Half Half
  let g : Two →L[ℂ] Half := WithLp.sndL 2 ℂ Half Half
  let j := (WithLp.prodContinuousLinearEquiv 2 ℂ Half Half).symm.toContinuousLinearMap
  j.comp (((a.comp f) + (b.comp g)).prod ((c.comp f) + (d.comp g)))

lemma four_apply (a b c d : Op Half) (x : Two) :
    four a b c d x = WithLp.toLp 2 (a x.fst + b x.snd, c x.fst + d x.snd) := rfl

lemma four_mul (a b c d e f g h : Op Half) :
    four a b c d * four e f g h =
      four (a*e + b*g) (a*f + b*h) (c*e + d*g) (c*f + d*h) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [mul_apply_eq_comp, four_apply, WithLp.toLp_fst, WithLp.toLp_snd, map_add, add_apply]
  rw [add_add_add_comm (a _), add_add_add_comm (c _)]

lemma four_adj (a b c d : Op Half) :
    star (four a b c d) = four (star a) (star c) (star b) (star d) := by
  symm
  apply (eq_adjoint_iff _ _).mpr
  intro x y
  rw [four_apply, four_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  simp only [inner_add_left, inner_add_right, star_eq_adjoint, adjoint_inner_left,
    WithLp.fst, WithLp.snd]
  abel

lemma four_one : four 1 0 0 1 = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  rw [four_apply, zero_apply, zero_apply, one_apply_eq_self, one_apply_eq_self, one_apply_eq_self,
    add_zero, zero_add]
  exact WithLp.toLp_ofLp 2 x

lemma four_ne {E : Op Half} (hE : E ≠ 0) : four 0 E 0 0 ≠ 0 := by
  intro he
  apply hE
  apply ContinuousLinearMap.ext
  intro x
  have k := congrArg (fun T : Op Two => (T (WithLp.toLp 2 (0,x))).fst) he
  simpa only [four_apply, WithLp.toLp_fst, WithLp.toLp_snd, zero_apply, WithLp.zero_fst,
    zero_add] using k

/-- Such a unitary exists on `ℓ² ⊕ ℓ²`, because the shift of `ℓ²` is an isometry that isn't onto. In
finite dimension there is none. -/
lemma shift_data : ∃ p U : Op Two, IsStarProjection p ∧ U ∈ unitary (Op Two) ∧
    UpperTri p U ∧ ¬ Commute U p := by
  obtain ⟨S,hs,hn⟩ := proper_isometry
  let E := 1 - S * star S
  have he : E ≠ 0 := sub_ne_zero.mpr hn.symm
  have se : star S * E = 0 := by
    unfold E; rw [mul_sub, mul_one, ← mul_assoc, hs, one_mul, sub_self]
  have es : E * S = 0 := by
    unfold E
    rw [sub_mul, one_mul, mul_assoc, hs, mul_one, sub_self]
  have ee : E * E = E := by
    conv_lhs => rhs; unfold E
    rw [mul_sub, mul_one, ← mul_assoc, es, zero_mul, sub_zero]
  have sa : star E = E := by simp [E]
  have eq : S * star S + E = 1 := add_sub_cancel _ _
  let p := four 1 0 0 0
  let U := four S E 0 (star S)
  refine ⟨p,U,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩
  · simp [IsIdempotentElem, p, four_mul]
  · simp [IsSelfAdjoint, p, four_adj]
  · simp [U, four_adj, four_mul, hs, se, es, sa, ee, eq, ← four_one, add_comm E]
  · simp [U, four_adj, four_mul, hs, se, es, sa, ee, eq, ← four_one]
  · simp [UpperTri, U, p, four_mul]
  · intro k
    apply four_ne he
    have h : p * U * (1 - p) = 0 := by
      rw [mul_sub, mul_one, k.symm.eq, mul_assoc, show p * p = p by simp [p, four_mul], sub_self]
    have a : 1 - p = four 0 0 0 1 := by
      rw [sub_eq_iff_eq_add]
      apply ContinuousLinearMap.ext
      intro x
      simp only [add_apply, p, four_apply, zero_apply, one_apply_eq_self, add_zero, zero_add,
        ← WithLp.toLp_add, Prod.mk_add_mk]
      exact (WithLp.toLp_ofLp 2 x).symm
    rw [a] at h
    have h' : p * U * four 0 0 0 1 = four 0 E 0 0 := by simp [p,U,four_mul]
    exact h'.symm.trans h
end Twist
end

namespace Twist

/-- For every `t ≠ 0` there are two effects on `ℓ² ⊕ ℓ²` that don't commute, although their order
doesn't matter under the twisted rule. -/
theorem pair (t : ℝ) (ht : t ≠ 0) : HasPair t := by
  obtain ⟨p, U, hp, hu, tri, hn⟩ := shift_data
  exact pair_of_shift ht hp hu tri hn
end Twist
