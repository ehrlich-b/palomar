/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under the Apache License, Version 2.0, as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import OneRule.Character

/-!
# Dividing out one twist

Choose `t` such that the phase and `e^(i t x)` agree on whole multiples of `2 π`. The quotient `D x`
then depends only on the unitary `e^(i x)` (`Twist.BH.Rule.Deq`).
-/

@[expose] public section

universe u v w
noncomputable section
namespace Twist.BH
open NormedSpace ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {s : Eff (Op H) → Eff (Op H) → Eff (Op H)}
variable {x y u v p q : Op H}
set_option maxHeartbeats 800000

local instance ratRot : NormedAlgebra ℚ (Op H) := .restrictScalars ℚ ℂ (Op H)
open Complex (I)
open Real (pi)
/-- The unitary `e^(i t x)`. -/
def E (t : ℝ) (x : Op H) := exp (((t:ℂ)*I) • x)

lemma Eunit (t : ℝ) (hx : IsSelfAdjoint x) : E t x ∈ unitary (Op H) := by
  apply exp_mem_unitary_of_mem_skewAdjoint
  change star (((t:ℂ)*I) • x) = -_
  simp [star_smul, hx.star_eq]

lemma Eadd (t : ℝ) (c : Commute x y) : E t (x+y) = E t x * E t y := by
  unfold E
  rw [smul_add,exp_add_of_commute ((c.smul_left _).smul_right _)]

lemma Etime (a b : ℝ) (x : Op H) : E (a+b) x = E a x * E b x := by
  unfold E
  rw [Complex.ofReal_add,add_mul,add_smul,
    exp_add_of_commute (((Commute.refl _).smul_left _).smul_right _)]

lemma Ecancel (a : ℝ) (x : Op H) : E (-a) x * E a x = 1 := by
  rw [← Etime,neg_add_cancel]; simp [E,exp_zero]

lemma Einter (t : ℝ) (e : x*v = v*y) : E t x*v = v*E t y := by
  have g : SemiconjBy v (((t:ℂ)*I) • y) (((t:ℂ)*I) • x) := by
    rw [SemiconjBy,smul_mul_assoc,mul_smul_comm,e]
  exact g.exp_right.eq.symm

lemma Efix (a : ℝ) (e : x*p = 0) : E a x * p = p := by
  rw [Einter a (y := 0) (by rw [e,mul_zero])]
  simp [E,exp_zero]

/-- The number `e^(i a b)`. -/
def cis (a b : ℝ) := Complex.exp (((a:ℂ)*I) * b)

lemma Efunc {f : ℂ → ℂ} (hx : IsStarNormal x) (cf : Continuous f) (a : ℝ) :
    E a (cfc f x) = cfc (fun z => Complex.exp (((a:ℂ)*I) * f z)) x := by
  have : IsStarNormal (cfc f x) := cfc_predicate _ _
  rw [E,← CFC.complex_exp_eq_normedSpace_exp (IsStarNormal.smul _ _),
    ← cfc_const_mul _ _ _ cf.continuousOn,
    ← cfc_comp' _ _ _ (by fun_prop) (by fun_prop) hx]

def arc (z : ℂ) : ℂ := Real.arccos z.re
lemma arc_cont : Continuous arc := Complex.continuous_ofReal.comp
  (Real.continuous_arccos.comp Complex.continuous_re)

lemma arc_pair {z : ℂ} (hz : ‖z‖ = 1) :
    (Complex.exp (I * arc z) - z) * (Complex.exp (-I * arc z) - z) = 0 := by
  have l := abs_le.mp ((Complex.abs_re_le_norm z).trans_eq hz)
  have a := Real.cos_arccos l.1 l.2
  have w := Real.sin_sq_add_cos_sq (Real.arccos z.re)
  rw [a] at w
  have k := Complex.sq_norm z
  rw [hz,Complex.normSq_apply] at k
  have eq : Real.sin (Real.arccos z.re) = z.im ∨ -Real.sin (Real.arccos z.re) = z.im := by
    have d : (Real.sin (Real.arccos z.re) - z.im)*(-Real.sin (Real.arccos z.re) - z.im) = 0 := by
      nlinarith
    simpa only [mul_eq_zero,sub_eq_zero] using d
  unfold arc
  rw [mul_eq_zero,sub_eq_zero,sub_eq_zero,mul_comm I, neg_mul, mul_comm I,
    ← neg_mul,← Complex.ofReal_neg]
  rcases eq with e|e
  · left; exact Complex.ext (by rw [Complex.exp_ofReal_mul_I_re,a])
      (by rw [Complex.exp_ofReal_mul_I_im,e])
  · right; exact Complex.ext (by rw [Complex.exp_ofReal_mul_I_re,Real.cos_neg,a])
      (by rw [Complex.exp_ofReal_mul_I_im,Real.sin_neg,e])

lemma uni_normal (hu : u ∈ unitary (Op H)) : IsStarNormal u :=
  ⟨hu.1.trans hu.2.symm⟩

lemma arc_factor (hu : u ∈ unitary (Op H)) :
    (E 1 (cfc arc u)-u)*(E (-1) (cfc arc u)-u) = 0 := by
  have n := uni_normal hu
  have cf := arc_cont
  have g (t : ℝ) : E t (cfc arc u)-u =
      cfc (fun z => Complex.exp (((t:ℂ)*I) * arc z)-z) u := by
    rw [Efunc n cf,cfc_sub _ _ _ (by fun_prop) (by fun_prop),cfc_id' ℂ _ n]
  rw [g,g,← cfc_mul _ _ _ (by fun_prop) (by fun_prop)]
  refine (cfc_congr (g := fun _ : ℂ => 0) fun z hz => ?_).trans (by simp)
  simpa only [Complex.ofReal_one,Complex.ofReal_neg,one_mul,neg_one_mul] using
    arc_pair (spectrum.norm_eq_one_of_unitary hu hz)

lemma prod_sa (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y) (c : Commute x y) :
    IsSelfAdjoint (x*y) := by rw [IsSelfAdjoint,star_mul,hx.star_eq,hy.star_eq,c.eq]

omit [CompleteSpace H] in
lemma split_eq (p : Op H) (e : x*p = y*p) (f : x*(1-p) = y*(1-p)) : x = y := by
  rwa [mul_sub,mul_sub,mul_one,mul_one,e,sub_left_inj] at f

/-- Every unitary `u` is `e^(i x)` for a self-adjoint `x` that commutes with everything `u` commutes
with. -/
lemma uni_log (hu : u ∈ unitary (Op H)) :
    ∃ x : Op H, IsSelfAdjoint x ∧ E 1 x = u ∧ ∀ y, Commute y u → Commute y x := by
  let a := cfc arc u
  have ha : IsSelfAdjoint a := by
    rw [IsSelfAdjoint,show a = cfc arc u from rfl,← cfc_star]
    exact cfc_congr fun z _ => by simp [arc]
  have n := uni_normal hu
  have ca (y : Op H) (c : Commute y u) : Commute y a :=
    (c.symm.cfc (SemiconjBy.star_right n n c).symm arc).symm
  let G := E (-1) a - u
  let F := E 1 a - u
  have cg (y : Op H) (c : Commute y u) : Commute y G :=
    (((ca y c).smul_right _).exp_right).sub_right c
  have g (y : Op H) (c : Commute y u) : Commute y (star G) := by
    have d : Commute y (star u) := SemiconjBy.star_right n n c
    have t : Commute (star y) u := by simpa only [star_star] using d.star_star
    simpa only [star_star] using (cg _ t).star_star
  obtain ⟨p,hp,k,r,w⟩ := support (IsSelfAdjoint.star_mul_self G)
  have cp (y : Op H) (c : Commute y u) : Commute y p :=
    w y ((g _ c).mul_right (cg _ c))
  have c := cp a (ca u (.refl _)).symm
  have co := (Commute.one_right a).sub_right c
  have z : G*(1-p) = 0 := by
    apply star_mul_self_eq_zero.mp
    rw [star_mul,mul_assoc,← mul_assoc (star G),mul_sub,mul_one,k,sub_self,mul_zero]
  have f : F*p = 0 := by
    apply r
    have t : Commute F u := ((ca u (.refl _)).symm.smul_left _).exp_left.sub_left (.refl _)
    rw [← mul_assoc,(g _ t).eq,mul_assoc, show F*G = 0 from arc_factor hu,mul_zero]
  let x := a*p + (-a)*(1-p)
  have l : x*p = p*a := by
    unfold x
    rw [add_mul,mul_assoc,mul_assoc (-a),hp.isIdempotentElem.eq,hp.one_sub_mul_self,
      mul_zero,add_zero,c.eq]
  have m : x*(1-p) = (1-p)*(-a) := by
    unfold x
    rw [add_mul,mul_assoc,mul_assoc (-a),hp.one_sub.isIdempotentElem.eq,hp.mul_one_sub_self,
      mul_zero,zero_add,co.neg_left.eq]
  refine ⟨x,(prod_sa ha hp.isSelfAdjoint c).add
    (prod_sa ha.neg hp.one_sub.isSelfAdjoint co.neg_left),split_eq p ?_ ?_,
    fun y d => ((ca _ d).mul_right (cp _ d)).add_right
      ((ca _ d).neg_right.mul_right ((Commute.one_right _).sub_right (cp _ d)))⟩
  · unfold F at f
    rw [sub_mul,sub_eq_zero] at f
    rw [Einter 1 l,← f]
    exact (c.symm.smul_right _).exp_right.eq
  · unfold G at z
    rw [sub_mul,sub_eq_zero] at z
    rw [Einter 1 m,← z,show E 1 (-a) = E (-1) a by simp [E]]
    exact (co.symm.smul_right _).exp_right.eq

lemma Epoint (t : ℝ) {a : ℝ} (e : x*p = a • p) : E t x*p = cis t a • p := by
  rw [Einter t (y := a • 1) (by rw [e,mul_smul_comm,mul_one])]
  have k : E t (a • (1 : Op H)) = cis t a • (1 : Op H) := by
    rw [E,← Complex.coe_smul, smul_smul,← Algebra.algebraMap_eq_smul_one,
      ← algebraMap_exp_comm, ← Complex.exp_eq_exp_ℂ,Algebra.algebraMap_eq_smul_one]
    rfl
  rw [k,mul_smul_comm,mul_one]

/-- The number `2 π`. -/
def tau : ℝ := 2*pi
lemma tau_pos : 0 < tau := by unfold tau; positivity

variable [Nontrivial H]

lemma period_spec (hx : IsSelfAdjoint x) (e : E 1 x = 1) {a : ℝ} (ha : a ∈ spectrum ℝ x) :
    ∃ n : ℤ, a = n*tau := by
  have g : (a:ℂ) ∈ spectrum ℂ x := by
    rw [← hx.spectrumRestricts.algebraMap_image]
    exact ⟨a,ha,rfl⟩
  have f : cfc (fun z : ℂ => Complex.exp (((1:ℝ):ℂ)*I*z)) x = 1 := by
    simpa only [cfc_id' ℂ x hx.isStarNormal] using
      (Efunc (f := fun z => z) hx.isStarNormal continuous_id 1).symm.trans
        (by rw [cfc_id' ℂ x hx.isStarNormal,e])
  have d := cfc_map_spectrum (fun z : ℂ => Complex.exp (((1:ℝ):ℂ)*I*z)) x
    hx.isStarNormal (by fun_prop)
  rw [f,spectrum.one_eq] at d
  have b := Set.mem_singleton_iff.mp (d.symm ▸
    (Set.mem_image_of_mem (fun z : ℂ => Complex.exp (((1:ℝ):ℂ)*I*z)) g) :
    Complex.exp (((1:ℝ):ℂ)*I*a) ∈ ({1} : Set ℂ))
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp b
  refine ⟨n,Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero ?_)⟩
  unfold tau
  push_cast at hn ⊢
  rw [one_mul,mul_comm] at hn
  rw [hn]; ring

lemma period_finite (hx : IsSelfAdjoint x) (e : E 1 x = 1) : (spectrum ℝ x).Finite := by
  obtain ⟨N,hN⟩ := exists_int_gt (‖x‖ / tau)
  refine ((Set.finite_Icc (-N) N).image (fun n : ℤ => (n:ℝ)*tau)).subset ?_
  intro a ha
  obtain ⟨n,rfl⟩ := period_spec hx e ha
  have k := spectrum.norm_le_norm_of_mem ha
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos tau_pos] at k
  have m := abs_le.mp (((le_div_iff₀ tau_pos).mpr k).trans hN.le)
  exact ⟨n,by exact_mod_cast m,rfl⟩

omit [Nontrivial H] in
/-- Test an identity on the separate finite spectral subspaces. -/
lemma finite_test (hx : IsSelfAdjoint x) (fin : (spectrum ℝ x).Finite)
    (k : ∀ a ∈ spectrum ℝ x, ∀ p, IsStarProjection p → x*p = a • p → u*p = v*p) :
    u = v := by
  classical
  let f := fun a b : ℝ => if a = b then (1:ℝ) else 0
  have cp (a : ℝ) := fin.continuousOn (f a)
  have eq : ∑ a ∈ fin.toFinset, cfc (f a) x = 1 := by
    rw [← cfc_sum f x _ (fun a _ => cp a)]
    refine (cfc_congr (g := fun _ : ℝ => 1) fun a ha => ?_).trans (cfc_const_one ℝ x hx)
    simp [Finset.sum_apply,f,ha]
  calc
    u = u*(∑ a ∈ fin.toFinset, cfc (f a) x) := by rw [eq,mul_one]
    _ = v*(∑ a ∈ fin.toFinset, cfc (f a) x) := by
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      apply k a (fin.mem_toFinset.mp ha)
      · refine ⟨?_,cfc_predicate _ _⟩
        rw [IsIdempotentElem,← cfc_mul _ _ _ (cp a) (cp a)]
        exact cfc_congr fun b _ => by simp [f]
      · calc
          _ = cfc (fun b : ℝ => b*f a b) x := by
            rw [cfc_mul (fun b => b) _ x continuousOn_id (cp a), cfc_id' ℝ x hx]
          _ = _ := (cfc_congr (g := fun b => a*f a b) (by
            intro b _
            by_cases l : a = b <;> simp [f,l])).trans (cfc_const_mul _ _ _ (cp a))
    _ = v := by rw [eq,mul_one]

variable [Fact (¬ FiniteDimensional ℂ H)]
namespace Rule
variable (h : Rule s)
include h

lemma pnz (a : ℝ) : h.psi a ≠ 0 := left_ne_zero_of_mul_eq_one (h.psi_unit a)

lemma pzero : h.psi 0 = 1 := by
  have k := h.psi_add 0 0
  rw [add_zero] at k
  exact mul_left_cancel₀ (h.pnz 0) (k.symm.trans (mul_one _).symm)

lemma angle : ∃ t : ℝ, h.psi tau = cis t tau := by
  have n := congrArg norm (h.psi_unit tau)
  rw [norm_mul,norm_star,norm_one] at n
  obtain ⟨a,ha⟩ := (Complex.norm_eq_one_iff _).mp (show ‖h.psi tau‖ = 1 by
    nlinarith [norm_nonneg (h.psi tau)])
  refine ⟨a / tau,?_⟩
  rw [cis,mul_right_comm,← Complex.ofReal_mul,div_mul_cancel₀ _ tau_pos.ne',ha]

lemma angle_int {t : ℝ} (d : h.psi tau = cis t tau) (n : ℤ) :
    h.psi ((n:ℝ)*tau) = cis t ((n:ℝ)*tau) := by
  have f (a b : ℝ) : cis t (a+b) = cis t a * cis t b := by
    rw [cis,cis,cis,Complex.ofReal_add,mul_add,Complex.exp_add]
  induction n using Int.induction_on with
  | zero => simp [h.pzero,cis]
  | succ n ih => push_cast at *; rw [add_mul,one_mul,h.psi_add,ih,d,f]
  | pred n ih =>
    apply mul_right_cancel₀ (h.pnz tau)
    rw [← h.psi_add,d,← f]
    push_cast at *
    rw [sub_mul,one_mul,sub_add_cancel,ih]

/-- If `e^(i x) = 1`, then the phase of `e^x` is `e^(i t x)`. -/
lemma period_V {t : ℝ} (d : h.psi tau = cis t tau) (hx : IsSelfAdjoint x)
    (e : E 1 x = 1) (nq : q ≠ 0) (l : x*q = 0) : h.V x = E t x := by
  apply finite_test hx (period_finite hx e)
  intro a ha p hp eq
  rw [Epoint t eq]
  by_cases nz : a = 0
  · rw [nz,zero_smul] at eq
    simp [h.fix hx eq,nz,cis]
  have c : Commute x p := by
    have g := congrArg star eq
    rw [star_mul,hx.star_eq,hp.isSelfAdjoint.star_eq,star_smul,hp.isSelfAdjoint.star_eq,star_trivial a] at g
    exact eq.trans g.symm
  have b : (a • p)*q = 0 := by rw [← eq,c.eq,mul_assoc,l,mul_zero]
  have r : p ≠ 1 := by
    intro g
    rw [g,smul_mul_assoc,one_mul] at b
    exact smul_ne_zero nz nq b
  rw [h.V_local hx (scalar_sa hp a) (c.smul_right a) nq l b
    (q := p) (by rw [eq,smul_mul_assoc,hp.isIdempotentElem.eq]),h.V_smul_proj a hp r]
  obtain ⟨n,rfl⟩ := period_spec hx e ha
  rw [h.angle_int d]

/-- The phase of `e^x`, divided by `e^(i t x)`. -/
def D (h : Rule s) (t : ℝ) (x : Op H) := h.V x * E (-t) x

variable {t : ℝ}

omit [Fact (¬ FiniteDimensional ℂ H)] in
lemma Dunit (t : ℝ) (hx : IsSelfAdjoint x) : h.D t x ∈ unitary (Op H) :=
  (unitary _).mul_mem (h.rep hx).1 (Eunit _ hx)

omit [Fact (¬ FiniteDimensional ℂ H)] in
lemma Dcomm (t : ℝ) (hx : IsSelfAdjoint x) (c : Commute y x) : Commute y (h.D t x) :=
  (h.V_commute hx c).mul_right ((c.smul_right _).exp_right)

omit [Fact (¬ FiniteDimensional ℂ H)] in
lemma Dadd (t : ℝ) (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y) (c : Commute x y)
    (np : p ≠ 0) (e : x*p = 0) (f : y*p = 0) :
    h.D t (x+y) = h.D t x * h.D t y := by
  have m : Commute (E (-t) x) (h.V y) := ((h.V_commute hy c).smul_left _).exp_left
  rw [D,D,D,h.V_add hx hy c np e f,Eadd _ c,← mul_assoc,← mul_assoc,mul_assoc (h.V x) (h.V y),← m.eq]
  simp only [mul_assoc]

omit [Fact (¬ FiniteDimensional ℂ H)] in
lemma Dinter (t : ℝ) (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y)
    {j : Op H} (iso : star j*j = 1) (a : x*j = 0) (b : y*j = 0) (f : x*v = v*y) :
    h.D t x * v = v * h.D t y := by
  rw [D,D,mul_assoc,Einter _ f,← mul_assoc,h.V_intertwine hx hy iso a b f,mul_assoc]

/-- The quotient depends only on the unitary `e^(i x)`. -/
lemma Deq (d : h.psi tau = cis t tau) (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y)
    (c : Commute x y) (np : p ≠ 0) (e : x*p = 0) (f : y*p = 0)
    (l : E 1 x = E 1 y) : h.D t x = h.D t y := by
  have w := c.sub_left (Commute.refl y)
  have r : E 1 (x-y) = 1 := by
    have k := Eadd 1 w
    rw [sub_add_cancel,l] at k
    exact (show IsUnit (E 1 y) from isUnit_exp _).mul_right_cancel
      (k.symm.trans (one_mul _).symm)
  have g : (x-y)*p = 0 := by rw [sub_mul,e,f,sub_zero]
  have z := h.Dadd t (hx.sub hy) hy w np g f
  have a : h.D t (x-y) = 1 := by
    rw [D,h.period_V d (hx.sub hy) r np g,← Etime,add_neg_cancel]
    simp [E,exp_zero]
  rwa [sub_add_cancel,a,one_mul] at z
end Rule
end Twist.BH
