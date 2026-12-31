module

public import SequentialRules.Lib.Established


@[expose] public section

noncomputable section
open EuclideanJordan
namespace SequentialRules.ProofSupply

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

/-- A concrete normalization_fg3; no choice of a positive-cone extension is assumed. -/
def normalization_fg3 (x : J) : ℝ := max 1 (ouNorm x)

/-- Extend the left map using the order-unit normalization_fg3. -/
def coneLeft_fg3 (P : SequentialProduct J) (x : J) : J →L[ℝ] J :=
  normalization_fg3 x • leftMap P ((normalization_fg3 x)⁻¹ • x)

/-- Comparison on the interior of the cone, using the original Jordan Q. -/
def coneTheta_3 (P : SequentialProduct J) (x y : J) : J :=
  Q (inverseSqrt x) (coneLeft_fg3 P x y)

/-- Diagonal data in a fixed spin frame; eigenvalues need not be ordered. -/
def frameElement_fg3 {d : ℕ} (M : SpinModel J d) (v : Vec d) (lp lm : ℝ) : J :=
  M.equiv.symm (lp • spinAtom v + lm • spinAtom (-v))


-- sec:spin-nec.
-- Use continuous strict-effect representatives of the log-ratio path and evaluate on a spatial basis.
theorem spin_frame_group_3 (P : SequentialProduct J) {d : ℕ} (M : SpinModel J d) (v : sphere d)
    (O : ℝ → (Vec d →L[ℝ] Vec d))
    (hO : ∀ lp lm : ℝ, 0 < lp → 0 < lm → ∀ y : J,
      M.equiv (coneTheta_3 P (frameElement_fg3 M v.val lp lm) y) =
        ((M.equiv y).1, O (Real.log (lp / lm)) (M.equiv y).2))
    (he : ∀ x : J, StrictPositive x → IsEffect x → ∀ y, coneTheta_3 P x y = theta P x y) :
    Continuous O := by
  let p := M.equiv.symm (spinAtom v.val)
  let q := M.equiv.symm (spinAtom (-v.val))
  obtain ⟨hp', hpq', hpqsum⟩ := spin_atoms v.val v.property
  have hp : p * p = p := M.equiv.injective (by simpa [p, M.mul] using hp')
  have hq : q * q = q := M.equiv.injective (by
    simpa [q, M.mul] using (spin_atoms (-v.val) (by simpa using v.property)).1)
  have hpq : p * q = 0 := M.equiv.injective (by simpa [p, q, M.mul] using hpq')
  have hqp : q * p = 0 := (EuclideanJordanAlgebra.mul_comm q p).trans hpq
  have hsum : p + q = 1 := M.equiv.injective (by simpa [p, q, M.unit] using hpqsum)
  let D (a b : ℝ) := a • p + b • q
  have hD (a b : ℝ) : frameElement_fg3 M v.val a b = D a b := by
    simp [frameElement_fg3, D, p, q]
  have hDone : D 1 1 = 1 := by simpa [D] using hsum
  have hDmul (a b c e : ℝ) : D a b * D c e = D (a * c) (b * e) := by
    simp [D, mul_add, mul_smul_comm, hp, hq, hpq, hqp, smul_smul, mul_comm]
  have hDsub (a b c e : ℝ) : D a b - D c e = D (a - c) (b - e) := by
    dsimp only [D]
    module
  have hDpos (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Positive (D a b) := by
    refine ⟨D (Real.sqrt a) (Real.sqrt b), ?_⟩
    rw [hDmul, Real.mul_self_sqrt ha, Real.mul_self_sqrt hb]
  let lp (t : ℝ) := Real.exp (t - max t 0)
  let lm (t : ℝ) := Real.exp (-max t 0)
  let path (t : ℝ) := D (lp t) (lm t)
  have hlp (t : ℝ) : 0 < lp t := Real.exp_pos _
  have hlm (t : ℝ) : 0 < lm t := Real.exp_pos _
  have hlog (t : ℝ) : Real.log (lp t / lm t) = t := by
    simp only [lp, lm, ← Real.exp_sub, Real.log_exp, sub_neg_eq_add, sub_add_cancel]
  have hpath (t : ℝ) : IsEffect (path t) ∧ StrictPositive (path t) := by
    have hp1 : lp t ≤ 1 := Real.exp_le_one_iff.mpr (sub_nonpos.mpr (le_max_left _ _))
    have hq1 : lm t ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))
    refine ⟨⟨hDpos _ _ (hlp t).le (hlm t).le, ?_⟩, ?_⟩
    · change Positive (1 - D (lp t) (lm t))
      rw [← hDone, hDsub]
      exact hDpos _ _ (sub_nonneg.mpr hp1) (sub_nonneg.mpr hq1)
    · let ε := min (lp t) (lm t)
      refine ⟨ε, lt_min (hlp t) (hlm t), ?_⟩
      change Positive (D (lp t) (lm t) - ε • (1 : J))
      have hε : ε • (1 : J) = D ε ε := by simp [← hsum, D, smul_add]
      rw [hε, hDsub]
      exact hDpos _ _ (sub_nonneg.mpr (min_le_left _ _)) (sub_nonneg.mpr (min_le_right _ _))
  have hclp : Continuous lp := by dsimp only [lp]; fun_prop
  have hclm : Continuous lm := by dsimp only [lm]; fun_prop
  have hcpath : Continuous path := (hclp.smul continuous_const).add (hclm.smul continuous_const)
  -- Compute the functional calculus in the two-atom frame, regardless of `resolve`.
  have hcfc (f : ℝ → ℝ) (a b : ℝ) : cfc f (D a b) = D (f a) (f b) := by
    let x := D a b
    let r := resolve x
    have hdiag (s : Fin r.n → ℝ) (i : Fin r.n) :
        (Finset.univ.sum fun j => s j • r.frame.p j) * r.frame.p i = s i • r.frame.p i := by
      rw [Finset.sum_mul, Finset.sum_eq_single i]
      · rw [smul_mul_assoc, r.frame.orthIdem.idem i]
      · intro j _ hj
        rw [smul_mul_assoc, r.frame.orthIdem.orth j i hj, smul_zero]
      · simp
    have hxmul (i : Fin r.n) : x * r.frame.p i = r.eigenvalue i • r.frame.p i :=
      (congrArg (fun z : J => z * r.frame.p i) r.equation).trans (hdiag _ i)
    have hx2 : x * x = Finset.univ.sum (fun i => (r.eigenvalue i * r.eigenvalue i) • r.frame.p i) := by
      calc
        x * x = x * (Finset.univ.sum fun i => r.eigenvalue i • r.frame.p i) :=
          congrArg (fun z : J => x * z) r.equation
        _ = _ := by simp only [Finset.mul_sum, mul_smul_comm, hxmul, smul_smul]
    have hpoly : x * x = (a + b) • x - (a * b) • (1 : J) := by
      change D a b * D a b = _
      rw [hDmul, ← hDone]
      dsimp only [D, x]
      module
    have hroots (i : Fin r.n) : r.eigenvalue i = a ∨ r.eigenvalue i = b := by
      have h := congrArg (fun z : J => z * r.frame.p i) hpoly
      simp only [hx2, hdiag, sub_mul, smul_mul_assoc, hxmul, smul_smul,
        EuclideanJordanAlgebra.one_mul, ← sub_smul] at h
      have hcoeff : r.eigenvalue i * r.eigenvalue i = (a + b) * r.eigenvalue i - a * b :=
        smul_left_injective ℝ (r.frame.primitive i).ne_zero h
      have hr : (r.eigenvalue i - a) * (r.eigenvalue i - b) = 0 := by
        linear_combination hcoeff
      exact (mul_eq_zero.mp hr).imp sub_eq_zero.mp sub_eq_zero.mp
    let u := (f a - f b) / (a - b)
    let w := f b - u * b
    have hu : u * (a - b) = f a - f b := by
      by_cases hab : a = b
      · simp [hab]
      · exact div_mul_cancel₀ _ (sub_ne_zero.mpr hab)
    have ha : f a = u * a + w := by
      dsimp only [w]
      rw [mul_sub] at hu
      linarith only [hu]
    have hb : f b = u * b + w := by dsimp only [w]; ring
    have hf (i : Fin r.n) : f (r.eigenvalue i) = u * r.eigenvalue i + w :=
      (hroots i).elim (fun hi => by rw [hi]; exact ha) (fun hi => by rw [hi]; exact hb)
    change (Finset.univ.sum fun i => f (r.eigenvalue i) • r.frame.p i) = _
    calc
      _ = u • x + w • (1 : J) := by
        simp_rw [hf, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
        rw [← r.equation, r.frame.complete]
      _ = _ := by
        rw [ha, hb, ← hDone]
        dsimp only [x, D]
        module
  have hcinv : Continuous (fun t => inverseSqrt (path t)) := by
    have hcp := (Real.continuous_sqrt.comp hclp).inv₀
      (fun t => ne_of_gt (Real.sqrt_pos.2 (hlp t)))
    have hcq := (Real.continuous_sqrt.comp hclm).inv₀
      (fun t => ne_of_gt (Real.sqrt_pos.2 (hlm t)))
    exact ((hcp.smul (continuous_const (y := p))).add (hcq.smul (continuous_const (y := q)))).congr
      (fun t => (hcfc (fun z => (Real.sqrt z)⁻¹) (lp t) (lm t)).symm)
  -- Use S2 in the norm in which it is stated, then transfer back to the supplied topology.
  have hsp (b : J) (hb : IsEffect b) : Continuous (fun t => P.sp (path t) b) := by
    apply continuous_iff_seqContinuous.mpr
    intro s t hs
    have hd := (order_norm_topology (path ∘ s) (path t)).mpr ((hcpath.tendsto t).comp hs)
    apply (order_norm_topology ((fun t => P.sp (path t) b) ∘ s) (P.sp (path t) b)).mp
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro r hr
      exact Filter.Eventually.of_forall fun n =>
        hr.trans_le (Real.sInf_nonneg fun _ hx => hx.1)
    · intro ε hε
      obtain ⟨δ, hδ, hS⟩ := P.S2 b hb (path t) (hpath t).1 ε hε
      filter_upwards [(tendsto_order.1 hd).2 δ hδ] with n hn
      exact hS (path (s n)) (hpath (s n)).1 hn
  have hleft (y : J) : Continuous (fun t => leftMap P (path t) y) := by
    have hy : y ∈ Submodule.span ℝ {a : J | IsEffect a} := by
      rw [(SequentialRules.span (J := J)).2]
      exact Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem b hb =>
      exact (hsp b hb).congr (fun t => ((leftMap_spec P _ (hpath t).1).1 b hb).symm)
    | zero => simpa only [map_zero] using (continuous_const (X := ℝ) (y := (0 : J)))
    | add _ _ _ _ hu hw => simpa only [map_add] using hu.fun_add hw
    | smul r _ _ hu => simpa only [map_smul] using (continuous_const (y := r)).fun_smul hu
  let B : J →L[ℝ] (J →L[ℝ] J) :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (jmulₗ J)).toContinuousLinearMap
  have hmul {f g : ℝ → J} (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun t => f t * g t) := (B.continuous.comp hf).clm_apply hg
  apply continuous_clm_apply.mpr
  intro w
  let y := M.equiv.symm (0, w)
  have hy : M.equiv y = (0, w) := M.equiv.apply_symm_apply _
  have hθ : Continuous (fun t => theta P (path t) y) :=
    (continuous_const.smul (hmul hcinv (hmul hcinv (hleft y)))).sub
      (hmul (hmul hcinv hcinv) (hleft y))
  have hcM : Continuous M.equiv := M.equiv.toLinearMap.continuous_of_finiteDimensional
  refine (hcM.comp hθ).snd.congr ?_
  intro t
  have h := hO (lp t) (lm t) (hlp t) (hlm t) y
  rw [hD, hlog, he (path t) (hpath t).2 (hpath t).1 y, hy] at h
  exact congrArg Prod.snd h

end SequentialRules.ProofSupply
