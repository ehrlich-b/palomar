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

theorem spin_generator_formula_operator (P : SequentialProduct J) {d : ℕ} (M : SpinModel J d) (hd : 2 ≤ d) (A : AxisField d)
    (hA : ∀ v : sphere d, IsGenerator P M v.val (A.A v.val)) (he : ∀ x : J, StrictPositive x → IsEffect x → ∀ y, coneTheta P x y = theta P x y) (a b : J) (ha : IsEffect a) (hi : StrictPositive a)
    (hb : IsEffect b) (hs : (M.equiv a).2 ≠ 0) :
    ∃ y : J, P.sp a b = Q (sqrt a) y ∧
      M.equiv y = ((M.equiv b).1, spinRotation A (M.equiv a) (M.equiv b).2) := by
  let α := (M.equiv a).1
  let u := (M.equiv a).2
  let r := ‖u‖
  let v := r⁻¹ • u
  have hr : r ≠ 0 := norm_ne_zero_iff.mpr hs
  have hv : ‖v‖ = 1 := by
    simp [v, norm_smul, r, hr]
  have hpos := hi
  obtain ⟨ε, hε, z, hz⟩ := hpos
  have hlt : r < α := by
    have h := congrArg (fun x => M.equiv x) hz
    rw [M.mul, map_sub, map_smul, M.unit] at h
    have hscalar : (M.equiv z).1 ^ 2 + ‖(M.equiv z).2‖ ^ 2 = α - ε := by
      simpa [spinMul, spinUnit, pow_two, real_inner_self_eq_norm_sq, α] using congrArg Prod.fst h
    have hvec : (2 * (M.equiv z).1) • (M.equiv z).2 = u := by
      simpa [spinMul, spinUnit, two_mul, add_smul, u] using congrArg Prod.snd h
    have hnorm : r = 2 * |(M.equiv z).1| * ‖(M.equiv z).2‖ := by
      change ‖u‖ = _
      rw [← hvec, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [sq_nonneg (|(M.equiv z).1| - ‖(M.equiv z).2‖), sq_abs (M.equiv z).1]
  have hframe : frameElement M v (α + r) (α - r) = a := by
    apply M.equiv.injective
    rw [LinearEquiv.apply_symm_apply]
    apply Prod.ext
    · change (α + r) * (1 / 2) + (α - r) * (1 / 2) = α
      ring
    · change (α + r) • ((1 / 2 : ℝ) • v) + (α - r) • ((1 / 2 : ℝ) • -v) = u
      have hscale : r • v = u := by simp [v, smul_smul, hr]
      rw [← hscale]
      module
  refine ⟨theta P a b, ?_, ?_⟩
  · let R := resolve a
    let diag (f : ℝ → ℝ) : J := ∑ i, f (R.eigenvalue i) • R.frame.p i
    have ha_diag : a = diag id := R.equation
    have hunit : diag (fun _ => 1) = (1 : J) := by simpa [diag] using R.frame.complete
    have hshift : a - ε • (1 : J) = diag (fun t => t - ε) := by
      calc
        _ = diag id - ε • diag (fun _ => 1) := congrArg₂ (fun x y : J => x - ε • y)
          ha_diag hunit.symm
        _ = _ := by simp [diag, sub_smul, Finset.sum_sub_distrib, Finset.smul_sum]
    have hSoS : IsSoS (jmulₗ J) (a - ε • (1 : J)) := by
      rw [isSoS_iff_exists_sq jmulₗ_comm jmulₗ_jordan jmulₗ_formallyReal jmulₗ_inner_assoc
        (1 : J) jmulₗ_one_mul]
      exact ⟨z, hz.symm⟩
    have heig (i : Fin R.n) : ε ≤ R.eigenvalue i := by
      apply sub_nonneg.mp
      exact nonneg_coeff_of_isSoS jmulₗ_comm jmulₗ_jordan jmulₗ_inner_assoc
        R.frame.orthIdem.idem R.frame.orthIdem.orth hshift hSoS (R.frame.primitive i).ne_zero
    have hmul (f g : ℝ → ℝ) : diag f * diag g = diag (fun t => f t * g t) := by
      unfold diag
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · rw [smul_mul_assoc, mul_smul_comm, R.frame.orthIdem.idem i, smul_smul]
      · intro j _ hji
        rw [smul_mul_assoc, mul_smul_comm, R.frame.orthIdem.orth i j hji.symm, smul_zero, smul_zero]
      · simp
    have hinvmul : sqrt a * inverseSqrt a = 1 := by
      change diag Real.sqrt * diag (fun t => (Real.sqrt t)⁻¹) = 1
      rw [hmul Real.sqrt (fun t => (Real.sqrt t)⁻¹)]
      refine (Finset.sum_congr rfl (fun i _ => ?_)).trans hunit
      dsimp only
      rw [mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.2 (hε.trans_le (heig i))))]
    let spinQ (x y : Spin d) : Spin d :=
      ((x.1 ^ 2 + inner ℝ x.2 x.2) * y.1 + 2 * x.1 * inner ℝ x.2 y.2,
        (x.1 ^ 2 - inner ℝ x.2 x.2) • y.2 + (2 * x.1 * y.1 + 2 * inner ℝ x.2 y.2) • x.2)
    have hQ (x y : J) : M.equiv (Q x y) = spinQ (M.equiv x) (M.equiv y) := by
      apply Prod.ext <;>
        simp only [Q, map_sub, map_smul, M.mul, spinQ, spinMul, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      · ring
      · module
    have hcomp (s c : ℝ) (x : Vec d) (w : Spin d) :
        spinQ (s, x) (spinQ (c * s, (-c) • x) w) = (c * (s ^ 2 - inner ℝ x x)) ^ 2 • w := by
      apply Prod.ext <;>
        simp only [spinQ, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          inner_add_right, real_inner_smul_left, real_inner_smul_right]
      · ring
      · module
    let p := M.equiv (sqrt a)
    let q := M.equiv (inverseSqrt a)
    -- A nontrivial spin atom rules out the unit as a primitive idempotent.
    have primitive_ne_one {e : J} (he' : IsPrimitive e) : e ≠ 1 := by
      intro heq
      subst e
      obtain ⟨_, _, hmin⟩ := he'
      let j : Fin d := ⟨0, by omega⟩
      let w := EuclideanSpace.single j (1 : ℝ)
      have hw : ‖w‖ = 1 := by simp [w]
      let f : J := M.equiv.symm (spinAtom w)
      have hf : M.equiv f = spinAtom w := M.equiv.apply_symm_apply _
      have hff : f * f = f := by
        apply M.equiv.injective
        rw [M.mul, hf]
        apply Prod.ext
        · norm_num [spinMul, spinAtom, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, hw]
        · simp only [spinMul, spinAtom]
          module
      rcases hmin f hff (EuclideanJordanAlgebra.one_mul f) with h | h
      · rw [h, map_zero] at hf
        have hfst := congrArg Prod.fst hf
        norm_num [spinAtom] at hfst
      · rw [h, M.unit] at hf
        have hfst := congrArg Prod.fst hf
        norm_num [spinAtom, spinUnit] at hfst
    have hprim (i : Fin R.n) : (M.equiv (R.frame.p i)).1 = 1 / 2 := by
      let e := R.frame.p i
      let x := M.equiv e
      have hx : spinMul x x = x :=
        (M.mul e e).symm.trans (congrArg M.equiv (R.frame.orthIdem.idem i))
      change x.1 = 1 / 2
      by_contra hne
      have hvec : x.1 • x.2 + x.1 • x.2 = x.2 := congrArg Prod.snd hx
      have hzero : (x.1 + x.1 - 1) • x.2 = 0 := by
        rw [sub_smul, add_smul, hvec, one_smul, sub_self]
      have hx0 := (smul_eq_zero.mp hzero).resolve_left (by intro heq; apply hne; linarith)
      have hscal : x.1 * x.1 + inner ℝ x.2 x.2 = x.1 := congrArg Prod.fst hx
      rw [hx0, inner_zero_left, add_zero] at hscal
      have hm : x.1 * (x.1 - 1) = 0 := by linear_combination hscal
      rcases mul_eq_zero.mp hm with h | h
      · apply (R.frame.primitive i).ne_zero
        apply M.equiv.injective
        rw [map_zero]
        exact Prod.ext h hx0
      · apply primitive_ne_one (R.frame.primitive i)
        apply M.equiv.injective
        rw [M.unit]
        exact Prod.ext (sub_eq_zero.mp h) hx0
    have hp : p.1 ≠ 0 := by
      apply ne_of_gt ((Real.sqrt_pos.2 hε).trans_le ?_)
      change Real.sqrt ε ≤ (M.equiv (diag Real.sqrt)).1
      rw [show Real.sqrt ε = (M.equiv (Real.sqrt ε • (1 : J))).1 by simp [M.unit, spinUnit],
        ← hunit]
      simp only [diag, one_smul, Finset.smul_sum, map_sum, map_smul, Prod.fst_sum,
        Prod.smul_fst, smul_eq_mul, hprim]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (heig i)) (by norm_num)
    have hpq : spinMul p q = spinUnit d := by
      dsimp only [p, q]
      rw [← M.mul, hinvmul, M.unit]
    let c := p.1⁻¹ * q.1
    have hc1 : c * p.1 = q.1 := by
      dsimp only [c]
      rw [mul_right_comm, inv_mul_cancel₀ hp, one_mul]
    have hc2 : q.2 = (-c) • p.2 := by
      have h : p.1 • q.2 + q.1 • p.2 = 0 := congrArg Prod.snd hpq
      have hh := congrArg (fun w : Vec d => p.1⁻¹ • w) h
      simp only [smul_add, smul_smul, inv_mul_cancel₀ hp, one_smul, smul_zero] at hh
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left hh
    have hc : c * (p.1 ^ 2 - inner ℝ p.2 p.2) = 1 := by
      have h : p.1 * q.1 + inner ℝ p.2 q.2 = 1 := congrArg Prod.fst hpq
      rw [hc2, real_inner_smul_right, ← hc1] at h
      linear_combination h
    rw [← (leftMap_spec P a ha).1 b hb, theta]
    apply M.equiv.injective
    rw [hQ, hQ]
    let w := M.equiv (leftMap P a b)
    change w = spinQ (p.1, p.2) (spinQ q w)
    have hq : q = (c * p.1, (-c) • p.2) := Prod.ext hc1.symm hc2
    rw [hq, hcomp, hc, one_pow, one_smul]
  · have hgen := (hA ⟨v, hv⟩).2.2 (α + r) (α - r)
      (by linarith [norm_nonneg u]) (sub_pos.mpr hlt) b
    rw [hframe, he a hi ha b] at hgen
    have hbranch : ¬ ((M.equiv a).2 = 0 ∨ (M.equiv a).1 ≤ ‖(M.equiv a).2‖) :=
      not_or.mpr ⟨hs, not_le.mpr hlt⟩
    simpa only [spinRotation, if_neg hbranch] using hgen
