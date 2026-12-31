module

public import SequentialRules.Lib.Established


@[expose] public section

noncomputable section
open scoped BigOperators
open EuclideanJordan
namespace SequentialRules.Master

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

/-- The extended operator action and the invariants needed when differentiating it. -/
structure FrameAction (P : SequentialProduct J) {n : ℕ} (F : JordanFrame J n) where
  toFun : (Fin n → ℝ) → J →L[ℝ] J
  continuous : Continuous toFun
  zero : toFun 0 = ContinuousLinearMap.id ℝ J
  add : ∀ r s, toFun (r+s) = (toFun r).comp (toFun s)
  agrees : ∀ r, (∀ i, r i ≤ 0) → ∀ x, toFun r x = theta P (twistElt F r) x
  map_mul : ∀ r x y, toFun r (x*y) = toFun r x * toFun r y
  fix : ∀ r i, toFun r (F.p i) = F.p i
  corner : ∀ r i j, i ≠ j → r i = r j → ∀ x, x ∈ Block F i j → toFun r x = x

theorem frame_action_exponential {P : SequentialProduct J} {n : ℕ} {F : JordanFrame J n}
    (A : FrameAction P F) :
    ∃ D : (Fin n → ℝ) →L[ℝ] (J →L[ℝ] J),
      HasFDerivAt A.toFun D 0 ∧ ∀ r, A.toFun r = NormedSpace.exp (D r) := by
  have : CompleteSpace J := FiniteDimensional.complete ℝ J
  have hex (r : Fin n → ℝ) : ∃ d : J →L[ℝ] J, ∀ t : ℝ,
      A.toFun (t • r) = NormedSpace.exp (t • d) :=
    (SequentialRules.one_parameter_automatic (fun t : ℝ => A.toFun (t • r))
      (A.continuous.comp (continuous_id.smul continuous_const))
      (by simpa only [zero_smul] using A.zero)
      (fun s t => by rw [add_smul, A.add])).exists
  choose d hd using hex
  have hder (r : Fin n → ℝ) : HasDerivAt (fun t : ℝ => A.toFun (t • r)) (d r) 0 := by
    simpa only [hd, zero_smul, NormedSpace.exp_zero, one_mul] using
      hasDerivAt_exp_smul_const (d r) (0 : ℝ)
  have hzero : A.toFun 0 = (1 : J →L[ℝ] J) := A.zero
  have hadd (r s : Fin n → ℝ) : A.toFun (r + s) = A.toFun r * A.toFun s := A.add r s
  let L : (Fin n → ℝ) →ₗ[ℝ] (J →L[ℝ] J) := {
    toFun := d
    map_add' := fun r s => by
      apply (hder (r + s)).unique
      have hp : HasDerivAt (fun t : ℝ => A.toFun (t • r) * A.toFun (t • s))
          (d r + d s) 0 := by
        simpa only [zero_smul, hzero, mul_one, one_mul] using (hder r).fun_mul (hder s)
      exact hp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
        simp only [smul_add, hadd])
    map_smul' := fun c r => by
      have h := (hder r).scomp_of_eq (0 : ℝ) (hasDerivAt_mul_const c) (by simp)
      apply (hder (c • r)).unique
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
        simp only [Function.comp_apply, smul_smul]) }
  let D := L.toContinuousLinearMap
  have hD (r : Fin n → ℝ) : A.toFun r = NormedSpace.exp (D r) := by
    change A.toFun r = NormedSpace.exp (d r)
    simpa only [one_smul] using hd r 1
  refine ⟨D, ?_, hD⟩
  have hExp : HasFDerivAt NormedSpace.exp (ContinuousLinearMap.id ℝ _) (D 0) := by
    simpa only [map_zero, ContinuousLinearMap.one_def] using
      (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := J →L[ℝ] J))
  rw [show A.toFun = NormedSpace.exp ∘ D from funext hD]
  simpa only [ContinuousLinearMap.id_comp] using hExp.comp 0 D.hasFDerivAt

theorem frame_action_differential {P : SequentialProduct J} {n : ℕ} {F : JordanFrame J n}
    (A : FrameAction P F) (D : (Fin n → ℝ) →L[ℝ] (J →L[ℝ] J))
    (hD : HasFDerivAt A.toFun D 0) :
    (∀ r, Derivation (D r).toLinearMap) ∧ ∀ r i, D r (F.p i) = 0 := by
  have forR (r : Fin n → ℝ) :
      (∀ x y, D r (x * y) = D r x * y + x * D r y) ∧
        ∀ i, D r (F.p i) = 0 := by
    let q : ℝ →L[ℝ] (Fin n → ℝ) := (1 : ℝ →L[ℝ] ℝ).smulRight r
    have hline : HasFDerivAt (fun t : ℝ => t • r) q 0 := by
      simpa [q] using (q.hasFDerivAt (x := (0 : ℝ)))
    have hD0 : HasFDerivAt A.toFun D ((0 : ℝ) • r) := by
      simpa using hD
    have hpath : HasFDerivAt (fun t : ℝ => A.toFun (t • r)) (D.comp q) 0 := by
      simpa [Function.comp_def, q] using hD0.comp 0 hline
    have hdir (z : J) : (D.comp q).flip z 1 = D r z := by
      change D (q 1) z = D r z
      simp [q]
    have hEval (z : J) : HasFDerivAt (fun t : ℝ => A.toFun (t • r) z)
        ((D.comp q).flip z) 0 := by
      have h := hpath.clm_apply (hasFDerivAt_const z (0 : ℝ))
      simpa using h
    let L : J → J →ₗ[ℝ] J := fun x =>
      { toFun := fun y => x * y
        map_add' := by
          intro y z
          change x * (y + z) = x * y + x * z
          rw [EuclideanJordanAlgebra.mul_comm x (y + z), EuclideanJordanAlgebra.add_mul,
            EuclideanJordanAlgebra.mul_comm y x, EuclideanJordanAlgebra.mul_comm z x]
        map_smul' := by
          intro c y
          change x * (c • y) = c • (x * y)
          rw [EuclideanJordanAlgebra.mul_comm x (c • y), EuclideanJordanAlgebra.smul_mul,
            EuclideanJordanAlgebra.mul_comm y x] }
    let B₀ : J →ₗ[ℝ] (J →L[ℝ] J) :=
      { toFun := fun x => ⟨L x, (L x).continuous_of_finiteDimensional⟩
        map_add' := by
          intro x y
          ext z
          exact EuclideanJordanAlgebra.add_mul x y z
        map_smul' := by
          intro c x
          ext y
          exact EuclideanJordanAlgebra.smul_mul c x y }
    let B : J →L[ℝ] (J →L[ℝ] J) := ⟨B₀, B₀.continuous_of_finiteDimensional⟩
    have hB (x y : J) : B x y = x * y := rfl
    constructor
    · intro x y
      have hleft := hEval (x * y)
      have hx := hEval x
      have hy := hEval y
      have hBx : HasFDerivAt (fun t : ℝ => B (A.toFun (t • r) x))
          (B.comp ((D.comp q).flip x)) 0 := by
        have hBder : HasFDerivAt (fun z : J => B z) B
            (A.toFun ((0 : ℝ) • r) x) := B.hasFDerivAt
        have h := hBder.comp 0 hx
        simpa [Function.comp_def] using h
      have hprod : HasFDerivAt
          (fun t : ℝ => (A.toFun (t • r) x) * (A.toFun (t • r) y))
          ((B (A.toFun ((0 : ℝ) • r) x)).comp ((D.comp q).flip y) +
            (B.comp ((D.comp q).flip x)).flip (A.toFun ((0 : ℝ) • r) y)) 0 := by
        have h := hBx.clm_apply hy
        simpa only [hB] using h
      have hder : D r (x * y) = x * D r y + D r x * y := by
        have heq := hleft.unique (hprod.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t => A.map_mul (t • r) x y))
        have heval := congrArg (fun f : ℝ →L[ℝ] J => f 1) heq
        simpa [A.zero, hB, hdir] using heval
      calc
        D r (x * y) = x * D r y + D r x * y := hder
        _ = D r x * y + x * D r y := by rw [add_comm]
    · intro i
      have hp := hEval (F.p i)
      have hc : HasFDerivAt (fun _ : ℝ => F.p i) (0 : ℝ →L[ℝ] J) 0 :=
        hasFDerivAt_const (F.p i) (0 : ℝ)
      have hevent : (fun _ : ℝ => F.p i) =ᶠ[nhds (0 : ℝ)]
          (fun t => A.toFun (t • r) (F.p i)) :=
        Filter.Eventually.of_forall fun t => (A.fix (t • r) i).symm
      have heq := hc.unique (hp.congr_of_eventuallyEq hevent)
      have heval := congrArg (fun f : ℝ →L[ℝ] J => f 1) heq
      simpa [hdir] using heval.symm
  constructor
  · intro r
    change ∀ x y, D r (x * y) = D r x * y + x * D r y
    exact (forR r).1
  · intro r i
    exact (forR r).2 i

theorem frame_action_hyperplane {P : SequentialProduct J} {n : ℕ} {F : JordanFrame J n}
    (A : FrameAction P F) (D : (Fin n → ℝ) →L[ℝ] (J →L[ℝ] J))
    (hD : HasFDerivAt A.toFun D 0) (i j : Fin n) (hij : i ≠ j)
    (r : Fin n → ℝ) (hr : r i = r j) (x : J) (hx : x ∈ Block F i j) :
    D r x = 0 := by
  let ev : (J →L[ℝ] J) →L[ℝ] J := ContinuousLinearMap.apply ℝ J x
  let line : ℝ →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.toSpanSingleton ℝ r
  have hd₁ : HasFDerivAt (ev ∘ A.toFun) (ev.comp D) (line 0) := by
    simpa only [map_zero] using ev.hasFDerivAt.comp (0 : Fin n → ℝ) hD
  have hd := hd₁.comp 0 line.hasFDerivAt
  have hfun : (ev ∘ A.toFun) ∘ line = fun _ : ℝ => x := by
    funext t
    exact A.corner (t • r) i j hij (by simp only [Pi.smul_apply, hr]) x hx
  rw [hfun] at hd
  have hzero := hd.unique (hasFDerivAt_const x (0 : ℝ))
  simpa [ev, line] using congrArg (fun L : ℝ →L[ℝ] J => L 1) hzero

/-- Algebraic properties of the differential used by both per-frame branches. -/
def FrameDifferential {n : ℕ} (F : JordanFrame J n)
    (D : (Fin n → ℝ) →L[ℝ] (J →L[ℝ] J)) : Prop :=
  (∀ r, Derivation (D r).toLinearMap) ∧ (∀ r i, D r (F.p i) = 0) ∧
    ∃ T : Fin n → Fin n → J →ₗ[ℝ] J, ∀ r i j x, i ≠ j → x ∈ Block F i j →
      D r x = (r i-r j) • T i j x

/-- A unitary matrix whose labelled columns represent the frame atoms. -/
def BasisRep {n : ℕ} (M : ComplexModel J n) (F : JordanFrame J n)
    (U : Matrix.unitaryGroup (Fin n) ℂ) : Prop :=
  ∀ i, M.map (F.p i) = adjointAction (U : Matrix (Fin n) (Fin n) ℂ) (coordDiag i)

theorem frame_log_parameters {n : ℕ} (F : JordanFrame J n) (a : J)
    (ha : IsEffect a) (hi : StrictPositive a) (hd : Diagonal F.p a) :
    ∃ r : Fin n → ℝ, (∀ i, r i ≤ 0) ∧ a = twistElt F r := by
  classical
  obtain ⟨lam, hlam⟩ := hd
  have horthInner (i j : Fin n) (hij : i ≠ j) :
      inner ℝ (F.p i) (F.p j) = 0 := by
    calc
      inner ℝ (F.p i) (F.p j) = inner ℝ ((F.p i) * (F.p i)) (F.p j) := by
        rw [F.orthIdem.idem i]
      _ = inner ℝ (F.p i) ((F.p i) * (F.p j)) :=
        EuclideanJordanAlgebra.inner_assoc (F.p i) (F.p i) (F.p j)
      _ = 0 := by rw [F.orthIdem.orth i j hij]; simp
  have hdiag (c : Fin n → ℝ) (i : Fin n) :
      inner ℝ (∑ j, c j • F.p j) (F.p i) = c i * inner ℝ (F.p i) (F.p i) := by
    rw [sum_inner]
    simp_rw [real_inner_smul_left]
    rw [Finset.sum_eq_single_of_mem _ (Finset.mem_univ i)]
    intro j _ hji
    rw [horthInner j i hji]
    simp
  have hnorm (i : Fin n) : 0 < inner ℝ (F.p i) (F.p i) :=
    (real_inner_self_pos).2 (F.primitive i).ne_zero
  have hposFrame (i : Fin n) : Positive (F.p i) :=
    ⟨F.p i, F.orthIdem.idem i⟩
  have hA (i : Fin n) : inner ℝ a (F.p i) = lam i * inner ℝ (F.p i) (F.p i) := by
    rw [hlam]
    exact hdiag lam i
  have hone (i : Fin n) : inner ℝ (1 : J) (F.p i) = inner ℝ (F.p i) (F.p i) := by
    rw [← F.complete]
    simpa using hdiag (fun _ => (1 : ℝ)) i
  have hupperPos : Positive (1 - a) := ha.2
  obtain ⟨ε, hε, hstrictPos⟩ := hi
  have hupper (i : Fin n) : inner ℝ (1 - a) (F.p i) = (1 - lam i) * inner ℝ (F.p i) (F.p i) := by
    rw [inner_sub_left, hone i, hA i]
    ring
  have hstrict (i : Fin n) :
      inner ℝ (a - ε • (1 : J)) (F.p i) = (lam i - ε) * inner ℝ (F.p i) (F.p i) := by
    rw [inner_sub_left, real_inner_smul_left, hA i, hone i]
    ring
  have hlam_pos (i : Fin n) : 0 < lam i := by
    have hp := (SequentialRules.square_cone_selfdual a).mp ha.1 (F.p i) (hposFrame i)
    rw [hA i] at hp
    have hq := (SequentialRules.square_cone_selfdual (a - ε • (1 : J))).mp hstrictPos
      (F.p i) (hposFrame i)
    rw [hstrict i] at hq
    nlinarith [hnorm i, hε]
  have hlam_le_one (i : Fin n) : lam i ≤ 1 := by
    have hp := (SequentialRules.square_cone_selfdual (1 - a)).mp hupperPos (F.p i) (hposFrame i)
    rw [hupper i] at hp
    nlinarith [hnorm i]
  refine ⟨fun i => Real.log (lam i), ?_, ?_⟩
  · intro i
    exact Real.log_nonpos (le_of_lt (hlam_pos i)) (hlam_le_one i)
  · rw [hlam]
    change (∑ i, lam i • F.p i) = ∑ i, Real.exp (Real.log (lam i)) • F.p i
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.exp_log (hlam_pos i)]

end SequentialRules.Master
