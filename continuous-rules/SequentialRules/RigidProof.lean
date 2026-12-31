module

public import SequentialRules.Lib.Established
public import SequentialRules.Lib.OrderAuto
public import SequentialRules.Master.Cone
public import SequentialRules.Master.Coordinates
public import SequentialRules.Master.Diagonal
public import SequentialRules.Master.Differential
public import SequentialRules.Master.Generator
public import SequentialRules.Master.Reduction
public import SequentialRules.Master.Rigidity
public import SequentialRules.Split.Foundation.FrameCalculus
public import SequentialRules.Split.Foundation.Frames
public import SequentialRules.Split.Foundation.Order
public import SequentialRules.Split.Foundation.Quadratic
public import SequentialRules.Split.Foundation.Scalars
public import SequentialRules.Split.Classification.Jordan
public import SequentialRules.Split.Steps.RankOne
public import SequentialRules.Split.Analysis.inverse_sqrt_continuous
public import Mathlib.Analysis.Calculus.FDeriv.Basic

@[expose] public section

noncomputable section
open scoped BigOperators
open EuclideanJordan
namespace SequentialRules
variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

/-- sqrt_spec: §2.1. The spectral positive square root squares to its input. -/
theorem sqrt_spec (a : J) (ha : Positive a) : Positive (sqrt a) ∧ sqrt a*sqrt a = a := by
  exact SequentialRules.Split.sqrt_spec a ha

/-- sqrt_continuous: §2.1; prop:singular. Square root is continuous on the positive cone. -/
theorem sqrt_continuous : ContinuousOn (sqrt : J → J) {a | Positive a} := by
  exact SequentialRules.Split.sqrt_continuous

/-- q_order_inverse: §2.1; F3. Quadratic square-root maps have positive quadratic inverse at strictly positive inputs. -/
theorem q_order_inverse (a : J) (ha : StrictPositive a) : (∀ x, Q (inverseSqrt a) (Q (sqrt a) x) = x) ∧ (∀ x, Q (sqrt a) (Q (inverseSqrt a) x) = x) ∧ (∀ x, Positive x → Positive (Q (sqrt a) x)) ∧ (∀ x, Positive x → Positive (Q (inverseSqrt a) x)) ∧ Q (sqrt a) 1 = a := by
  exact SequentialRules.Split.q_order_inverse a ha

/-- order_auto_jordan: §2.1; F4. Unital linear square-cone order automorphisms preserve the Jordan product. -/
theorem order_auto_jordan (g : J ≃ₗ[ℝ] J) (hu : g 1 = 1) (ho : ∀ x, Positive (g x) ↔ Positive x) : JordanAuto g := by
  have horder (x : J) : IsSoS (jmulₗ J) x ↔ IsSoS (jmulₗ J) (g x) := by
    simpa only [← positive_iff_isSoS] using (ho x).symm
  exact ⟨hu, orderIso_preservesJordan (jmulₗ J) jmulₗ_comm jmulₗ_jordan
    jmulₗ_formallyReal 1 jmulₗ_one_mul g hu horder⟩

/-- left_norm: lem:homog(iii). The order-unit operator norm equals the norm of a. -/
theorem left_norm (P : SequentialProduct J) (a : J) (ha : IsEffect a) : sSup {r : ℝ | ∃ x : J, ouNorm x ≤ 1 ∧ r = ouNorm (leftMap P a x)} = ouNorm a := by
  exact SequentialRules.Split.left_norm P a ha

/-- scalars: lem:scalars. Scalar compatibility, scalar left maps, and first-slot homogeneity. -/
theorem scalars (P : SequentialProduct J) (a : J) (ha : IsEffect a) (q : ℝ) (hq : q ∈ Set.Icc 0 1) : Compatible P.sp a (q • (1 : J)) ∧ leftMap P (q • (1 : J)) = q • ContinuousLinearMap.id ℝ J ∧ leftMap P (q • a) = q • leftMap P a := by
  exact SequentialRules.Split.scalars P a ha q hq

/-- continuity: lem:continuity. The left-map family is operator-norm continuous on effects. -/
theorem continuity (P : SequentialProduct J) : ContinuousOn (leftMap P) {a | IsEffect a} := by
  exact SequentialRules.Split.continuity P

/-- frame_calculus: lem:frame-calculus. Effects diagonal in any COS are compatible and multiply spectrally. -/
theorem frame_calculus (P : SequentialProduct J) {n : ℕ} (F : COS J n) (lam μ : Fin n → ℝ) (hlam : ∀ i, lam i ∈ Set.Icc 0 1) (hμ : ∀ i, μ i ∈ Set.Icc 0 1) : let a := ∑ i, lam i • F.p i; let b := ∑ i, μ i • F.p i; Compatible P.sp a b ∧ P.sp a b = (∑ i, (lam i*μ i) • F.p i) ∧ P.sp a b = luders a b := by
  exact SequentialRules.Split.frame_calculus P F lam μ hlam hμ

/-- positive_inverse: prop:theta proof. Invertible effects have positive inverse left maps via a scaled reciprocal effect. -/
theorem positive_inverse (P : SequentialProduct J) (a : J) (ha : IsEffect a) (hi : StrictPositive a) : ∃ b : J, IsEffect b ∧ ∃ μ : ℝ, 0 < μ ∧ (leftMap P a).comp (μ • leftMap P b) = ContinuousLinearMap.id ℝ J ∧ (μ • leftMap P b).comp (leftMap P a) = ContinuousLinearMap.id ℝ J := by
  exact SequentialRules.Split.positive_inverse P a ha hi

/-- theta_auto: prop:theta. The comparison map is a Jordan automorphism and factors the product. -/
theorem theta_auto (P : SequentialProduct J) (a : J) (ha : IsEffect a) (hi : StrictPositive a) : ∃ g : J ≃ₗ[ℝ] J, JordanAuto g ∧ (∀ x, g x = theta P a x) ∧ ∀ b, IsEffect b → P.sp a b = Q (sqrt a) (g b) := by
  obtain ⟨b, hb, μ, hμ, hLLinv, hLinvL⟩ := positive_inverse P a ha hi
  obtain ⟨hQinvQ, hQQinv, hQpos, hQinvpos, hQone⟩ := q_order_inverse a hi
  let L := leftMap P a
  let Linv := μ • leftMap P b
  let quadratic (z : J) : J →ₗ[ℝ] J :=
    (2 : ℝ) • (jmulₗ J z).comp (jmulₗ J z) - jmulₗ J (z * z)
  have hquadratic (z x : J) : quadratic z x = Q z x := rfl
  have hLinvL' (x : J) : Linv (L x) = x :=
    congrArg (fun f : J →L[ℝ] J => f x) hLinvL
  have hLLinv' (x : J) : L (Linv x) = x :=
    congrArg (fun f : J →L[ℝ] J => f x) hLLinv
  let g : J ≃ₗ[ℝ] J :=
    { (quadratic (inverseSqrt a)).comp L.toLinearMap with
      invFun := fun x => Linv (Q (sqrt a) x)
      left_inv := fun x => by
        change Linv (Q (sqrt a) (quadratic (inverseSqrt a) (L x))) = x
        rw [hquadratic, hQQinv, hLinvL']
      right_inv := fun x => by
        change quadratic (inverseSqrt a) (L (Linv (Q (sqrt a) x))) = x
        rw [hquadratic, hLLinv', hQinvQ] }
  have hg (x : J) : g x = theta P a x := hquadratic _ _
  have hLone : L 1 = a := by
    have hone : IsEffect (1 : J) :=
      ⟨⟨1, EuclideanJordanAlgebra.one_mul 1⟩, ⟨0, by simp⟩⟩
    exact ((leftMap_spec P a ha).1 1 hone).trans (zero_unit P a 1 ha hone).2.2.1
  have hgone : g 1 = 1 := by
    calc
      g 1 = Q (inverseSqrt a) (L 1) := hg 1
      _ = Q (inverseSqrt a) (Q (sqrt a) 1) :=
        congrArg (Q (inverseSqrt a)) (hLone.trans hQone.symm)
      _ = 1 := hQinvQ 1
  have hLinvpos (x : J) (hx : Positive x) : Positive (Linv x) := by
    obtain ⟨y, hy⟩ := (leftMap_spec P b hb).2.1 x hx
    refine ⟨Real.sqrt μ • y, ?_⟩
    change (Real.sqrt μ • y) * (Real.sqrt μ • y) = μ • leftMap P b x
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, Real.mul_self_sqrt hμ.le, hy]
  refine ⟨g, order_auto_jordan g hgone ?_, hg, ?_⟩
  · intro x
    constructor
    · intro hx
      have h := hLinvpos (Q (sqrt a) (g x)) (hQpos _ hx)
      change Positive (g.symm (g x)) at h
      simpa only [LinearEquiv.symm_apply_apply] using h
    · intro hx
      exact hQinvpos _ ((leftMap_spec P a ha).2.1 x hx)
  · intro c hc
    rw [hg, theta, hQQinv, (leftMap_spec P a ha).1 c hc]

/-- theta_fix: prop:theta(i). Theta fixes every element in a COS diagonalizing a. -/
theorem theta_fix (P : SequentialProduct J) {n : ℕ} (F : COS J n) (a y : J) (ha : IsEffect a) (hi : StrictPositive a) (hfa : Diagonal F.p a) (hfy : Diagonal F.p y) : theta P a y = y := by
  classical
  obtain ⟨lam, hla⟩ := hfa
  obtain ⟨μ, hμ⟩ := hfy
  have idem_pos {p : J} (hp : Idempotent p) : Positive p := ⟨p, hp⟩
  have mul_unit (x : J) : x * (1 : J) = x :=
    (EuclideanJordanAlgebra.mul_comm x 1).trans (EuclideanJordanAlgebra.one_mul x)
  have idem_compl {p : J} (hp : Idempotent p) : Idempotent (1 - p) := by
    change (1 - p) * (1 - p) = 1 - p
    simp only [sub_mul, mul_sub, EuclideanJordanAlgebra.one_mul, mul_unit,
      show p * p = p from hp]
    abel
  have idem_effect {p : J} (hp : Idempotent p) : IsEffect p :=
    ⟨idem_pos hp, idem_pos (idem_compl hp)⟩
  have one_effect : IsEffect (1 : J) := idem_effect (EuclideanJordanAlgebra.one_mul (1 : J))
  have extend {x z : J} (hx : IsEffect x) (hz : IsEffect z) :
      leftMap P x z = P.sp x z := (leftMap_spec P x hx).1 z hz
  have sp_compl {p : J} (hp : Idempotent p) : P.sp p (1 - p) = 0 := by
    have he := idem_effect hp
    have hc := idem_effect (idem_compl hp)
    have hcomm : P.sp p (1 - p) = P.sp (1 - p) p := P.S6_compl p p he he rfl
    apply orth_idem p (1 - p) _ hp (idem_compl hp)
    · rw [mul_sub, mul_unit, show p * p = p from hp, sub_self]
    · exact (P.closed p (1 - p) he hc).1
    · exact (zero_unit P p (1 - p) he hc).2.2.2.2
    · rw [hcomm]
      exact (zero_unit P (1 - p) p hc he).2.2.2.2
  have sp_self {p : J} (hp : Idempotent p) : P.sp p p = p := by
    have he := idem_effect hp
    have h := (leftMap P p).map_sub 1 p
    rw [extend he (idem_effect (idem_compl hp)), sp_compl hp,
      extend he one_effect, extend he he, (zero_unit P p p he he).2.2.1] at h
    exact (sub_eq_zero.mp h.symm).symm
  have sp_zero_of_below {p b : J} (hp : Idempotent p) (hb : IsEffect b)
      (hbp : Below b (1 - p)) : P.sp p b = 0 := by
    have he := idem_effect hp
    have h := monotone_right P p b (1 - p) he hb (idem_effect (idem_compl hp)) hbp
    rw [sp_compl hp] at h
    have hpos := (P.closed p b he hb).1
    have hn := (square_cone_selfdual _).mp h _ hpos
    change 0 ≤ inner ℝ (0 - P.sp p b) (P.sp p b) at hn
    rw [zero_sub, inner_neg_left] at hn
    exact inner_self_eq_zero.mp (le_antisymm (neg_nonneg.mp hn) real_inner_self_nonneg)
  have coeff_nonneg (r : Fin n → ℝ) (hr : Positive (∑ j, r j • F.p j)) (i : Fin n) :
      0 ≤ r i := by
    apply nonneg_coeff_of_inner_nonneg jmulₗ_inner_assoc F.idem F.orth
      (rfl : (∑ j, r j • F.p j) = ∑ j, r j • F.p j) (F.nonzero i)
    rw [real_inner_comm]
    exact (square_cone_selfdual _).mp hr _ (idem_pos (F.idem i))
  obtain ⟨ε, hε, hεa⟩ := hi
  have lam_pos (i : Fin n) : 0 < lam i := by
    apply lt_of_lt_of_le hε
    apply sub_nonneg.mp
    refine coeff_nonneg (fun j => lam j - ε) ?_ i
    simpa only [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, F.complete, ← hla]
      using (show Positive (a - ε • (1 : J)) from hεa)
  have lam_le (i : Fin n) : lam i ≤ 1 := by
    apply sub_nonneg.mp
    refine coeff_nonneg (fun j => 1 - lam j) ?_ i
    simpa only [sub_smul, one_smul, Finset.sum_sub_distrib, F.complete, ← hla]
      using (show Positive (1 - a) from ha.2)
  have pos_diag (s : Finset (Fin n)) (r : Fin n → ℝ) (hr : ∀ j, 0 ≤ r j) :
      Positive (∑ j ∈ s, r j • F.p j) := by
    apply (square_cone_selfdual _).mpr
    intro z hz
    rw [sum_inner]
    refine Finset.sum_nonneg fun j _ => ?_
    rw [real_inner_smul_left]
    exact mul_nonneg (hr j) ((square_cone_selfdual _).mp (idem_pos (F.idem j)) z hz)
  have effect_below {x z : J} (hx : Positive x) (hxz : Below x z) (hz : IsEffect z) :
      IsEffect x := by
    refine ⟨hx, ?_⟩
    change Positive (1 - x)
    apply (square_cone_selfdual _).mpr
    intro w hw
    rw [show (1 : J) - x = (z - x) + (1 - z) by abel, inner_add_left]
    exact add_nonneg ((square_cone_selfdual _).mp hxz w hw)
      ((square_cone_selfdual _).mp hz.2 w hw)
  -- Split a into the chosen atom's summand and the part below its complement.
  have left_atom (i : Fin n) : leftMap P a (F.p i) = lam i • F.p i := by
    let p := F.p i
    let s := Finset.univ.erase i
    let b : J := ∑ j ∈ s, lam j • F.p j
    let c : J := lam i • p
    have hp : Idempotent p := F.idem i
    have he := idem_effect hp
    have hce := idem_effect (idem_compl hp)
    have hun : (∑ j ∈ s, F.p j) = 1 - p :=
      eq_sub_of_add_eq ((Finset.sum_erase_add Finset.univ F.p (Finset.mem_univ i)).trans F.complete)
    have hbc : b + c = a :=
      (Finset.sum_erase_add Finset.univ (fun j => lam j • F.p j) (Finset.mem_univ i)).trans hla.symm
    have hb_le : Below b (1 - p) := by
      change Positive ((1 - p) - b)
      rw [← hun]
      simpa only [sub_smul, one_smul, Finset.sum_sub_distrib, b] using
        pos_diag s (fun j => 1 - lam j) (fun j => sub_nonneg.mpr (lam_le j))
    have hb : IsEffect b := effect_below (pos_diag s lam (fun j => (lam_pos j).le)) hb_le hce
    have hc_le : Below c p := by
      change Positive (p - lam i • p)
      simpa only [Finset.sum_singleton, sub_smul, one_smul, p] using
        pos_diag {i} (fun j => 1 - lam j) (fun j => sub_nonneg.mpr (lam_le j))
    have hc : IsEffect c := effect_below
      (by simpa only [Finset.sum_singleton] using pos_diag {i} lam (fun j => (lam_pos j).le))
      hc_le he
    have hzb := sp_zero_of_below hp hb hb_le
    have hzc := sp_zero_of_below (idem_compl hp) hc
      (by simpa only [sub_sub_cancel] using hc_le)
    have hcomm_b : Compatible P.sp p b := hzb.trans (P.S4 p b he hb hzb).symm
    have hcomm_z : Compatible P.sp c (1 - p) := (P.S4 (1 - p) c hce hc hzc).trans hzc.symm
    have hcomm_c : P.sp c p = P.sp p c := by
      simpa only [Compatible, sub_sub_cancel] using P.S6_compl c (1 - p) hc hce hcomm_z
    have hsum : IsEffect (b + c) := hbc.symm ▸ ha
    have hcomm : P.sp p (b + c) = P.sp (b + c) p :=
      P.S6_sum p b c he hb hc hsum hcomm_b hcomm_c.symm
    change leftMap P a p = lam i • p
    rw [extend ha he, ← hbc, ← hcomm, P.S1 p b c he hb hc hsum, hzb, zero_add, ← extend he hc]
    change leftMap P p (lam i • p) = _
    rw [map_smul, extend he he, sp_self hp]
  have mul_atom {m : ℕ} (p : Fin m → J) (hid : ∀ j, p j * p j = p j)
      (hor : ∀ j k, j ≠ k → p j * p k = 0) (u : Fin m → ℝ) (i : Fin m) :
      (∑ j, u j • p j) * p i = u i • p i := by
    rw [Finset.sum_mul]
    simp only [smul_mul_assoc]
    rw [Finset.sum_eq_single i]
    · rw [hid i]
    · intro j _ hji
      rw [hor j i hji, smul_zero]
    · simp
  let R := resolve a
  have eigenF (i : Fin n) : a * F.p i = lam i • F.p i :=
    (congrArg (fun z : J => z * F.p i) hla).trans (mul_atom F.p F.idem F.orth lam i)
  have eigenR (i : Fin R.n) : a * R.frame.p i = R.eigenvalue i • R.frame.p i :=
    (congrArg (fun z : J => z * R.frame.p i) R.equation).trans
      (mul_atom R.frame.p R.frame.orthIdem.idem R.frame.orthIdem.orth R.eigenvalue i)
  -- Multiplication by a is self-adjoint, so different eigenvalues give orthogonal vectors.
  have pairing {m : ℕ} {p : Fin m → J} {u : Fin m → ℝ} (hp : ∑ j, p j = (1 : J))
      (he : ∀ j, a * p j = u j • p j) (f : ℝ → ℝ) {x : J} {t : ℝ} (hx : a * x = t • x) :
      inner ℝ (∑ j, f (u j) • p j) x = f t * inner ℝ (1 : J) x := by
    rw [← hp, sum_inner, sum_inner, Finset.mul_sum]
    simp only [real_inner_smul_left]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : u j = t
    · rw [h]
    · have hs := EuclideanJordanAlgebra.inner_assoc a (p j) x
      rw [he j, hx, real_inner_smul_left, real_inner_smul_right] at hs
      have hz : inner ℝ (p j) x = 0 :=
        (mul_eq_zero.mp (show (u j - t) * inner ℝ (p j) x = 0 by
          rw [sub_mul, hs, sub_self])).resolve_left (sub_ne_zero.mpr h)
      rw [hz, mul_zero, mul_zero]
  have cfc_diag (f : ℝ → ℝ) : cfc f a = ∑ i, f (lam i) • F.p i := by
    let d := cfc f a - ∑ i, f (lam i) • F.p i
    have orth_eig {x : J} {t : ℝ} (hx : a * x = t • x) : inner ℝ d x = 0 := by
      change inner ℝ ((∑ i, f (R.eigenvalue i) • R.frame.p i) -
        ∑ i, f (lam i) • F.p i) x = 0
      rw [inner_sub_left, pairing R.frame.complete eigenR f hx, pairing F.complete eigenF f hx,
        sub_self]
    have hd : inner ℝ d d = 0 := by
      change inner ℝ d ((∑ i, f (R.eigenvalue i) • R.frame.p i) -
        ∑ i, f (lam i) • F.p i) = 0
      simp only [inner_sub_right, inner_sum, real_inner_smul_right,
        fun i => orth_eig (eigenR i), fun i => orth_eig (eigenF i), mul_zero,
        Finset.sum_const_zero, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hd)
  let w := inverseSqrt a
  let r (i : Fin n) : ℝ := (Real.sqrt (lam i))⁻¹
  have hw : w = ∑ j, r j • F.p j := cfc_diag _
  have hwa (i : Fin n) : w * F.p i = r i • F.p i :=
    (congrArg (fun z : J => z * F.p i) hw).trans (mul_atom F.p F.idem F.orth r i)
  have hww : w * w = ∑ j, (r j * r j) • F.p j := by
    calc
      w * w = w * (∑ j, r j • F.p j) := congrArg (fun z : J => w * z) hw
      _ = _ := by simp only [Finset.mul_sum, mul_smul_comm, hwa, smul_smul]
  have hwwa (i : Fin n) : (w * w) * F.p i = (r i * r i) • F.p i :=
    (congrArg (fun z : J => z * F.p i) hww).trans
      (mul_atom F.p F.idem F.orth (fun j => r j * r j) i)
  let q : J →ₗ[ℝ] J := (2 : ℝ) • (jmulₗ J w).comp (jmulₗ J w) - jmulₗ J (w * w)
  have q_atom (i : Fin n) : q (F.p i) = (r i * r i) • F.p i := by
    change Q w (F.p i) = _
    rw [Q, hwa, mul_smul_comm, hwa, hwwa]
    module
  let T := q.comp (leftMap P a).toLinearMap
  have fix_atom (i : Fin n) : T (F.p i) = F.p i := by
    change q (leftMap P a (F.p i)) = _
    rw [left_atom, map_smul, q_atom, smul_smul]
    have hcoeff : lam i * (r i * r i) = 1 := by
      dsimp [r]
      rw [← mul_inv_rev, Real.mul_self_sqrt (lam_pos i).le, mul_inv_cancel₀ (lam_pos i).ne']
    rw [hcoeff, one_smul]
  change T y = y
  rw [hμ, map_sum]
  simp only [map_smul, fix_atom]

/-- theta_continuous: prop:theta(ii). Theta is pointwise continuous on invertible effects. -/
theorem theta_continuous (P : SequentialProduct J) (x : J) : ContinuousOn (fun a => theta P a x) {a | IsEffect a ∧ StrictPositive a} := by
  obtain ⟨F, hcontinuous, hF⟩ :=
    SequentialRules.ProofSupply.inverse_sqrt_continuous_helpers.continuous_quadratic_operators (J := J)
  let D : Set J := {a | IsEffect a ∧ StrictPositive a}
  have hleft : ContinuousOn (fun a => leftMap P a x) D :=
    ((continuity P).mono (show D ⊆ {a | IsEffect a} from fun _ ha => ha.1)).clm_apply continuousOn_const
  have hinverse : ContinuousOn (inverseSqrt : J → J) D :=
    SequentialRules.ProofSupply.inverse_sqrt_continuous_helpers.inverse_sqrt_continuous.mono
      (show D ⊆ {a | StrictPositive a} from fun _ ha => ha.2)
  have hquadratic : ContinuousOn (fun a => F (inverseSqrt a)) D :=
    hcontinuous.comp_continuousOn' hinverse
  exact (hquadratic.clm_apply hleft).congr (fun a _ => (hF (inverseSqrt a) (leftMap P a x)).symm)

/-- theta_cocycle: prop:theta(iii). Common-COS theta maps multiply and commute. -/
theorem theta_cocycle (P : SequentialProduct J) {n : ℕ} (F : COS J n) (a b x : J) (ha : IsEffect a) (hb : IsEffect b) (hia : StrictPositive a) (hib : StrictPositive b) (hfa : Diagonal F.p a) (hfb : Diagonal F.p b) : theta P (a*b) x = theta P a (theta P b x) ∧ theta P a (theta P b x) = theta P b (theta P a x) := by
  have comp (u v : J) (hu : IsEffect u) (hv : IsEffect v)
      (hiu : StrictPositive u) (hiv : StrictPositive v)
      (hfu : Diagonal F.p u) (hfv : Diagonal F.p v) :
      theta P (u*v) x = theta P u (theta P v x) := by
    obtain ⟨g, hg, heq, _⟩ := SequentialRules.theta_auto P u hu hiu
    have fixed : g (sqrt v) = sqrt v := (heq _).trans
      (SequentialRules.theta_fix P F u (sqrt v) hu hiu hfu (Master.cos_square_root_diagonal F v hfv))
    have hQ (y : J) : theta P u (Q (sqrt v) y) = Q (sqrt v) (theta P u y) := by
      rw [← heq, SequentialRules.q_covariance g hg, fixed, heq]
    have unfold_left (a y : J) (ha : StrictPositive a) :
        leftMap P a y = Q (sqrt a) (theta P a y) :=
      ((SequentialRules.q_order_inverse a ha).2.1 (leftMap P a y)).symm
    calc
      theta P (u*v) x = Q (inverseSqrt (u*v)) (leftMap P u (leftMap P v x)) := by
        unfold theta
        rw [(Master.cos_left_composition P F u v hu hv hiu hiv hfu hfv).2]
        rfl
      _ = Q (inverseSqrt (u*v)) (Q (sqrt u) (theta P u (Q (sqrt v) (theta P v x)))) := by
        rw [unfold_left u _ hiu, unfold_left v x hiv]
      _ = theta P u (theta P v x) := by
        rw [hQ, Master.cos_quadratic_cancellation F u v hiu hiv hfu hfv]
  have hab := comp a b ha hb hia hib hfa hfb
  exact ⟨hab, hab.symm.trans ((congrArg (fun c => theta P c x)
    (EuclideanJordanAlgebra.mul_comm a b)).trans (comp b a hb ha hib hia hfb hfa))⟩

/-- coalescence: lem:coalescence. Theta is the identity on a corner where a is scalar. -/
theorem coalescence (P : SequentialProduct J) (q a₀ : J) (hq : Idempotent q) (h₀ : q*a₀ = 0) (lam : ℝ) (hlam : 0 < lam) (ha : IsEffect (lam • q+a₀)) (hi : StrictPositive (lam • q+a₀)) (y : J) (hy : q*y = y) : theta P (lam • q+a₀) y = y := by
  classical
  let a := lam • q + a₀
  change theta P a y = y
  change IsEffect a at ha
  change StrictPositive a at hi
  have hunit (e : J) : e * 1 = e := (mul_comm _ _).trans (EuclideanJordanAlgebra.one_mul e)
  have hcomp {e : J} (he : Idempotent e) : Idempotent (1 - e) := by
    change e * e = e at he
    change (1 - e) * (1 - e) = 1 - e
    simp [sub_mul, mul_sub, EuclideanJordanAlgebra.one_mul, hunit, he]
  have hadd {x z : J} (hx : Positive x) (hz : Positive z) : Positive (x + z) := by
    apply (square_cone_selfdual _).mpr
    intro b hb
    rw [inner_add_left]
    exact add_nonneg ((square_cone_selfdual x).mp hx b hb) ((square_cone_selfdual z).mp hz b hb)
  -- An idempotent acts as a filter: it fixes itself and annihilates its complementary effect.
  have hsplit {e b : J} (he : Idempotent e) (hb : Positive b) (hbc : Below b (1 - e))
      {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (heq : t • e + b = a) :
      leftMap P a e = t • e := by
    let e' : J := 1 - e
    have he' : Idempotent e' := hcomp he
    have hep : Positive e := ⟨e, he⟩
    have he'p : Positive e' := ⟨e', he'⟩
    have hee : IsEffect e := ⟨hep, he'p⟩
    have he'e : IsEffect e' := ⟨he'p, by simpa [Below, e'] using hep⟩
    have heo : e * e' = 0 := by
      change e * (1 - e) = 0
      rw [mul_sub, hunit, he, sub_self]
    have hc : P.sp e e' = P.sp e' e := P.S6_compl e e hee hee rfl
    have hez : P.sp e e' = 0 := by
      have h₁ := zero_unit P e e' hee he'e
      have h₂ := zero_unit P e' e he'e hee
      exact orth_idem e e' _ he he' heo h₁.2.2.2.1 h₁.2.2.2.2 (hc.symm ▸ h₂.2.2.2.2)
    have hu : e + e' = 1 := by dsimp [e']; abel
    have hone : IsEffect (1 : J) := ⟨⟨1, hunit 1⟩, ⟨0, by simp⟩⟩
    have hrestrict (x : J) (hx : IsEffect x) (hxz : P.sp x e' = 0) : P.sp x e = x := by
      have h := P.S1 x e e' hx hee he'e (hu.symm ▸ hone)
      rw [hu, hxz, add_zero, (zero_unit P x e hx hee).2.2.1] at h
      exact h.symm
    have hscale (s : ℝ) (hs : 0 ≤ s) : Positive (s • e) := by
      refine ⟨Real.sqrt s • e, ?_⟩
      rw [smul_mul_assoc, mul_smul_comm, he, smul_smul, Real.mul_self_sqrt hs]
    have hd : IsEffect (t • e) := by
      refine ⟨hscale t ht0, ?_⟩
      change Positive (1 - t • e)
      have h := hadd he'p (hscale (1 - t) (sub_nonneg.mpr ht1))
      convert h using 1
      dsimp [e']
      rw [sub_smul, one_smul]
      abel
    have hright (x : J) (hx : IsEffect x) : P.sp x (t • e) = t • P.sp x e := by
      rw [← (leftMap_spec P x hx).1 _ hd, ← (leftMap_spec P x hx).1 _ hee, map_smul]
    have hde' : P.sp (t • e) e' = 0 :=
      P.S4 e' (t • e) he'e hd (by rw [hright e' he'e, ← hc, hez, smul_zero])
    have hde : Compatible P.sp e (t • e) := by
      change P.sp e (t • e) = P.sp (t • e) e
      rw [hright e hee, hrestrict e hee hez, hrestrict _ hd hde']
    have hbe : IsEffect b := by
      refine ⟨hb, ?_⟩
      change Positive (1 - b)
      have h := hadd (show Positive (e' - b) from hbc) hep
      convert h using 1
      dsimp [e']
      abel
    have hbz : P.sp e b = 0 := by
      have h := zero_unit P e b hee hbe
      apply orth_idem e 0 _ he (by simp [Idempotent]) (by simp) h.2.2.2.1 h.2.2.2.2
      simpa only [hez] using monotone_right P e b e' hee hbe he'e hbc
    have hcb : Compatible P.sp e b := hbz.trans (P.S4 e b hee hbe hbz).symm
    have hsum : IsEffect (t • e + b) := heq.symm ▸ ha
    have hcomm : P.sp e a = P.sp a e := heq ▸ P.S6_sum e (t • e) b hee hd hbe hsum hde hcb
    rw [(leftMap_spec P a ha).1 e hee, ← hcomm, ← heq,
      P.S1 e (t • e) b hee hd hbe hsum, hright e hee, hrestrict e hee hez, hbz, add_zero]
  have hdiag {ι : Type} [Fintype ι] (p : ι → J) (c : ι → ℝ)
      (hp : ∀ i, Idempotent (p i)) (ho : ∀ i j, i ≠ j → p i * p j = 0)
      (i : ι) : (∑ j, c j • p j) * p i = c i • p i := by
    rw [Finset.sum_mul, Finset.sum_eq_single i]
    · rw [smul_mul_assoc, hp i]
    · intro j _ hji
      rw [smul_mul_assoc, ho j i hji, smul_zero]
    · simp
  -- Combine the resolutions of y in q and a₀ in 1 - q to diagonalize a.
  have hsub : (1 - q) * a₀ = a₀ := by rw [sub_mul, EuclideanJordanAlgebra.one_mul, h₀, sub_zero]
  obtain ⟨n, f, u, hf, hfo, hfs, hyf⟩ := peirce_corner_spectral q y hq hy
  obtain ⟨m, g, v, hg, hgo, hgs, hg₀⟩ := peirce_corner_spectral (1 - q) a₀ (hcomp hq) hsub
  have hcross (i : Fin n) (j : Fin m) : f i * g j = 0 := by
    have h (p : J) {k : ℕ} (r : Fin k → J) (hr : ∀ s, Idempotent (r s))
        (ho : ∀ s t, s ≠ t → r s * r t = 0) (hs : ∑ s, r s = p) (s : Fin k) :
        p * r s = r s := by
      rw [← hs]
      simpa using hdiag r (fun _ => 1) hr ho s
    apply peirce_zero_product q (f i) (g j) hq
    · simpa [Peirce] using h q f hf hfo hfs i
    · have hj := h (1 - q) g hg hgo hgs j
      rw [sub_mul, EuclideanJordanAlgebra.one_mul, sub_eq_self] at hj
      simpa [Peirce] using hj
  let p : Fin n ⊕ Fin m → J := Sum.elim f g
  let c : Fin n ⊕ Fin m → ℝ := Sum.elim (fun _ => lam) v
  have hp : ∀ i, Idempotent (p i) := by
    rintro (i | j)
    · exact hf i
    · exact hg j
  have hpo : ∀ i j, i ≠ j → p i * p j = 0 := by
    rintro (i | i) (j | j) hij
    · exact hfo i j (fun h => hij (congrArg Sum.inl h))
    · exact hcross i j
    · exact (mul_comm _ _).trans (hcross j i)
    · exact hgo i j (fun h => hij (congrArg Sum.inr h))
  have hps : ∑ i, p i = 1 := by
    rw [Fintype.sum_sum_type]
    change (∑ i, f i) + ∑ j, g j = 1
    rw [hfs, hgs]
    abel
  have hap : a = ∑ i, c i • p i := by
    rw [Fintype.sum_sum_type]
    change lam • q + a₀ = (∑ i, lam • f i) + ∑ j, v j • g j
    rw [← Finset.smul_sum, hfs, ← hg₀]
  have hEig (i) : a * p i = c i • p i := by
    rw [hap]
    exact hdiag p c hp hpo i
  have hcoef (i) (hne : p i ≠ 0) : 0 < c i ∧ c i ≤ 1 := by
    have nonneg_of_eigen (x : J) (hx : Positive x) (t : ℝ) (he : x * p i = t • p i) : 0 ≤ t := by
      have h₁ := (square_cone_selfdual x).mp hx (p i) ⟨p i, hp i⟩
      have h₂ := EuclideanJordanAlgebra.inner_assoc (p i) x (p i)
      rw [hp i, mul_comm (p i) x, he, real_inner_smul_left] at h₂
      rw [← h₂] at h₁
      exact nonneg_of_mul_nonneg_left h₁ (real_inner_self_pos.mpr hne)
    obtain ⟨ε, hε, hstrict⟩ := hi
    have hpos : 0 ≤ c i - ε := by
      apply nonneg_of_eigen (a - ε • (1 : J)) hstrict
      rw [sub_mul, smul_mul_assoc, EuclideanJordanAlgebra.one_mul, hEig i, sub_smul]
    refine ⟨hε.trans_le (sub_nonneg.mp hpos), sub_nonneg.mp (nonneg_of_eigen _ ha.2 _ ?_)⟩
    rw [sub_mul, EuclideanJordanAlgebra.one_mul, hEig i, sub_smul, one_smul]
  have hpos (s : Finset (Fin n ⊕ Fin m)) (w : Fin n ⊕ Fin m → ℝ)
      (hw : ∀ j ∈ s, p j ≠ 0 → 0 ≤ w j) : Positive (∑ j ∈ s, w j • p j) := by
    apply (square_cone_selfdual _).mpr
    intro x hx
    rw [sum_inner]
    apply Finset.sum_nonneg
    intro j hj
    rw [real_inner_smul_left]
    by_cases h : p j = 0
    · simp [h]
    · exact mul_nonneg (hw j hj h) ((square_cone_selfdual _).mp ⟨p j, hp j⟩ x hx)
  have hseq (i) : leftMap P a (p i) = c i • p i := by
    by_cases h : p i = 0
    · simp [h]
    let s := Finset.univ.erase i
    have hrem : ∑ j ∈ s, p j = 1 - p i :=
      eq_sub_iff_add_eq.mpr ((Finset.sum_erase_add Finset.univ p (Finset.mem_univ i)).trans hps)
    have hsum : c i • p i + ∑ j ∈ s, c j • p j = a :=
      (Finset.add_sum_erase Finset.univ (fun j => c j • p j) (Finset.mem_univ i)).trans hap.symm
    refine hsplit (hp i) (b := ∑ j ∈ s, c j • p j) ?_ ?_ (hcoef i h).1.le (hcoef i h).2 hsum
    · exact hpos s c (fun j _ hj => (hcoef j hj).1.le)
    · change Positive (1 - p i - ∑ j ∈ s, c j • p j)
      rw [← hrem, ← Finset.sum_sub_distrib]
      simpa only [sub_smul, one_smul] using
        hpos s (fun j => 1 - c j) (fun j _ hj => sub_nonneg.mpr (hcoef j hj).2)
  have hext (L : J →ₗ[ℝ] J) (t : ℝ) (h : ∀ i, L (f i) = t • f i) : L y = t • y := by
    rw [hyf, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, h, smul_comm]
  have hleft : leftMap P a y = lam • y :=
    hext (leftMap P a).toLinearMap lam (fun i => hseq (Sum.inl i))
  -- Both resolutions split the unit into eigenvectors of the self-adjoint map L(a).
  have hcfc (w : ℝ → ℝ) : cfc w a = ∑ i, w (c i) • p i := by
    let r := (resolve a).frame
    let k := (resolve a).eigenvalue
    have hre (j) : a * r.p j = k j • r.p j :=
      (congrArg (fun x => x * r.p j) (resolve a).equation).trans
        (hdiag r.p k r.orthIdem.idem r.orthIdem.orth j)
    have hweighted {ι : Type} [Fintype ι] (b : ι → J) (z : ι → ℝ)
        (hS : ∑ j, b j = 1) (hE : ∀ j, a * b j = z j • b j)
        (x : J) (t : ℝ) (hx : a * x = t • x) :
        inner ℝ (∑ j, w (z j) • b j) x = w t * inner ℝ (1 : J) x := by
      rw [← hS, sum_inner, sum_inner, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [real_inner_smul_left]
      by_cases hj : z j = t
      · rw [hj]
      · have he := EuclideanJordanAlgebra.inner_assoc a (b j) x
        rw [hE j, hx, real_inner_smul_left, real_inner_smul_right] at he
        have hz : inner ℝ (b j) x = 0 := by
          by_contra h
          exact hj (mul_right_cancel₀ h he)
        simp only [hz, mul_zero]
    let d := cfc w a - ∑ i, w (c i) • p i
    have hd (x : J) (t : ℝ) (hx : a * x = t • x) : inner ℝ d x = 0 := by
      change inner ℝ ((∑ j, w (k j) • r.p j) - ∑ i, w (c i) • p i) x = 0
      rw [inner_sub_left, hweighted r.p k r.complete hre x t hx,
        hweighted p c hps hEig x t hx, sub_self]
    have hrz (j) := hd (r.p j) (k j) (hre j)
    have hpz (i) := hd (p i) (c i) (hEig i)
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    change inner ℝ d ((∑ j, w (k j) • r.p j) - ∑ i, w (c i) • p i) = 0
    simp only [inner_sub_right, inner_sum, real_inner_smul_right,
      hrz, hpz, mul_zero, Finset.sum_const_zero, sub_zero]
  let d : Fin n ⊕ Fin m → ℝ := fun i => (Real.sqrt (c i))⁻¹
  let s := inverseSqrt a
  have hsd : s = ∑ i, d i • p i := hcfc (fun z => (Real.sqrt z)⁻¹)
  have hs_mul (i) : s * p i = d i • p i := by
    rw [hsd]
    exact hdiag p d hp hpo i
  have hs_sq : s * s = ∑ j, (d j * d j) • p j := calc
    s * s = s * (∑ j, d j • p j) := congrArg (fun x => s * x) hsd
    _ = _ := by simp only [Finset.mul_sum, mul_smul_comm, hs_mul, smul_smul]
  have hs_sq_mul (i) : (s * s) * p i = (d i * d i) • p i := by
    rw [hs_sq]
    exact hdiag p _ hp hpo i
  let e := (Real.sqrt lam)⁻¹
  have hsy : s * y = e • y := hext (jmulₗ J s) e (fun i => hs_mul (Sum.inl i))
  have hssy : (s * s) * y = (e * e) • y :=
    hext (jmulₗ J (s * s)) (e * e) (fun i => hs_sq_mul (Sum.inl i))
  have hQ : Q s (lam • y) = (lam * (e * e)) • y := by
    simp only [Q, mul_smul_comm, hsy, hssy, smul_smul, ← sub_smul]
    congr 1
    ring
  have hcancel : lam * (e * e) = 1 := by
    change lam * ((Real.sqrt lam)⁻¹ * (Real.sqrt lam)⁻¹) = 1
    rw [← mul_inv_rev, Real.mul_self_sqrt hlam.le, mul_inv_cancel₀ (ne_of_gt hlam)]
  change Q s (leftMap P a y) = y
  rw [hleft, hQ, hcancel, one_smul]

/-- frame_fix: lem:frame-fix. Theta fixes the frame, preserves each block, and admits a path to identity inside its stabilizer. -/
theorem frame_fix (P : SequentialProduct J) {n : ℕ} (F : JordanFrame J n) (r : Fin n → ℝ) (hr : ∀ i, r i ≤ 0) : (∀ i, theta P (twistElt F r) (F.p i) = F.p i) ∧ (∀ i j x, x ∈ Block F i j → theta P (twistElt F r) x ∈ Block F i j) ∧ ∃ γ : ℝ → J → J, (∀ x, ContinuousOn (fun s => γ s x) (Set.Icc 0 1)) ∧ (∀ x, γ 0 x = x ∧ γ 1 x = theta P (twistElt F r) x) ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ g : J ≃ₗ[ℝ] J, JordanAuto g ∧ (∀ x, g x = γ s x) ∧ ∀ i, g (F.p i) = F.p i := by
  obtain ⟨A⟩ := Master.extend_cone_action P F (theta_auto P) (theta_fix P)
    (theta_continuous P) (theta_cocycle P) (coalescence P)
  have path (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      ∃ g : J ≃ₗ[ℝ] J, JordanAuto g ∧ (∀ x, g x = A.toFun (s • r) x) ∧
        ∀ i, g (F.p i) = F.p i := by
    have hsr (i : Fin n) : (s • r) i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs.1 (hr i)
    obtain ⟨ha, hi⟩ := Master.twist_effect F _ hsr
    obtain ⟨g, hg, he, _⟩ := theta_auto P _ ha hi
    have h x := (he x).trans (A.agrees _ hsr x).symm
    exact ⟨g, hg, h, fun i => (h _).trans (A.fix _ i)⟩
  refine ⟨fun i => (A.agrees r hr _).symm.trans (A.fix r i), ?_,
    fun s => A.toFun (s • r), ?_, ?_, path⟩
  · intro i j x hx
    rw [← A.agrees r hr]
    constructor
    · rw [← A.fix r i, ← A.map_mul, hx.1, map_smul]
    · rw [← A.fix r j, ← A.map_mul, hx.2, map_smul]
  · intro x
    exact ((A.continuous.comp (continuous_id.smul continuous_const)).clm_apply
      (continuous_const (y := x))).continuousOn
  · intro x
    simp only [zero_smul, one_smul, A.zero, ContinuousLinearMap.id_apply, A.agrees r hr,
      and_self]

/-- homomorphism: lem:homomorphism. Extend theta to a continuous exponential homomorphism with derivation differential and hyperplane factors. -/
theorem homomorphism (P : SequentialProduct J) {n : ℕ} (F : JordanFrame J n) : ∃ χ : (Fin n → ℝ) → (J →L[ℝ] J), ∃ D : (Fin n → ℝ) →L[ℝ] (J →L[ℝ] J), Continuous χ ∧ χ 0 = ContinuousLinearMap.id ℝ J ∧ (∀ r s, χ (r+s) = (χ r).comp (χ s)) ∧ (∀ r, (∀ i, r i ≤ 0) → ∀ x, χ r x = theta P (twistElt F r) x) ∧ HasFDerivAt χ D 0 ∧ (∀ r, χ r = NormedSpace.exp (D r)) ∧ (∀ r, Derivation (D r).toLinearMap) ∧ (∀ r i, D r (F.p i) = 0) ∧ ∃ T : Fin n → Fin n → (J →ₗ[ℝ] J), ∀ r i j x, i ≠ j → x ∈ Block F i j → D r x = (r i-r j) • T i j x := by
  classical
  obtain ⟨A⟩ := Master.extend_cone_action P F (theta_auto P) (theta_fix P)
    (theta_continuous P) (theta_cocycle P) (coalescence P)
  obtain ⟨D, hd, hExp⟩ := Master.frame_action_exponential A
  obtain ⟨hDer, hFix⟩ := Master.frame_action_differential A D hd
  let basis (i : Fin n) : Fin n → ℝ := fun k => if k = i then 1 else 0
  refine ⟨A.toFun, D, A.continuous, A.zero, A.add, A.agrees, hd, hExp, hDer, hFix,
    fun i _ => (D (basis i)).toLinearMap, ?_⟩
  intro r i j x hij hx
  let u := r - (r i-r j) • basis i
  have hu : u i = u j := by simp [u, basis, Ne.symm hij]
  have hzero := Master.frame_action_hyperplane A D hd i j hij u hu x hx
  have hr : r = u + (r i-r j) • basis i := by simp [u]
  calc
    D r x = D (u + (r i-r j) • basis i) x := congrArg (fun v => D v x) hr
    _ = (r i-r j) • D (basis i) x := by simp [hzero]

/-- singular_luders: prop:singular, first clause. Continuous agreement on invertible effects extends the Luders equality to all effects. -/
theorem singular_luders (P : SequentialProduct J) (h : ∀ a b, IsEffect a → StrictPositive a → IsEffect b → P.sp a b = luders a b) : Rigid P := by
  exact SequentialRules.ProofSupply.singular_luders P h

/-- Lüders satisfies S1–S7. Compare van de Wetering (2018), Theorem A.6,
for the five algebraic laws. Here we also prove S2. -/
theorem luders_sufficiency : ∃ P : SequentialProduct J, Agrees P.sp luders := by
  exact SequentialRules.ProofSupply.luders_sufficiency

/-- rigid: thm:rigid. Real rank two and up, quaternionic rank three and up, and Albert products are Luders on all effects. -/
theorem rigid (P : SequentialProduct J) (h : (∃ n, 2 ≤ n ∧ Nonempty (RealModel J n)) ∨ (∃ n, 3 ≤ n ∧ Nonempty (QuaternionModel J n)) ∨ Nonempty (AlbertModel J)) : Rigid P := by
  apply singular_luders P
  intro a b ha hi hb
  obtain ⟨n, F, lam, hdiag⟩ := primitive_spectral_frame a
  have hd : Diagonal F.p a := ⟨lam, hdiag⟩
  obtain ⟨r, hr, rfl⟩ := Master.frame_log_parameters F a ha hi hd
  obtain ⟨χ, D, _, _, _, hAgree, _, hExp, hDer, hFix, hBlock⟩ := homomorphism P F
  have hzero := Master.rigid_differential h F D ⟨hDer, hFix, hBlock⟩ r
  obtain ⟨g, _, hg, hsp⟩ := theta_auto P _ ha hi
  rw [hsp b hb, hg b, ← hAgree r hr b, hExp, hzero, NormedSpace.exp_zero]
  rfl

/-- rank_one: omnibus proof, rank-one case. The one-dimensional real product is forced to be multiplication. -/
theorem rank_one (P : SequentialProduct J) (M : RealModel J 1) : Rigid P := by
  exact SequentialRules.Split.Steps.rank_one P M


end SequentialRules
