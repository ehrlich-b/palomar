module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import TwoCopies.Selectors.CyclicCalculus

@[expose] public section

/-! Split the cyclic annihilator, refine the resulting sharp frame and rescale the spectrum. -/

noncomputable section
open scoped BigOperators Polynomial Topology
open Filter EuclideanJordan

namespace TwoCopies.Selectors.Reconstruction

variable {V : Type} [OrderUnitSpace V] [FiniteDimensional ℝ V]

/-- The kernel of evaluation at the cyclic vector
is a principal ideal in the real polynomial ring. A finite-dimensional
linear dependence of powers supplies a nonzero generator. -/
theorem cyclic_annihilator (T : Module.End ℝ V) :
    ∃ m : ℝ[X], m.Monic ∧ ∀ f : ℝ[X],
      Polynomial.aeval T f (orderUnit V) = 0 ↔ m ∣ f := by
  classical
  let w : Module.AEval' T := Module.AEval'.of T (orderUnit V)
  let I : _root_.Ideal ℝ[X] := _root_.Ideal.torsionOf ℝ[X] (Module.AEval' T) w
  have hchar : Polynomial.aeval T (LinearMap.charpoly T) = 0 :=
    LinearMap.aeval_self_charpoly T
  have hconvert (f : ℝ[X]) : f • w = 0 ↔ Polynomial.aeval T f (orderUnit V) = 0 := by
    constructor
    · intro hf
      have hh := congrArg (Module.AEval'.of T).symm hf
      simpa [w, Module.AEval.of_symm_smul] using hh
    · intro hf
      apply (Module.AEval'.of T).symm.injective
      simpa [w, Module.AEval.of_symm_smul] using hf
  have hchar_mem : LinearMap.charpoly T ∈ I := by
    change LinearMap.charpoly T ∈ _root_.Ideal.torsionOf ℝ[X] (Module.AEval' T) w
    rw [_root_.Ideal.mem_torsionOf_iff]
    apply (Module.AEval'.of T).symm.injective
    simpa [w, Module.AEval.of_symm_smul] using
      congrArg (fun F : Module.End ℝ V => F (orderUnit V)) hchar
  have hbase : ∃ n : ℕ, ∃ p : ℝ[X], p ∈ I ∧ p ≠ 0 ∧ p.natDegree = n := by
    exact ⟨(LinearMap.charpoly T).natDegree, LinearMap.charpoly T, hchar_mem,
      (LinearMap.charpoly_monic T).ne_zero, rfl⟩
  let n : ℕ := Nat.find hbase
  obtain ⟨p, hpI, hpne, hpdeg⟩ : ∃ p : ℝ[X], p ∈ I ∧ p ≠ 0 ∧ p.natDegree = n := by
    simpa [n] using Nat.find_spec hbase
  have hmin (q : ℝ[X]) (hqI : q ∈ I) (hqne : q ≠ 0) : n ≤ q.natDegree := by
    apply Nat.find_min' hbase
    exact ⟨q, hqI, hqne, rfl⟩
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_eq_zero.not.mpr hpne
  have hinv : p.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero hlc
  let m : ℝ[X] := p * Polynomial.C p.leadingCoeff⁻¹
  have hm : m.Monic := by
    dsimp [m]
    exact Polynomial.monic_mul_leadingCoeff_inv hpne
  have hmI : m ∈ I := by
    dsimp [m]
    exact I.mul_mem_right _ hpI
  have hmdeg : m.natDegree = n := by
    dsimp [m]
    rw [Polynomial.natDegree_mul_C hinv, hpdeg]
  have hIiff (f : ℝ[X]) : f ∈ I ↔ m ∣ f := by
    constructor
    · intro hf
      rw [← Polynomial.modByMonic_eq_zero_iff_dvd hm]
      by_contra hr0
      have hrI : f %ₘ m ∈ I := by
        rw [Polynomial.modByMonic_eq_sub_mul_div]
        exact I.sub_mem hf (I.mul_mem_right (f /ₘ m) hmI)
      have hneone : m ≠ 1 := by
        intro h1
        apply hr0
        have hmone : (1 : ℝ[X]).Monic := by simp
        have hz : f %ₘ (1 : ℝ[X]) = 0 :=
          (Polynomial.modByMonic_eq_zero_iff_dvd hmone).2 (one_dvd f)
        simp [h1]
      have hlt : (f %ₘ m).natDegree < m.natDegree :=
        Polynomial.natDegree_modByMonic_lt f hm hneone
      have hge : m.natDegree ≤ (f %ₘ m).natDegree := by
        rw [hmdeg]
        exact hmin (f %ₘ m) hrI hr0
      exact Nat.not_lt_of_ge hge hlt
    · intro hdiv
      obtain ⟨q, rfl⟩ := hdiv
      exact I.mul_mem_right q hmI
  have hmembership (f : ℝ[X]) : f ∈ I ↔ Polynomial.aeval T f (orderUnit V) = 0 := by
    change f ∈ _root_.Ideal.torsionOf ℝ[X] (Module.AEval' T) w ↔ _
    rw [_root_.Ideal.mem_torsionOf_iff]
    exact hconvert f
  refine ⟨m, hm, fun f => ?_⟩
  exact (hmembership f).symm.trans (hIiff f)

/-- A nonsquarefree nonzero polynomial has a nonzero square-zero residue. -/
theorem cyclic_annihilator_squarefree_1 (m : ℝ[X]) (hm : m ≠ 0) (hn : ¬ Squarefree m) :
    ∃ f : ℝ[X], ¬ m ∣ f ∧ m ∣ f ^ 2 := by
  change ¬ (∀ x : ℝ[X], x * x ∣ m → IsUnit x) at hn
  push Not at hn
  obtain ⟨x, hxm, hxunit⟩ := hn
  obtain ⟨q, hrepr⟩ := hxm
  have hx0 : x ≠ 0 := by
    intro hx
    apply hm
    rw [hx] at hrepr
    simpa using hrepr
  have hq0 : q ≠ 0 := by
    intro hq
    apply hm
    rw [hq] at hrepr
    simpa using hrepr
  refine ⟨x * q, ?_, ?_⟩
  · intro hdiv
    obtain ⟨a, ha⟩ := hdiv
    have hfa : x * q = (x * x * q) * a := by simpa [hrepr] using ha
    have hcancel : x * q * (x * a) = x * q * 1 := by
      calc
        x * q * (x * a) = (x * x * q) * a := by ring
        _ = x * q := hfa.symm
        _ = x * q * 1 := (mul_one _).symm
    have hxa : x * a = 1 := mul_left_cancel₀ (mul_ne_zero hx0 hq0) hcancel
    exact hxunit (isUnit_iff_exists.mpr ⟨a, hxa, by simpa [mul_comm] using hxa⟩)
  · exact ⟨q, by rw [hrepr]; ring⟩

omit [FiniteDimensional ℝ V] in
/-- Positivity of squares on the cyclic vector kills a square-zero residue. -/
theorem cyclic_annihilator_squarefree_2 (T : Module.End ℝ V) (f : ℝ[X])
    (harch : ArchimedeanCone V)
    (hsq : ∀ g : ℝ[X], 0 ≤ Polynomial.aeval T (g ^ 2) (orderUnit V))
    (hnil : Polynomial.aeval T (f ^ 2) (orderUnit V) = 0) :
    Polynomial.aeval T f (orderUnit V) = 0 := by
  let x : V := Polynomial.aeval T f (orderUnit V)
  have hcalc (r : ℝ) :
      Polynomial.aeval T ((f + Polynomial.C r) ^ 2) (orderUnit V) =
        Polynomial.aeval T (f ^ 2) (orderUnit V) + (2 * r) • x + (r ^ 2) • orderUnit V := by
    have hp : (f + Polynomial.C r) ^ 2 =
      f ^ 2 + f * Polynomial.C r + Polynomial.C r * f + (Polynomial.C r) ^ 2 := by
      rw [pow_two]
      ring
    rw [hp]
    simp only [map_add, map_pow, map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
      Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc, one_mul, LinearMap.add_apply,
      LinearMap.smul_apply, x]
    have hsqEval : ((r • (1 : Module.End ℝ V)) ^ 2) (orderUnit V) =
        r ^ 2 • orderUnit V := by
      rw [pow_two, Module.End.mul_apply]
      simp [smul_smul, pow_two]
    have hcross : r • ((Polynomial.aeval T f) (orderUnit V)) +
        r • ((Polynomial.aeval T f) (orderUnit V)) =
        (2 * r) • ((Polynomial.aeval T f) (orderUnit V)) := by
      rw [← add_smul]
      congr 1
      ring
    rw [hsqEval]
    calc
      _ = ((Polynomial.aeval T (f ^ 2)) (orderUnit V)) +
          (r • ((Polynomial.aeval T f) (orderUnit V)) +
            r • ((Polynomial.aeval T f) (orderUnit V))) + r ^ 2 • orderUnit V := by
            rw [map_pow]
            ac_rfl
      _ = _ := by rw [hcross, ← map_pow]
  have hbound (ε : ℝ) (hε : 0 < ε) : -(ε • orderUnit V) ≤ x := by
    have hpos := hsq (f + Polynomial.C (2 * ε))
    rw [hcalc, hnil] at hpos
    have hpos' : 0 ≤ (4 * ε) • x + (4 * ε ^ 2) • orderUnit V := by
      have hc₁ : 2 * (2 * ε) = 4 * ε := by ring
      have hc₂ : (2 * ε) ^ 2 = 4 * ε ^ 2 := by ring
      simpa only [zero_add, hc₁, hc₂] using hpos
    have hdiv := OrderUnitSpace.smul_nonneg' (show 0 ≤ (4 * ε)⁻¹ by positivity) hpos'
    have hdiv' : 0 ≤ x + ε • orderUnit V := by
      have hc₁ : ε⁻¹ * 4⁻¹ * (4 * ε) = 1 := by field_simp [ne_of_gt hε]
      have hc₂ : ε⁻¹ * 4⁻¹ * (4 * ε ^ 2) = ε := by field_simp [ne_of_gt hε]
      simpa [smul_add, smul_smul, hc₁, hc₂] using hdiv
    apply OrderUnitSpace.le_of_sub_nonneg
    simpa [sub_eq_add_neg] using hdiv'
  have hboundNeg (ε : ℝ) (hε : 0 < ε) : -(ε • orderUnit V) ≤ -x := by
    have hpos := hsq (f + Polynomial.C (-2 * ε))
    rw [hcalc, hnil] at hpos
    have hpos' : 0 ≤ (-4 * ε) • x + (4 * ε ^ 2) • orderUnit V := by
      have hc₁ : 2 * (-2 * ε) = -4 * ε := by ring
      have hc₂ : (-2 * ε) ^ 2 = 4 * ε ^ 2 := by ring
      simpa only [zero_add, hc₁, hc₂] using hpos
    have hdiv := OrderUnitSpace.smul_nonneg' (show 0 ≤ (4 * ε)⁻¹ by positivity) hpos'
    have hdiv' : 0 ≤ -x + ε • orderUnit V := by
      have hc₁ : ε⁻¹ * 4⁻¹ * (4 * ε) = 1 := by field_simp [ne_of_gt hε]
      have hc₂ : ε⁻¹ * 4⁻¹ * (4 * ε ^ 2) = ε := by field_simp [ne_of_gt hε]
      simpa [smul_add, smul_smul, hc₁, hc₂] using hdiv
    apply OrderUnitSpace.le_of_sub_nonneg
    simpa [sub_eq_add_neg, add_comm] using hdiv'
  have hx : 0 ≤ x := harch x hbound
  have hnx : 0 ≤ -x := harch (-x) hboundNeg
  exact le_antisymm (OrderUnitSpace.le_of_sub_nonneg (by simpa using hnx)) hx

/-- If an irreducible factor repeats, the polynomial
m divided by that factor gives a nonzero square-zero residue. Apply square
positivity to 1 + t f for every real t and use order-unit boundedness. -/
theorem cyclic_annihilator_squarefree (T : Module.End ℝ V) (m : ℝ[X])
    (hm : m.Monic) (hker : ∀ f : ℝ[X], Polynomial.aeval T f (orderUnit V) = 0 ↔ m ∣ f)
    (harch : ArchimedeanCone V)
    (hsq : ∀ f : ℝ[X], 0 ≤ Polynomial.aeval T (f ^ 2) (orderUnit V)) :
    Squarefree m := by
  by_contra hn
  obtain ⟨f, hnf, hf⟩ := cyclic_annihilator_squarefree_1 m hm.ne_zero hn
  exact hnf ((hker f).mp (cyclic_annihilator_squarefree_2 T f harch hsq ((hker _).mpr hf)))

/-- A nonsplit real polynomial has an irreducible quadratic factor. -/
theorem cyclic_annihilator_splits_1 (m : ℝ[X]) (hns : ¬ m.Splits) :
    ∃ q : ℝ[X], Irreducible q ∧ q.natDegree = 2 ∧ q ∣ m := by
  classical
  have hnot : ¬ ∀ {g : ℝ[X]}, Irreducible g → g ∣ m → g.degree = 1 := by
    intro h
    apply hns
    by_cases hm0 : m = 0
    · simp [hm0]
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hm0
    rw [← hu]
    refine (Polynomial.Splits.multisetProd ?_).mul u.isUnit.splits
    intro g hg
    exact Polynomial.Splits.of_degree_eq_one
      (h (UniqueFactorizationMonoid.irreducible_of_factor g hg)
        (UniqueFactorizationMonoid.dvd_of_mem_factors hg))
  push Not at hnot
  obtain ⟨q, hqirr, hqdiv, hqdeg⟩ := hnot
  refine ⟨q, hqirr, ?_, hqdiv⟩
  have hle := hqirr.natDegree_le_two
  have hne : q.natDegree ≠ 1 := by
    intro hn
    apply hqdeg
    rw [Polynomial.degree_eq_natDegree hqirr.ne_zero, hn]
    norm_num
  have hpos : 0 < q.natDegree :=
    Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hqirr)
  omega

/-- Isolate the quadratic factor by Bézout and lift a square root of minus one and the local
unit. -/
theorem cyclic_annihilator_splits_2 (m q : ℝ[X]) (hm : m.Monic) (hfree : Squarefree m)
    (hq : Irreducible q) (hdeg : q.natDegree = 2) (hdvd : q ∣ m) :
    ∃ f g : ℝ[X], ¬ m ∣ f ^ 2 ∧ m ∣ f ^ 2 + g ^ 2 := by
  classical
  let a : ℝ := q.coeff 2
  let b : ℝ := q.coeff 1
  let c : ℝ := q.coeff 0
  have hform : q = Polynomial.C c + Polynomial.C b * Polynomial.X +
      Polynomial.C a * Polynomial.X ^ 2 := by
    ext n
    by_cases hn : n ≤ 2
    · interval_cases n <;> simp [a, b, c]
    · have hn0 : n ≠ 0 := by omega
      have hn1 : n ≠ 1 := by omega
      have hn2 : n ≠ 2 := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < n)]
      simp only [Polynomial.coeff_add]
      simp only [Polynomial.coeff_C_of_ne_zero hn0, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_of_ne_one hn1, Polynomial.coeff_X_pow, if_neg hn2,
        mul_zero, add_zero]
  have ha : a ≠ 0 := by
    dsimp [a]
    rw [← hdeg, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hq.ne_zero
  let D : ℝ := b ^ 2 - 4 * a * c
  have hD : D < 0 := by
    by_contra h
    have hnD : 0 ≤ D := le_of_not_gt h
    have hsqrt : Real.sqrt D ^ 2 = D := Real.sq_sqrt hnD
    have hsqrt' : Real.sqrt (b ^ 2 - a * 4 * c) ^ 2 = b ^ 2 - a * 4 * c := by
      rw [show b ^ 2 - a * 4 * c = b ^ 2 - 4 * a * c by ring]
      exact hsqrt
    let x : ℝ := (-b + Real.sqrt D) / (2 * a)
    have heval : q.eval x = a * x ^ 2 + b * x + c := by
      rw [hform]
      simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_pow]
      ring
    have hx : q.IsRoot x := by
      change q.eval x = 0
      rw [heval]
      dsimp [x, D]
      field_simp [ha]
      linear_combination hsqrt'
    have hnot := hq.not_isRoot_of_natDegree_ne_one (by omega : q.natDegree ≠ 1) (x := x)
    exact hnot hx
  let d : ℝ := Real.sqrt (-D)
  have hd2 : d ^ 2 = -D := Real.sq_sqrt (le_of_lt (neg_pos.mpr hD))
  have hd0 : d ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (neg_pos.mpr hD))
  let u : ℝ[X] := Polynomial.C (2 * a) * Polynomial.X + Polynomial.C b
  let t : ℝ[X] := Polynomial.C d⁻¹ * u
  have hpoly : u ^ 2 + Polynomial.C (d ^ 2) = Polynomial.C (4 * a) * q := by
    rw [hd2, hform]
    simp [u, D, Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_sub,
      Polynomial.C_ofNat]
    ring
  have hunit : Polynomial.C d⁻¹ ^ 2 * Polynomial.C (d ^ 2) = 1 := by
    rw [← Polynomial.C_pow, ← Polynomial.C_mul]
    simp [hd0]
  have htid : t ^ 2 + 1 = Polynomial.C d⁻¹ ^ 2 * (u ^ 2 + Polynomial.C (d ^ 2)) := by
    dsimp [t]
    rw [← hunit]
    ring
  have hqt : q ∣ t ^ 2 + 1 := by
    refine ⟨Polynomial.C d⁻¹ ^ 2 * Polynomial.C (4 * a), ?_⟩
    calc
      t ^ 2 + 1 = Polynomial.C d⁻¹ ^ 2 * (u ^ 2 + Polynomial.C (d ^ 2)) := htid
      _ = Polynomial.C d⁻¹ ^ 2 * (Polynomial.C (4 * a) * q) := by rw [hpoly]
      _ = q * (Polynomial.C d⁻¹ ^ 2 * Polynomial.C (4 * a)) := by ring
  obtain ⟨r, hr⟩ := hdvd
  refine ⟨r, r * t, ?_, ?_⟩
  · intro hdiv
    have hm0 : m ≠ 0 := hm.ne_zero
    have hr0 : r ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hr
      exact hm0 hr
    obtain ⟨k, hk⟩ := hdiv
    have hc : r = q * k := by
      apply mul_left_cancel₀ hr0
      calc
        r * r = m * k := by simpa [pow_two] using hk
        _ = (q * r) * k := by rw [hr]
        _ = r * (q * k) := by ring
    have hq2 : q * q ∣ m := by
      refine ⟨k, ?_⟩
      rw [hr, hc]
      ring
    exact hq.not_isUnit (hfree q hq2)
  · obtain ⟨s, hs⟩ := hqt
    refine ⟨r * s, ?_⟩
    rw [hr]
    calc
      r ^ 2 + (r * t) ^ 2 = r ^ 2 * (1 + t ^ 2) := by ring
      _ = r ^ 2 * (q * s) := by rw [← hs]; ring
      _ = (q * r) * (r * s) := by ring

omit [FiniteDimensional ℝ V] in
/-- A positive-square cyclic evaluation kills both residues when their sum vanishes. -/
theorem cyclic_annihilator_splits_3 (T : Module.End ℝ V) (f g : ℝ[X])
    (hsq : ∀ h : ℝ[X], 0 ≤ Polynomial.aeval T (h ^ 2) (orderUnit V))
    (hzero : Polynomial.aeval T (f ^ 2 + g ^ 2) (orderUnit V) = 0) :
    Polynomial.aeval T (f ^ 2) (orderUnit V) = 0 := by
  have hposf := hsq f
  have hposg := hsq g
  have hsum : Polynomial.aeval T (f ^ 2) (orderUnit V) +
      Polynomial.aeval T (g ^ 2) (orderUnit V) = 0 := by
    simpa only [Polynomial.aeval_add, LinearMap.add_apply] using hzero
  have hle : Polynomial.aeval T (f ^ 2) (orderUnit V) ≤ 0 := by
    rw [← hsum]
    simpa only [add_zero] using
      OrderUnitSpace.add_le_add_left 0
        (Polynomial.aeval T (g ^ 2) (orderUnit V)) hposg
        (Polynomial.aeval T (f ^ 2) (orderUnit V))
  exact le_antisymm hle hposf

/-- Factor the squarefree annihilator over ℝ.
On an irreducible quadratic use the class of (X − re z) / im z, whose
square is −1. Extend it and the local unit by zero on the complementary
factor via Bézout. Positivity of their squares contradicts pointedness. -/
theorem cyclic_annihilator_splits (T : Module.End ℝ V) (m : ℝ[X])
    (hm : m.Monic) (hfree : Squarefree m)
    (hker : ∀ f : ℝ[X], Polynomial.aeval T f (orderUnit V) = 0 ↔ m ∣ f)
    (hsq : ∀ f : ℝ[X], 0 ≤ Polynomial.aeval T (f ^ 2) (orderUnit V)) :
    m.Splits := by
  by_contra hns
  obtain ⟨q, hq, hdeg, hdvd⟩ := cyclic_annihilator_splits_1 m hns
  obtain ⟨f, g, hf, hfg⟩ := cyclic_annihilator_splits_2 m q hm hfree hq hdeg hdvd
  exact hf ((hker _).mp (cyclic_annihilator_splits_3 T f g hsq ((hker _).mpr hfg)))

/-- Interpolate the constant one, X, and the Kronecker products modulo the squarefree split
polynomial. -/
theorem sharp_frame_of_split_annihilator_1 (m : ℝ[X]) (hm : m.Monic)
    (hfree : Squarefree m) (hsplit : m.Splits) :
    ∃ (n : ℕ) (c : Fin n → ℝ) (l : Fin n → ℝ[X]),
      m ∣ (∑ i, l i) - 1 ∧
      m ∣ (∑ i, c i • l i) - Polynomial.X ∧
      (∀ i, ¬ m ∣ l i) ∧
      (∀ i, m ∣ l i * l i - l i) ∧
      ∀ i j, i ≠ j → m ∣ l i * l j := by
  classical
  have hm0 : m ≠ 0 := hm.ne_zero
  have hrnodup : m.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro a
    rw [Polynomial.count_roots]
    by_contra h
    have hmult : 2 ≤ m.rootMultiplicity a := by omega
    have hdvd : (Polynomial.X - Polynomial.C a) ^ 2 ∣ m :=
      (Polynomial.le_rootMultiplicity_iff hm0).mp hmult
    have hnot :=
      (squarefree_iff_irreducible_sq_not_dvd_of_ne_zero hm0).mp hfree
    exact hnot (Polynomial.X - Polynomial.C a) (Polynomial.irreducible_X_sub_C a)
      (by simpa [pow_two] using hdvd)
  let s := m.roots.toFinset
  let n := s.card
  let e : s ≃ Fin n := s.equivFin
  let x : Fin n → ℝ := fun i => (e.symm i).val
  have hxinj : Function.Injective x := by
    intro i j hij
    apply e.symm.injective
    exact Subtype.ext hij
  have hmult (a : ℝ) (ha : a ∈ s) : m.rootMultiplicity a = 1 := by
    rw [← Polynomial.count_roots]
    exact Multiset.count_eq_one_of_mem hrnodup (Multiset.mem_toFinset.mp ha)
  have hsub : (∏ a ∈ s, (Polynomial.X - Polynomial.C a)) =
      ∏ a : s, (Polynomial.X - Polynomial.C a.val) := by
    exact Finset.prod_subtype s (fun a => Iff.rfl) _
  have hchange : (∏ a : s, (Polynomial.X - Polynomial.C a.val)) =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (x i)) := by
    apply Fintype.prod_equiv e
    intro a
    simp [x]
  have hrootprod : (∏ a ∈ s, (Polynomial.X - Polynomial.C a) ^
      m.rootMultiplicity a) = ∏ a ∈ s, (Polynomial.X - Polynomial.C a) := by
    apply Finset.prod_congr rfl
    intro a ha
    rw [hmult a ha]
    simp
  have hmprod : m = ∏ i : Fin n, (Polynomial.X - Polynomial.C (x i)) := by
    rw [hsplit.eq_prod_roots_of_monic hm,
      Polynomial.prod_multiset_root_eq_finset_root]
    rw [hrootprod, hsub, hchange]
  let d : Fin n → ℝ := fun i => ∏ j ∈ Finset.univ.erase i, (x i - x j)
  have hd (i : Fin n) : d i ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    rcases Finset.mem_erase.mp hj with ⟨hji, _⟩
    exact sub_ne_zero.mpr (fun h => hji (hxinj h).symm)
  let L : Fin n → ℝ[X] := fun i =>
    Polynomial.C ((d i)⁻¹) * ∏ j ∈ Finset.univ.erase i,
      (Polynomial.X - Polynomial.C (x j))
  have hEval (i k : Fin n) : (L i).eval (x k) = if k = i then 1 else 0 := by
    by_cases hki : k = i
    · subst k
      simp [L, d, Polynomial.eval_prod, hd]
    · have hk : k ∈ Finset.univ.erase i :=
        Finset.mem_erase.mpr ⟨hki, Finset.mem_univ _⟩
      have hp : ∏ j ∈ Finset.univ.erase i, (x k - x j) = 0 := by
        exact Finset.prod_eq_zero hk (by simp)
      simp [L, Polynomial.eval_prod, hki, hp]
  have hsum (k : Fin n) : (∑ i : Fin n, (L i).eval (x k)) = 1 := by
    simp [hEval]
  have hsumx (k : Fin n) : (∑ i : Fin n, (x i • L i).eval (x k)) = x k := by
    simp [hEval]
  have hdiv (p : ℝ[X]) (hp : ∀ k : Fin n, p.eval (x k) = 0) : m ∣ p := by
    rw [hmprod]
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro i hi j hj hij
      exact Polynomial.pairwise_coprime_X_sub_C hxinj hij
    · intro i hi
      rw [Polynomial.dvd_iff_isRoot]
      change p.eval (x i) = 0
      exact hp i
  refine ⟨n, x, L, ?_, ?_, ?_, ?_, ?_⟩
  · apply hdiv
    intro k
    simp only [Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_one]
    rw [hsum]
    ring
  · apply hdiv
    intro k
    simp only [Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_X]
    rw [hsumx]
    ring
  · intro i hi
    have hroot : m.eval (x i) = 0 := by
      have hmemb : x i ∈ m.roots :=
        Multiset.mem_toFinset.mp (e.symm i).property
      have hr := (Polynomial.mem_roots hm0).mp hmemb
      change m.eval (x i) = 0 at hr
      exact hr
    have hzero := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hi hroot
    simp [hEval] at hzero
  · intro i
    apply hdiv
    intro k
    simp only [Polynomial.eval_sub, Polynomial.eval_mul]
    rw [hEval i k]
    by_cases hk : k = i <;> simp [hk]
  · intro i j hij
    apply hdiv
    intro k
    simp only [Polynomial.eval_mul]
    rw [hEval i k, hEval j k]
    by_cases hki : k = i
    · subst k
      simp [hij]
    · simp [hki]

omit [FiniteDimensional ℝ V] in
/-- Evaluate polynomial congruences at the cyclic unit to get the frame sum, eigenvalue
expansion, and nonzero idempotents. -/
theorem sharp_frame_of_split_annihilator_2 (T : Module.End ℝ V) (m : ℝ[X]) {n : ℕ}
    (c : Fin n → ℝ) (l : Fin n → ℝ[X])
    (hker : ∀ f : ℝ[X], Polynomial.aeval T f (orderUnit V) = 0 ↔ m ∣ f)
    (hone : m ∣ (∑ i, l i) - 1) (hx : m ∣ (∑ i, c i • l i) - Polynomial.X)
    (hn : ∀ i, ¬ m ∣ l i) (hid : ∀ i, m ∣ l i * l i - l i) :
    (∑ i, Polynomial.aeval T (l i) (orderUnit V)) = orderUnit V ∧
    (∑ i, c i • Polynomial.aeval T (l i) (orderUnit V)) =
      Polynomial.aeval T (Polynomial.X : ℝ[X]) (orderUnit V) ∧
    (∀ i, Polynomial.aeval T (l i) (orderUnit V) ≠ 0) ∧
    (∀ i, Polynomial.aeval T (l i ^ 2) (orderUnit V) =
      Polynomial.aeval T (l i) (orderUnit V)) := by
  have hz (f : ℝ[X]) (hf : m ∣ f) :
      Polynomial.aeval T f (orderUnit V) = 0 := (hker f).2 hf
  have hs : Polynomial.aeval T (∑ i, l i) (orderUnit V) = orderUnit V :=
    sub_eq_zero.mp (by
      simpa only [map_sub, Polynomial.aeval_one, LinearMap.sub_apply,
        Module.End.one_apply] using hz ((∑ i, l i) - 1) hone)
  have hsum :
      Polynomial.aeval T (∑ i, c i • l i) (orderUnit V) =
        ∑ i, c i • Polynomial.aeval T (l i) (orderUnit V) := by
    simp
  have hxv :
      Polynomial.aeval T (∑ i, c i • l i) (orderUnit V) =
        Polynomial.aeval T (Polynomial.X : ℝ[X]) (orderUnit V) :=
    sub_eq_zero.mp (by
      simpa only [map_sub, LinearMap.sub_apply] using
        hz ((∑ i, c i • l i) - Polynomial.X) hx)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using hs
  · rw [← hsum]
    exact hxv
  · intro i hi
    exact hn i ((hker (l i)).1 hi)
  · intro i
    have h := hz (l i * l i - l i) (hid i)
    have hh :
        Polynomial.aeval T (l i * l i) (orderUnit V) -
          Polynomial.aeval T (l i) (orderUnit V) = 0 := by
      simpa only [map_sub, LinearMap.sub_apply] using h
    have heq := sub_eq_zero.mp hh
    simpa only [pow_two] using heq

omit [FiniteDimensional ℝ V] in
/-- An idempotent residue and its complement are squares, so both cyclic evaluations are
nonnegative. -/
theorem sharp_frame_of_split_annihilator_3 (T : Module.End ℝ V) (l : ℝ[X])
    (hid : Polynomial.aeval T (l ^ 2) (orderUnit V) = Polynomial.aeval T l (orderUnit V))
    (hsq : ∀ f : ℝ[X], 0 ≤ Polynomial.aeval T (f ^ 2) (orderUnit V)) :
    orderEffect (Polynomial.aeval T l (orderUnit V)) := by
  let p := Polynomial.aeval T l (orderUnit V)
  change 0 ≤ p ∧ p ≤ orderUnit V
  constructor
  · have hp : 0 ≤ p := by
      dsimp [p]
      rw [← hid]
      exact hsq l
    exact hp
  · have hc : 0 ≤ Polynomial.aeval T ((1 - l) ^ 2) (orderUnit V) := hsq (1 - l)
    have heval : Polynomial.aeval T ((1 - l) ^ 2) (orderUnit V) = orderUnit V - p := by
      rw [show ((1 : ℝ[X]) - l) ^ 2 = 1 - 2 * l + l ^ 2 by ring]
      have hpow : (Polynomial.aeval T l ^ 2) (orderUnit V) = p := by
        rw [← map_pow]
        exact hid
      have htwo : (Polynomial.aeval T (2 : ℝ[X])) (Polynomial.aeval T l (orderUnit V)) =
          (2 : ℝ) • Polynomial.aeval T l (orderUnit V) := by
        have hc : (2 : ℝ[X]) = Polynomial.C (2 : ℝ) := (Polynomial.C_eq_natCast 2).symm
        rw [hc, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
        simp
      simp [p, hpow, htwo]
      module
    rw [heval] at hc
    exact OrderUnitSpace.le_of_sub_nonneg hc

/-- Van de Wetering Corollary 7. Evaluate Lagrange
polynomials at T and the order unit. Idempotence modulo m and square
positivity produce effects, and polynomial multiplication gives sharpness
and orthogonality. Interpolate X to recover a. -/
theorem sharp_frame_of_split_annihilator (P : OrderProduct V) {a : V} {T : Module.End ℝ V}
    (hT : CyclicProduct P a T) (m : ℝ[X]) (hm : m.Monic) (hfree : Squarefree m)
    (hsplit : m.Splits)
    (hker : ∀ f : ℝ[X], Polynomial.aeval T f (orderUnit V) = 0 ↔ m ∣ f)
    (hsq : ∀ f : ℝ[X], 0 ≤ Polynomial.aeval T (f ^ 2) (orderUnit V)) :
    ∃ (n : ℕ) (p : Fin n → V) (coefficients : Fin n → ℝ),
      SharpFrame P p (orderUnit V) ∧ a = ∑ i, coefficients i • p i := by
  obtain ⟨n, c, l, hone, hx, hn, hid, hortho⟩ :=
    sharp_frame_of_split_annihilator_1 m hm hfree hsplit
  obtain ⟨htotal, hvalue, hne, hsqeq⟩ :=
    sharp_frame_of_split_annihilator_2 T m c l hker hone hx hn hid
  let p (i : Fin n) := Polynomial.aeval T (l i) (orderUnit V)
  have he (i : Fin n) : orderEffect (p i) :=
    sharp_frame_of_split_annihilator_3 T (l i) (hsqeq i) hsq
  refine ⟨n, p, c, ⟨?_, ?_, htotal⟩, hT.eval_X.symm.trans hvalue.symm⟩
  · intro i
    refine ⟨⟨he i, ?_⟩, hne i⟩
    exact (hT.agrees _ _ (he i) (he i)).trans (by simpa only [pow_two] using hsqeq i)
  · intro i j hij
    exact (hT.agrees _ _ (he i) (he j)).trans ((hker _).mpr (hortho i j hij))

/-- Van de Wetering Corollary 7. Normalize an
arbitrary vector into the effect interval with the order-unit bound. Undo
that affine normalization using the sum of the sharp frame. -/
theorem extend_sharp_frame_from_effects (P : OrderProduct V)
    (heffect : ∀ a, orderEffect a → ∃ (n : ℕ) (p : Fin n → V) (c : Fin n → ℝ),
      SharpFrame P p (orderUnit V) ∧ a = ∑ i, c i • p i) :
    ∀ x : V, ∃ (n : ℕ) (p : Fin n → V) (c : Fin n → ℝ),
      SharpFrame P p (orderUnit V) ∧ x = ∑ i, c i • p i := by
  have hfd : FiniteDimensional ℝ V := inferInstance
  intro x
  obtain ⟨r, hr0, hr⟩ := OrderUnitSpace.archimedean x
  obtain ⟨s, hs0, hs⟩ := OrderUnitSpace.archimedean (-x)
  set c : ℝ := r + s + 1 with hc
  have hcpos : (0 : ℝ) < c := by positivity
  have hcne : c ≠ 0 := ne_of_gt hcpos
  have hxs_nonneg : (0 : V) ≤ x + s • orderUnit V := by
    have h := OrderUnitSpace.add_le_add_left (-x) (s • orderUnit V) hs x
    rwa [add_neg_cancel] at h
  have hxs_le : x + s • orderUnit V ≤ c • orderUnit V := by
    calc x + s • orderUnit V ≤ r • orderUnit V + s • orderUnit V :=
          OrderUnitSpace.add_le_add_right' hr _
      _ = (r + s) • orderUnit V := (add_smul r s (orderUnit V)).symm
      _ ≤ c • orderUnit V :=
          OrderUnitSpace.smul_le_smul_of_le_of_nonneg (by rw [hc]; linarith)
            OrderUnitSpace.ousUnit_nonneg
  have ha : OrderUnitSpace.IsEffect (c⁻¹ • (x + s • orderUnit V)) := by
    refine ⟨OrderUnitSpace.smul_nonneg' (le_of_lt (inv_pos.mpr hcpos)) hxs_nonneg, ?_⟩
    have h := OrderUnitSpace.smul_nonneg_mono c⁻¹ (le_of_lt (inv_pos.mpr hcpos)) hxs_le
    rwa [smul_smul, inv_mul_cancel₀ hcne, one_smul] at h
  have hx : x = c • (c⁻¹ • (x + s • orderUnit V)) - s • orderUnit V := by
    rw [smul_smul, mul_inv_cancel₀ hcne, one_smul]
    abel
  obtain ⟨n, p, coeff, hframe, hdecomp⟩ := heffect _ ha
  refine ⟨n, p, fun i => c * coeff i - s, hframe, ?_⟩
  have hone : c • (c⁻¹ • (x + s • orderUnit V)) = ∑ i, (c * coeff i) • p i := by
    rw [hdecomp, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul]
  have htwo : s • orderUnit V = ∑ i, s • p i := by
    rw [← hframe.total, Finset.smul_sum]
  rw [hx, hone, htwo, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [sub_smul]

omit [FiniteDimensional ℝ V] in
/-- Show the orthocomplement of a sharp is sharp using the right-unit identity. -/
theorem sharp_order_rules_1 (P : OrderProduct V) (L : LeftMaps P)
    (hunit : ∀ a, orderEffect a → L.map a (orderUnit V) = a)
    (p : V) (hp : sharp P p) : sharp P (orderUnit V - p) := by
  let e : V := orderUnit V - p
  have he : orderEffect e := by
    change 0 ≤ e ∧ e ≤ orderUnit V
    constructor
    · exact OrderUnitSpace.sub_nonneg_of_le hp.1.2
    · apply OrderUnitSpace.le_of_sub_nonneg
      simpa [e, sub_sub_cancel] using hp.1.1
  have hsum : p + e = orderUnit V := by
    dsimp [e]
    abel
  have hsum_effect : orderEffect (p + e) := by
    rw [hsum]
    exact OrderUnitSpace.isEffect_unit
  have hpu : P.sp p (orderUnit V) = p := by
    rw [← L.on_effects p (orderUnit V) hp.1 OrderUnitSpace.isEffect_unit,
      hunit p hp.1]
  have hpe_decomp : P.sp p (orderUnit V) = P.sp p p + P.sp p e := by
    simpa only [hsum] using P.S1 p p e hp.1 hp.1 he hsum_effect
  have hpe_zero : P.sp p e = 0 := by
    have h : P.sp p p + P.sp p e = p := hpe_decomp.symm.trans hpu
    rw [hp.2] at h
    exact add_left_cancel (a := p) (by simpa using h)
  have hep_zero : P.sp e p = 0 := P.S4 p e hp.1 he hpe_zero
  have heu : P.sp e (orderUnit V) = e := by
    have hmap := L.on_effects e (orderUnit V) he OrderUnitSpace.isEffect_unit
    rw [← hmap]
    exact hunit e he
  have he_decomp : P.sp e (orderUnit V) = P.sp e p + P.sp e e := by
    simpa only [hsum] using P.S1 e p e he hp.1 he hsum_effect
  have he_idem : P.sp e e = e := by
    rw [hep_zero, zero_add] at he_decomp
    rw [heu] at he_decomp
    exact he_decomp.symm
  change orderEffect e ∧ P.sp e e = e
  exact ⟨he, he_idem⟩

omit [FiniteDimensional ℝ V] in
/-- Use positivity and the complementary sharp to characterize effects fixed from both sides. -/
theorem sharp_order_rules_2 (P : OrderProduct V) (L : LeftMaps P)
    (hunit : ∀ a, orderEffect a → L.map a (orderUnit V) = a)
    (p a : V) (hp : sharp P p) (hc : sharp P (orderUnit V - p)) (ha : orderEffect a) :
    (a ≤ p ↔ P.sp p a = a ∧ P.sp a p = a) ∧
    (a ≤ p ↔ P.sp (orderUnit V - p) a = 0) := by
  have hzero : orderEffect (0 : V) := by
    change (0 : V) ≤ 0 ∧ (0 : V) ≤ orderUnit V
    exact ⟨le_rfl, OrderUnitSpace.ousUnit_nonneg⟩
  have hone : orderEffect (orderUnit V) := by
    change (0 : V) ≤ orderUnit V ∧ orderUnit V ≤ orderUnit V
    exact ⟨OrderUnitSpace.ousUnit_nonneg, le_rfl⟩
  have hzero_right (x : V) (hx : orderEffect x) : P.sp x 0 = 0 := by
    have hsum := P.S1 x 0 0 hx hzero hzero (by simpa using hzero)
    have hcancel : P.sp x 0 + P.sp x 0 = P.sp x 0 + 0 := by
      simpa only [zero_add, add_zero] using hsum.symm
    exact add_left_cancel hcancel
  have hzero_left (x : V) (hx : orderEffect x) : P.sp 0 x = 0 := by
    exact P.S4 x 0 hx hzero (hzero_right x hx)
  have hunit_right (x : V) (hx : orderEffect x) : P.sp x (orderUnit V) = x := by
    have hcomm : P.sp x 0 = P.sp 0 x := by rw [hzero_right x hx, hzero_left x hx]
    have h := P.S6_compl x 0 hx hzero hcomm
    have h' : P.sp x (orderUnit V) = P.sp (orderUnit V) x := by simpa using h
    exact h'.trans (P.S3 x hx)
  have hq : orderEffect (orderUnit V - p) := hc.1
  have hsum : p + (orderUnit V - p) = orderUnit V := by abel
  have hcomm_pq : P.sp p (orderUnit V - p) = P.sp (orderUnit V - p) p :=
    P.S6_compl p p hp.1 hp.1 (by rw [hp.2])
  have hpq_zero : P.sp p (orderUnit V - p) = 0 := by
    have h := P.S1 p p (orderUnit V - p) hp.1 hp.1 hq (by rw [hsum]; exact hone)
    rw [hsum, hunit_right p hp.1, hp.2] at h
    have hc : p + P.sp p (orderUnit V - p) = p + 0 := by
      simpa only [add_zero] using h.symm
    exact add_left_cancel hc
  have hqp_zero : P.sp (orderUnit V - p) p = 0 := hcomm_pq.symm.trans hpq_zero
  have hq_comp : orderUnit V - (orderUnit V - p) = p := by abel
  have hle_fixed (hle : a ≤ p) :
      P.sp p a = a ∧ P.sp a p = a ∧ P.sp (orderUnit V - p) a = 0 := by
    have hpa : 0 ≤ p - a := OrderUnitSpace.sub_nonneg_of_le hle
    have hmap : 0 ≤ L.map (orderUnit V - p) (p - a) :=
      L.positive (orderUnit V - p) (p - a) hq hpa
    have hmap_eq : L.map (orderUnit V - p) (p - a) = 0 - P.sp (orderUnit V - p) a := by
      rw [map_sub, L.on_effects (orderUnit V - p) p hq hp.1,
        L.on_effects (orderUnit V - p) a hq ha, hqp_zero]
    have hqa_nonneg : 0 ≤ P.sp (orderUnit V - p) a := by
      rw [← L.on_effects (orderUnit V - p) a hq ha]
      exact L.positive (orderUnit V - p) a hq ha.1
    have hqa_zero : P.sp (orderUnit V - p) a = 0 := by
      rw [hmap_eq] at hmap
      have hle : P.sp (orderUnit V - p) a ≤ 0 :=
        OrderUnitSpace.le_of_sub_nonneg (by simpa only [zero_sub] using hmap)
      exact le_antisymm hle hqa_nonneg
    have haq_zero : P.sp a (orderUnit V - p) = 0 :=
      P.S4 (orderUnit V - p) a hq ha hqa_zero
    have hcomm : P.sp a (orderUnit V - p) = P.sp (orderUnit V - p) a := by
      rw [haq_zero, hqa_zero]
    have hcompat := P.S6_compl a (orderUnit V - p) ha hq hcomm
    rw [hq_comp] at hcompat
    have hadd := P.S1 a p (orderUnit V - p) ha hp.1 hq (by rw [hsum]; exact hone)
    rw [hsum, hunit_right a ha, haq_zero, add_zero] at hadd
    have hright : P.sp a p = a := hadd.symm
    have hleft : P.sp p a = a := hcompat.symm.trans hright
    exact ⟨hleft, hright, hqa_zero⟩
  have hle_of_left (hfix : P.sp p a = a) : a ≤ p := by
    have hua : 0 ≤ orderUnit V - a := OrderUnitSpace.sub_nonneg_of_le ha.2
    have hpos : 0 ≤ L.map p (orderUnit V - a) :=
      L.positive p (orderUnit V - a) hp.1 hua
    have hmap : L.map p (orderUnit V - a) = p - a := by
      rw [map_sub, hunit p hp.1, L.on_effects p a hp.1 ha, hfix]
    rw [hmap] at hpos
    exact OrderUnitSpace.le_of_sub_nonneg hpos
  have hle_of_comp (hz : P.sp (orderUnit V - p) a = 0) : a ≤ p := by
    have haq_zero : P.sp a (orderUnit V - p) = 0 :=
      P.S4 (orderUnit V - p) a hq ha hz
    have hcomm : P.sp a (orderUnit V - p) = P.sp (orderUnit V - p) a := by
      rw [haq_zero, hz]
    have hcompat := P.S6_compl a (orderUnit V - p) ha hq hcomm
    rw [hq_comp] at hcompat
    have hadd := P.S1 a p (orderUnit V - p) ha hp.1 hq (by rw [hsum]; exact hone)
    rw [hsum, hunit_right a ha, haq_zero, add_zero] at hadd
    have hright : P.sp a p = a := hadd.symm
    have hleft : P.sp p a = a := hcompat.symm.trans hright
    exact hle_of_left hleft
  constructor
  · constructor
    · intro hle
      rcases hle_fixed hle with ⟨hleft, hright, _⟩
      exact ⟨hleft, hright⟩
    · rintro ⟨hleft, _⟩
      exact hle_of_left hleft
  · constructor
    · intro hle
      exact (hle_fixed hle).2.2
    · exact hle_of_comp

omit [FiniteDimensional ℝ V] in
/-- Subtract comparable sharps using their mutual fixed-point identities. -/
theorem sharp_order_rules_3 (P : OrderProduct V) (p q : V)
    (hp : sharp P p) (hq : sharp P q) (hle : q ≤ p)
    (hpq : P.sp p q = q) (hqp : P.sp q p = q) : sharp P (p - q) := by
  rcases hp with ⟨hpE, hpp⟩
  rcases hq with ⟨hqE, hqq⟩
  change 0 ≤ p ∧ p ≤ orderUnit V at hpE
  change 0 ≤ q ∧ q ≤ orderUnit V at hqE
  have hd : orderEffect (p - q) := by
    change 0 ≤ p - q ∧ p - q ≤ orderUnit V
    have hunit : 0 ≤ orderUnit V - (p - q) := by
      rw [show orderUnit V - (p - q) = (orderUnit V - p) + q by abel]
      exact OrderUnitSpace.add_nonneg (OrderUnitSpace.sub_nonneg_of_le hpE.2) hqE.1
    exact ⟨OrderUnitSpace.sub_nonneg_of_le hle, OrderUnitSpace.le_of_sub_nonneg hunit⟩
  have hsum : q + (p - q) = p := by abel
  have hsumE : orderEffect (q + (p - q)) := by rw [hsum]; exact hpE
  have hpd : P.sp p (p - q) = p - q := by
    have h := P.S1 p q (p - q) hpE hqE hd hsumE
    have h' : p = q + P.sp p (p - q) := by
      calc
        p = P.sp p p := hpp.symm
        _ = P.sp p (q + (p - q)) := by rw [hsum]
        _ = P.sp p q + P.sp p (p - q) := h
        _ = q + P.sp p (p - q) := by rw [hpq]
    calc
      P.sp p (p - q) = (q + P.sp p (p - q)) - q := by abel
      _ = p - q := congrArg (fun x => x - q) h'.symm
  have hqd : P.sp q (p - q) = 0 := by
    have h := P.S1 q q (p - q) hqE hqE hd hsumE
    rw [hsum, hqp, hqq] at h
    have h' := congrArg (fun x => x - q) h
    simpa using h'.symm
  have hdq : P.sp (p - q) q = 0 := P.S4 q (p - q) hqE hd hqd
  have hdp : P.sp (p - q) p = p - q := by
    have h := P.S6_sum (p - q) q (p - q) hd hqE hd hsumE
      (by rw [hdq, hqd]) (by rfl)
    calc
      P.sp (p - q) p = P.sp (p - q) (q + (p - q)) := by rw [hsum]
      _ = P.sp (q + (p - q)) (p - q) := h
      _ = P.sp p (p - q) := by rw [hsum]
      _ = p - q := hpd
  have hdd : P.sp (p - q) (p - q) = p - q := by
    have h := P.S1 (p - q) q (p - q) hd hqE hd hsumE
    rw [hsum, hdp, hdq] at h
    simpa using h.symm
  exact ⟨hd, hdd⟩

omit [FiniteDimensional ℝ V] in
/-- Add orthogonal sharps using zero symmetry and compatibility of sums. -/
theorem sharp_order_rules_4 (P : OrderProduct V)
    (p q : V) (hp : sharp P p) (hq : sharp P q)
    (hzero : P.sp p q = 0)
    (hbound : ∀ s a, sharp P s → orderEffect a →
      (a ≤ s ↔ P.sp (orderUnit V - s) a = 0)) :
    sharp P (p + q) := by
  have hunitE : orderEffect (orderUnit V) := OrderUnitSpace.isEffect_unit
  have compEffect (s : V) (hs : orderEffect s) : orderEffect (orderUnit V - s) := by
    change 0 ≤ s ∧ s ≤ orderUnit V at hs
    change 0 ≤ orderUnit V - s ∧ orderUnit V - s ≤ orderUnit V
    constructor
    · exact OrderUnitSpace.sub_nonneg_of_le hs.2
    · apply OrderUnitSpace.le_of_sub_nonneg
      simpa using hs.1
  have compSharp (s : V) (hs : sharp P s) : sharp P (orderUnit V - s) := by
    rcases hs with ⟨hse, hss⟩
    let sc : V := orderUnit V - s
    have hsc : orderEffect sc := by
      dsimp [sc]
      exact compEffect s hse
    have hsumEq : s + sc = orderUnit V := by
      dsimp [sc]
      abel
    have hsum : orderEffect (s + sc) := by
      rw [hsumEq]
      exact hunitE
    have hcompat : P.sp s sc = P.sp sc s := by
      simpa [sc] using P.S6_compl s s hse hse (by rfl)
    have hcompatSum : P.sp s (s + sc) = P.sp (s + sc) s :=
      P.S6_sum s s sc hse hse hsc hsum (by rfl) hcompat
    have hleft : P.sp s (s + sc) = s := by
      rw [hcompatSum, hsumEq]
      exact P.S3 s hse
    have hcross : P.sp s sc = 0 := by
      have hd := P.S1 s s sc hse hse hsc hsum
      rw [hleft, hss] at hd
      have heq : s + 0 = s + P.sp s sc := by simpa using hd.symm
      exact (add_left_cancel heq).symm
    have hcross' : P.sp sc s = 0 := P.S4 s sc hse hsc hcross
    have hcrossEq : P.sp sc s = P.sp s sc := by rw [hcross', hcross]
    have hcompatSc : P.sp sc (s + sc) = P.sp (s + sc) sc :=
      P.S6_sum sc s sc hsc hse hsc hsum hcrossEq (by rfl)
    have hleftSc : P.sp sc (s + sc) = sc := by
      rw [hcompatSc, hsumEq]
      exact P.S3 sc hsc
    have hself : P.sp sc sc = sc := by
      have hd := P.S1 sc s sc hsc hse hsc hsum
      rw [hleftSc, hcross'] at hd
      simpa using hd.symm
    exact ⟨hsc, hself⟩
  have hpcomp : sharp P (orderUnit V - p) := compSharp p hp
  have hqcomp : sharp P (orderUnit V - q) := compSharp q hq
  have hqp : P.sp q p = 0 := P.S4 p q hp.1 hq.1 hzero
  have hple : p ≤ orderUnit V - q := by
    apply (hbound (orderUnit V - q) p hqcomp hp.1).2
    simpa using hqp
  have hqle : q ≤ orderUnit V - p := by
    apply (hbound (orderUnit V - p) q hpcomp hq.1).2
    simpa using hzero
  have hsumEffect : orderEffect (p + q) := by
    change 0 ≤ p + q ∧ p + q ≤ orderUnit V
    constructor
    · exact OrderUnitSpace.add_nonneg hp.1.1 hq.1.1
    · calc
        p + q ≤ (orderUnit V - q) + q := OrderUnitSpace.add_le_add_right' hple q
        _ = orderUnit V := by abel
  have hpqEq : P.sp p q = P.sp q p := by rw [hzero, hqp]
  have hpcompat : P.sp p (p + q) = P.sp (p + q) p :=
    P.S6_sum p p q hp.1 hp.1 hq.1 hsumEffect (by rfl) hpqEq
  have hqcompat : P.sp q (p + q) = P.sp (p + q) q :=
    P.S6_sum q p q hq.1 hp.1 hq.1 hsumEffect hpqEq.symm (by rfl)
  have hpPart : P.sp p (p + q) = p := by
    calc
      P.sp p (p + q) = P.sp p p + P.sp p q := P.S1 p p q hp.1 hp.1 hq.1 hsumEffect
      _ = p := by rw [hp.2, hzero]; simp
  have hqPart : P.sp q (p + q) = q := by
    calc
      P.sp q (p + q) = P.sp q p + P.sp q q := P.S1 q p q hq.1 hp.1 hq.1 hsumEffect
      _ = q := by rw [hqp, hq.2]; simp
  have hpPart' : P.sp (p + q) p = p := by rw [← hpcompat]; exact hpPart
  have hqPart' : P.sp (p + q) q = q := by rw [← hqcompat]; exact hqPart
  have hidem : P.sp (p + q) (p + q) = p + q := by
    calc
      P.sp (p + q) (p + q) = P.sp (p + q) p + P.sp (p + q) q :=
        P.S1 (p + q) p q hsumEffect hp.1 hq.1 hsumEffect
      _ = p + q := by rw [hpPart', hqPart']
  exact ⟨hsumEffect, hidem⟩

/-- Van de Wetering Propositions 3, 9 and 12:
sharp differences, additivity on orthogonal effects, and the equivalence
between being below a sharp and being annihilated by its complement. -/
theorem sharp_order_rules (P : OrderProduct V) (L : LeftMaps P)
    (hunit : ∀ a, orderEffect a → L.map a (orderUnit V) = a) :
    (∀ p a, sharp P p → orderEffect a →
      (a ≤ p ↔ P.sp p a = a ∧ P.sp a p = a) ∧
      (P.sp p a = 0 ↔ a ≤ orderUnit V - p)) ∧
    (∀ p q, sharp P p → sharp P q → q ≤ p → sharp P (p - q)) ∧
    (∀ p q, sharp P p → sharp P q → P.sp p q = 0 → sharp P (p + q)) := by
  have hc := sharp_order_rules_1 P L hunit
  have hb (p a : V) (hp : sharp P p) (ha : orderEffect a) :=
    sharp_order_rules_2 P L hunit p a hp (hc p hp) ha
  refine ⟨?_, ?_, ?_⟩
  · intro p a hp ha
    refine ⟨(hb p a hp ha).1, ?_⟩
    have hz := (hb (orderUnit V - p) a (hc p hp) ha).2
    rw [show orderUnit V - (orderUnit V - p) = p by abel] at hz
    exact hz.symm
  · intro p q hp hq hle
    obtain ⟨hpq, hqp⟩ := (hb p q hp hq.1).1.mp hle
    exact sharp_order_rules_3 P p q hp hq hle hpq hqp
  · intro p q hp hq hz
    exact sharp_order_rules_4 P p q hp hq hz
      (fun s a hs ha => (hb s a hs ha).2)

/-- Van de Wetering Proposition 15. Split a
nonminimal sharp into a proper nonzero sharp and its sharp difference.
A refined family stays orthogonal by monotonicity, and is linearly
independent by testing with its left maps. Induct on the remaining dimension. -/
theorem refine_sharp_frame (P : OrderProduct V) (L : LeftMaps P)
    (hdiff : ∀ p q, sharp P p → sharp P q → q ≤ p → sharp P (p - q))
    (hzero : ∀ p a, sharp P p → orderEffect a → (P.sp p a = 0 ↔ a ≤ orderUnit V - p))
    {n : ℕ} {p : Fin n → V} {u : V} (hframe : SharpFrame P p u) (c : Fin n → ℝ) :
    ∃ (m : ℕ) (q : Fin m → V) (d : Fin m → ℝ),
      SharpFrame P q u ∧ (∀ i, atomicSharp P (q i)) ∧
      (∑ i, c i • p i) = ∑ i, d i • q i := by
  classical
  have hsize {k : ℕ} {r : Fin k → V} (hr : SharpFrame P r u) :
      k ≤ Module.finrank ℝ V := by
    have hli : LinearIndependent ℝ r := by
      apply Fintype.linearIndependent_iff.mpr
      intro w hw j
      have hdiag (l : Fin k) : L.map (r j) (r l) = if l = j then r j else 0 := by
        rw [L.on_effects _ _ (hr.members j).1.1 (hr.members l).1.1]
        split_ifs with h
        · subst l
          exact (hr.members j).1.2
        · exact hr.orthogonal j l (Ne.symm h)
      have hj := congrArg (fun v => L.map (r j) v) hw
      simp only [map_sum, map_smul, hdiag, smul_ite_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, map_zero] at hj
      exact (smul_eq_zero.mp hj).resolve_right (hr.members j).2
    simpa only [Fintype.card_fin] using hli.fintype_card_le_finrank
  -- Choose a longest sharp frame representing the prescribed weighted sum.
  let feasible (k : ℕ) : Prop := ∃ (r : Fin k → V) (e : Fin k → ℝ),
    SharpFrame P r u ∧ (∑ i, c i • p i) = ∑ i, e i • r i
  let k := Nat.findGreatest feasible (Module.finrank ℝ V)
  have hk : feasible k := Nat.findGreatest_spec (hsize hframe) ⟨p, c, hframe, rfl⟩
  obtain ⟨r, e, hr, he⟩ := hk
  refine ⟨k, r, e, hr, ?_, he⟩
  intro i
  refine ⟨(hr.members i).1.1, (hr.members i).1.2, (hr.members i).2, ?_⟩
  intro a ha hea hle
  by_contra hbad
  have has : sharp P a := ⟨ha, hea⟩
  let b := r i - a
  have hbs : sharp P b := hdiff (r i) a (hr.members i).1 has hle
  have hb0 : b ≠ 0 := fun h => hbad (Or.inr (sub_eq_zero.mp h).symm)
  have hba : b + a = r i := sub_add_cancel _ _
  have hbl : b ≤ r i := OrderUnitSpace.le_of_sub_nonneg (by
    simpa only [b, sub_sub_cancel] using (ha.1 : 0 ≤ a))
  have hshift {x y z : V} : x ≤ y - z ↔ x + z ≤ y := by
    constructor
    · intro h
      simpa only [sub_add_cancel] using OrderUnitSpace.add_le_add_right' h z
    · intro h
      simpa only [← sub_eq_add_neg, add_sub_cancel_right] using
        OrderUnitSpace.add_le_add_right' h (-z)
  have hpair {x y : V} (hx : sharp P x) (hy : sharp P y) :
      P.sp x y = 0 ↔ x + y ≤ orderUnit V := by
    rw [hzero x y hx hy.1, hshift, add_comm y x]
  have horth {j l : Fin k} (h : j ≠ l) : r j + r l ≤ orderUnit V :=
    (hpair (hr.members j).1 (hr.members l).1).mp (hr.orthogonal j l h)
  have haddmono {x x' y y' : V} (hx : x ≤ x') (hy : y ≤ y') : x + y ≤ x' + y' :=
    (OrderUnitSpace.add_le_add_right' hx y).trans (OrderUnitSpace.add_le_add_left _ _ hy x')
  let tail : Fin k → V := Function.update r i a
  have htail (j : Fin k) : sharp P (tail j) ∧ tail j ≠ 0 ∧ tail j ≤ r j := by
    by_cases h : j = i
    · subst j
      simpa only [tail, Function.update_self] using
        And.intro has (And.intro (fun h => hbad (Or.inl h)) hle)
    · simpa only [tail, Function.update_of_ne h] using
        And.intro (hr.members j).1 (And.intro (hr.members j).2 (le_refl (r j)))
  have hhead (j : Fin k) : b + tail j ≤ orderUnit V := by
    by_cases h : j = i
    · subst j
      simpa only [tail, Function.update_self, hba] using (hr.members i).1.1.2
    · exact (haddmono hbl (htail j).2.2).trans (horth (Ne.symm h))
  -- Replacing r i by a and b preserves any weighted sum if both inherit its weight.
  have hsum (w : Fin k → ℝ) : w i • b + ∑ j, w j • tail j = ∑ j, w j • r j := by
    have hrest : (∑ j ∈ Finset.univ.erase i, w j • tail j) =
        ∑ j ∈ Finset.univ.erase i, w j • r j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [tail, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [← Finset.sum_erase_add Finset.univ (fun j => w j • tail j) (Finset.mem_univ i),
      ← Finset.sum_erase_add Finset.univ (fun j => w j • r j) (Finset.mem_univ i), hrest]
    simp only [tail, Function.update_self]
    rw [add_left_comm, ← smul_add, hba]
  let s : Fin (k + 1) → V := Fin.cons b tail
  have hf : SharpFrame P s u := by
    constructor
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa only [s, Fin.cons_zero] using And.intro hbs hb0
      · simpa only [s, Fin.cons_succ] using And.intro (htail j).1 (htail j).2.1
    · intro j l
      refine Fin.cases ?_ (fun j => ?_) j
      · refine Fin.cases ?_ (fun l => ?_) l
        · exact fun h => (h rfl).elim
        · intro _
          simpa only [s, Fin.cons_zero, Fin.cons_succ] using (hpair hbs (htail l).1).mpr (hhead l)
      · refine Fin.cases ?_ (fun l => ?_) l
        · intro _
          simpa only [s, Fin.cons_zero, Fin.cons_succ] using
            (hpair (htail j).1 hbs).mpr (by simpa only [add_comm (tail j) b] using hhead j)
        · intro hjl
          have h : j ≠ l := fun h => hjl (congrArg Fin.succ h)
          simpa only [s, Fin.cons_succ] using
            (hpair (htail j).1 (htail l).1).mpr
              ((haddmono (htail j).2.2 (htail l).2.2).trans (horth h))
    · have ht := hsum (fun _ => (1 : ℝ))
      simp only [one_smul] at ht
      simpa only [s, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] using ht.trans hr.total
  let f : Fin (k + 1) → ℝ := Fin.cons (e i) e
  have hfeas : feasible (k + 1) := by
    refine ⟨s, f, hf, he.trans ?_⟩
    simpa only [s, f, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] using (hsum e).symm
  exact Nat.not_succ_le_self k (Nat.le_findGreatest (hsize hf) hfeas)

omit [FiniteDimensional ℝ V] in
/-- The left map of a frame member extracts its coefficient. -/
theorem atomic_frame_coefficients_1 (P : OrderProduct V) (L : LeftMaps P)
    {n : ℕ} {p : Fin n → V} (c : Fin n → ℝ) (hframe : SharpFrame P p (orderUnit V)) (i : Fin n) :
    L.map (p i) (∑ j, c j • p j) = c i • p i := by
  have heff (k : Fin n) : orderEffect (p k) := (hframe.members k).1.1
  have hmap (j : Fin n) : L.map (p i) (p j) = if j = i then p i else 0 := by
    rw [L.on_effects (p i) (p j) (heff i) (heff j)]
    by_cases h : j = i
    · subst j
      simpa using (hframe.members i).1.2
    · simpa [h] using hframe.orthogonal i j (fun hij => h hij.symm)
  calc
    L.map (p i) (∑ j, c j • p j) = ∑ j, c j • L.map (p i) (p j) := by simp
    _ = ∑ j, if j = i then c j • p i else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hmap j]
      by_cases h : j = i
      · subst j
        simp
      · simp [h]
    _ = c i • p i := by simp

omit [FiniteDimensional ℝ V] in
/-- Test nonnegativity by positive coordinate projections on nonzero positive frame members. -/
theorem atomic_frame_coefficients_2 (P : OrderProduct V) (L : LeftMaps P)
    {n : ℕ} {p : Fin n → V} (hframe : SharpFrame P p (orderUnit V))
    (hread : ∀ (d : Fin n → ℝ) (i : Fin n), L.map (p i) (∑ j, d j • p j) = d i • p i)
    (c : Fin n → ℝ) :
    0 ≤ (∑ i, c i • p i) ↔ ∀ i, 0 ≤ c i := by
  constructor
  · intro hx i
    obtain ⟨⟨hpi, _⟩, hpi0⟩ := hframe.members i
    have hpi_nonneg : 0 ≤ p i := hpi.1
    have hcoeff : 0 ≤ c i • p i := by
      simpa only [hread c i] using
        L.positive (p i) (∑ j, c j • p j) hpi hx
    by_contra hci
    have hci' : c i < 0 := lt_of_not_ge hci
    have hcoeff_le : c i • p i ≤ 0 := by
      simpa using OrderUnitSpace.smul_le_smul_of_le_of_nonneg hci'.le hpi_nonneg
    have hzero : c i • p i = 0 := le_antisymm hcoeff_le hcoeff
    rcases (smul_eq_zero.mp hzero) with h | h
    · exact hci (by rw [h])
    · exact hpi0 h
  · intro hc
    classical
    have hterm (i : Fin n) : 0 ≤ c i • p i := by
      obtain ⟨⟨hpi, _⟩, _⟩ := hframe.members i
      exact OrderUnitSpace.smul_nonneg' (hc i) hpi.1
    have hsum (s : Finset (Fin n)) : 0 ≤ ∑ i ∈ s, c i • p i := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact OrderUnitSpace.add_nonneg (hterm a) ih
    simpa using hsum Finset.univ

omit [FiniteDimensional ℝ V] in
/-- Strict positivity reduces to positivity of the shifted coefficients and a common finite
lower bound. -/
theorem atomic_frame_coefficients_3 {n : ℕ} (p : Fin n → V) (c : Fin n → ℝ)
    (hunit : (∑ i, p i) = orderUnit V)
    (hnonneg : ∀ d : Fin n → ℝ, 0 ≤ (∑ i, d i • p i) ↔ ∀ i, 0 ≤ d i) :
    strictlyPositive (∑ i, c i • p i) ↔ ∀ i, 0 < c i := by
  have hsum_formula (ε : ℝ) :
      (∑ j, (c j - ε) • p j) = (∑ j, c j • p j) - ε • orderUnit V := by
    calc
      (∑ j, (c j - ε) • p j) = ∑ j, (c j • p j - ε • p j) := by simp [sub_smul]
      _ = (∑ j, c j • p j) - ∑ j, ε • p j := by simp only [Finset.sum_sub_distrib]
      _ = (∑ j, c j • p j) - ε • (∑ j, p j) := by rw [← Finset.smul_sum]
      _ = (∑ j, c j • p j) - ε • orderUnit V := by rw [hunit]
  constructor
  · rintro ⟨ε, hε, hle⟩ i
    have hsum := hsum_formula ε
    have hdiff : 0 ≤ ∑ j, (c j - ε) • p j := by
      rw [hsum]
      exact OrderUnitSpace.sub_nonneg_of_le hle
    have hcoef := (hnonneg (fun j => c j - ε)).mp hdiff i
    linarith
  · intro hc
    by_cases hn : n = 0
    · subst n
      have hu : orderUnit V = 0 := by simpa using hunit.symm
      refine ⟨1, by norm_num, ?_⟩
      rw [hu]
      simp
    · have hnonempty : (Finset.univ : Finset (Fin n)).Nonempty := by
        refine ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
      let s : Finset ℝ := Finset.univ.image c
      have hs : s.Nonempty := by
        rcases hnonempty with ⟨i, hi⟩
        exact ⟨c i, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩
      let ε : ℝ := s.min' hs
      have hεpos : 0 < ε := by
        dsimp [ε]
        have hm : s.min' hs ∈ s := Finset.min'_mem s hs
        rcases Finset.mem_image.mp hm with ⟨i, hi, heq⟩
        rw [← heq]
        exact hc i
      have hεle (i : Fin n) : ε ≤ c i := by
        dsimp [ε]
        exact Finset.min'_le s (c i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      have hsum := hsum_formula ε
      have hdiff : 0 ≤ ∑ j, (c j - ε) • p j :=
        (hnonneg (fun j => c j - ε)).mpr (fun i => sub_nonneg.mpr (hεle i))
      refine ⟨ε, hεpos, ?_⟩
      have hdiff' : 0 ≤ (∑ j, c j • p j) - ε • orderUnit V := by rw [← hsum]; exact hdiff
      exact OrderUnitSpace.le_of_sub_nonneg hdiff'

/-- Apply each positive left map to the spectral
sum to read its coefficient, and to x − ε1 to read a lower bound. For the
reverse strict inequality take a common positive lower bound over the
finite frame, using any positive number for the empty frame. -/
theorem atomic_frame_coefficients (P : OrderProduct V) (L : LeftMaps P)
    {n : ℕ} {p : Fin n → V} (c : Fin n → ℝ) (hframe : SharpFrame P p (orderUnit V))
    (hatoms : ∀ i, atomicSharp P (p i)) :
    atomicResolution P (∑ i, c i • p i) := by
  have hread := fun d i => atomic_frame_coefficients_1 P L d hframe i
  have hnonneg := atomic_frame_coefficients_2 P L hframe hread
  exact ⟨n, p, c, hatoms, hframe.orthogonal, hframe.total, rfl,
    hnonneg c, atomic_frame_coefficients_3 p c hframe.total hnonneg⟩

/-- Van de Wetering Corollaries 7 and 16. Obtain
sharp frames from the cyclic algebra and refine each into atoms. -/
theorem sharp_spectral_resolution (P : OrderProduct V)
    (harch : ArchimedeanCone V) (_hnorm : OrderNorm V)
    (hext : ∀ a, orderEffect a → ∃ f : V →ₗ[ℝ] V,
      (∀ b, orderEffect b → f b = P.sp a b) ∧ (∀ b, 0 ≤ b → 0 ≤ f b)) :
    ∀ x : V, atomicResolution P x := by
  obtain ⟨L, hunit, hright, hscale⟩ := left_maps_unit_and_scaling P hext
  have heffect (a : V) (ha : orderEffect a) :
      ∃ (n : ℕ) (p : Fin n → V) (c : Fin n → ℝ),
        SharpFrame P p (orderUnit V) ∧ a = ∑ i, c i • p i := by
    let T := L.map a
    have hT : CyclicProduct P a T := cyclic_product_from_compatibility P L hunit hright a ha
      (fun b hb hab f hf => effects_in_power_span_compatible P L hright hscale a b ha hb hab f hf)
    obtain ⟨m, hm, hker⟩ := cyclic_annihilator T
    have hsq (f : ℝ[X]) : 0 ≤ Polynomial.aeval T (f ^ 2) (orderUnit V) :=
      nonnegative_cyclic_evaluation P hT harch
        (fun f ε hε => bernstein_coefficients_approximate f ε hε bernstein_monomial_expansion
          bernstein_monomial_coefficients_tendsto) _
        (by intro t _; rw [Polynomial.eval_pow]; positivity)
    have hf := cyclic_annihilator_squarefree T m hm hker harch hsq
    exact sharp_frame_of_split_annihilator P hT m hm hf
      (cyclic_annihilator_splits T m hm hf hker hsq) hker hsq
  obtain ⟨horder, hdiff, _⟩ := sharp_order_rules P L hright
  intro x
  obtain ⟨n, p, c, hp, hxp⟩ := extend_sharp_frame_from_effects P heffect x
  obtain ⟨m, q, d, hq, hatoms, hsum⟩ :=
    refine_sharp_frame P L hdiff (fun p a hp ha => (horder p a hp ha).2) hp c
  rw [hxp, hsum]
  exact atomic_frame_coefficients P L d hq hatoms

/-- Van de Wetering Proposition 8.
Take reciprocal coefficients in a strictly positive spectrum. Rescale
to effects and use S5 to obtain inverse positive left operators. -/
theorem spectral_homogeneity (P : OrderProduct V)
    (hext : ∀ a, orderEffect a → ∃ f : V →ₗ[ℝ] V,
      (∀ b, orderEffect b → f b = P.sp a b) ∧ (∀ b, 0 ≤ b → 0 ≤ f b))
    (hresolution : ∀ x : V, atomicResolution P x) : homogeneous V := by
  classical
  choose! L hL hpos using hext
  have hzero (a : V) (ha : orderEffect a) : P.sp a 0 = P.sp 0 a := by
    have hz := (hL a ha 0 OrderUnitSpace.isEffect_zero).symm.trans (map_zero (L a))
    exact hz.trans (P.S4 a 0 ha OrderUnitSpace.isEffect_zero hz).symm
  have hunit (a : V) (ha : orderEffect a) : L a (orderUnit V) = a := by
    rw [hL a ha _ OrderUnitSpace.isEffect_unit]
    simpa only [sub_zero, P.S3 a ha] using
      P.S6_compl a 0 ha OrderUnitSpace.isEffect_zero (hzero a ha)
  have hsmul (p : V) (hp : orderEffect p) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      orderEffect (t • p) := by
    refine ⟨OrderUnitSpace.smul_nonneg' ht.1 hp.1, ?_⟩
    have h := OrderUnitSpace.smul_le_smul_of_le_of_nonneg ht.2 hp.1
    exact (by simpa only [one_smul] using h : t • p ≤ p).trans hp.2
  -- A multiple of a sharp effect is annihilated by its complement in both orders.
  have hpart (p : V) (hp : sharp P p) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      P.sp (t • p) p = t • p := by
    have hk : orderEffect (orderUnit V - p) :=
      ⟨OrderUnitSpace.sub_nonneg_of_le hp.1.2,
        OrderUnitSpace.le_of_sub_nonneg (by simpa only [sub_sub_cancel] using hp.1.1)⟩
    have htp := hsmul p hp.1 t ht
    have hz : P.sp p (orderUnit V - p) = 0 := by
      rw [← hL p hp.1 _ hk, map_sub, hunit p hp.1, hL p hp.1 p hp.1, hp.2, sub_self]
    have hz' : P.sp (orderUnit V - p) (t • p) = 0 := by
      rw [← hL _ hk _ htp, map_smul, hL _ hk p hp.1, P.S4 _ _ hp.1 hk hz, smul_zero]
    have he : L (t • p) (orderUnit V) - L (t • p) p = 0 := by
      rw [← map_sub, hL _ htp _ hk, P.S4 _ _ hk htp hz']
    rw [← hL _ htp p hp.1, ← sub_eq_zero.mp he, hunit _ htp]
  -- Effect-valued diagonal sums act on the frame by their coefficients.
  have hdiag {n : ℕ} (p : Fin n → V) (hp : ∀ i, sharp P (p i))
      (ho : ∀ i j, i ≠ j → P.sp (p i) (p j) = 0) (hu : (∑ i, p i) = orderUnit V)
      (c : Fin n → ℝ) (hc : ∀ i, c i ∈ Set.Icc (0 : ℝ) 1) :
      orderEffect (∑ i, c i • p i) ∧ ∀ i, L (∑ j, c j • p j) (p i) = c i • p i := by
    have : IsOrderedAddMonoid V :=
      { add_le_add_left := fun _ _ h c => OrderUnitSpace.add_le_add_right' h c }
    have he (s : Finset (Fin n)) : orderEffect (∑ i ∈ s, c i • p i) := by
      refine ⟨Finset.sum_nonneg (fun i _ => (hsmul _ (hp i).1 _ (hc i)).1), ?_⟩
      change (∑ i ∈ s, c i • p i) ≤ orderUnit V
      rw [← hu]
      calc
        (∑ i ∈ s, c i • p i) ≤ ∑ i ∈ s, p i := Finset.sum_le_sum fun i _ => by
          simpa only [one_smul] using
            OrderUnitSpace.smul_le_smul_of_le_of_nonneg (hc i).2 (hp i).1.1
        _ ≤ ∑ i, p i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
          (fun i _ _ => (hp i).1.1)
    have hpair (i j : Fin n) : P.sp (p i) (c j • p j) = P.sp (c j • p j) (p i) := by
      have hj := hsmul _ (hp j).1 _ (hc j)
      have hval : P.sp (p i) (c j • p j) = c j • P.sp (p i) (p j) := by
        rw [← hL _ (hp i).1 _ hj, map_smul, hL _ (hp i).1 _ (hp j).1]
      by_cases hij : i = j
      · subst j
        rw [hval, (hp i).2, hpart _ (hp i) _ (hc i)]
      · have hz : P.sp (p i) (c j • p j) = 0 := by rw [hval, ho i j hij, smul_zero]
        exact hz.trans (P.S4 _ _ (hp i).1 hj hz).symm
    have hcomm (i : Fin n) (s : Finset (Fin n)) :
        P.sp (p i) (∑ j ∈ s, c j • p j) = P.sp (∑ j ∈ s, c j • p j) (p i) := by
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using hzero (p i) (hp i).1
      | @insert j s hjs ih =>
        have hh := he (insert j s)
        rw [Finset.sum_insert hjs] at hh ⊢
        exact P.S6_sum _ _ _ (hp i).1 (hsmul _ (hp j).1 _ (hc j)) (he s) hh (hpair i j) ih
    refine ⟨he _, fun i => ?_⟩
    rw [hL _ (he _) _ (hp i).1, ← hcomm i _, ← hL _ (hp i).1 _ (he _), map_sum,
      Finset.sum_eq_single i]
    · rw [map_smul, hL _ (hp i).1 _ (hp i).1, (hp i).2]
    · intro j _ hji
      rw [map_smul, hL _ (hp i).1 _ (hp j).1, ho i j hji.symm, smul_zero]
    · simp
  -- A scalar multiple of the unit acts as that scalar on any spectral frame.
  have hscalar (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (y : V) :
      L (t • orderUnit V) y = t • y := by
    obtain ⟨m, q, d, hq, ho, hqsum, hy, _, _⟩ := hresolution y
    have hh := (hdiag q (fun i => ⟨(hq i).1, (hq i).2.1⟩) ho hqsum
      (fun _ => t) (fun _ => ht)).2
    rw [← Finset.smul_sum, hqsum] at hh
    rw [hy, map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, hh, smul_comm (d i) t]
  -- Normalize the spectrum and its reciprocal to effects.
  intro x hxpos
  obtain ⟨n, p, c, hp, ho, hu, hx, _, hc⟩ := hresolution x
  have hcpos := hc.mp hxpos
  have hbound (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) :
      ∃ r : ℝ, 1 ≤ r ∧ ∀ i, d i / r ∈ Set.Icc (0 : ℝ) 1 := by
    have hr : 1 ≤ 1 + ∑ i, d i := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hd i)
    have hrpos := zero_lt_one.trans_le hr
    refine ⟨_, hr, fun i => ⟨div_nonneg (hd i) hrpos.le, (div_le_one hrpos).mpr ?_⟩⟩
    exact (Finset.single_le_sum (fun j _ => hd j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  obtain ⟨r, hr₁, hα⟩ := hbound c (fun i => (hcpos i).le)
  obtain ⟨s, hs₁, hβ⟩ := hbound (fun i => (c i)⁻¹) (fun i => inv_nonneg.mpr (hcpos i).le)
  have hr := zero_lt_one.trans_le hr₁
  have hs := zero_lt_one.trans_le hs₁
  let α (i : Fin n) := c i / r
  let β (i : Fin n) := (c i)⁻¹ / s
  let a := ∑ i, α i • p i
  let b := ∑ i, β i • p i
  have hp' (i : Fin n) : sharp P (p i) := ⟨(hp i).1, (hp i).2.1⟩
  obtain ⟨ha, hLa⟩ : orderEffect a ∧ ∀ i, L a (p i) = α i • p i := hdiag p hp' ho hu α hα
  obtain ⟨hb, hLb⟩ : orderEffect b ∧ ∀ i, L b (p i) = β i • p i := hdiag p hp' ho hu β hβ
  have hβα (i : Fin n) : β i * α i = (r * s)⁻¹ := by
    dsimp only [α, β]
    rw [div_mul_div_comm, inv_mul_cancel₀ (hcpos i).ne', mul_comm s r, one_div]
  have hαβ (i : Fin n) : α i * β i = (r * s)⁻¹ := (mul_comm _ _).trans (hβα i)
  have hab : P.sp a b = (r * s)⁻¹ • orderUnit V := by
    rw [← hL a ha b hb]
    change L a (∑ i, β i • p i) = _
    simp only [map_sum, map_smul, hLa, smul_smul, hβα, ← Finset.smul_sum, hu]
  have hba : P.sp b a = (r * s)⁻¹ • orderUnit V := by
    rw [← hL b hb a ha]
    change L b (∑ i, α i • p i) = _
    simp only [map_sum, map_smul, hLb, smul_smul, hαβ, ← Finset.smul_sum, hu]
  have ht : (r * s)⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨inv_nonneg.mpr (mul_nonneg hr.le hs.le), inv_le_one_of_one_le₀
      (one_le_mul_of_one_le_of_one_le hr₁ hs₁)⟩
  -- Associativity gives a right inverse, which is also a left inverse in finite dimension.
  have hcompose : (L a).comp (L b) = (r * s)⁻¹ • LinearMap.id := by
    apply OrderUnitSpace.linearMap_eq_of_eq_on_effects
    intro z hz
    change L a (L b z) = (r * s)⁻¹ • z
    rw [hL b hb z hz, hL a ha _ (P.closed b z hb hz), P.S5 a b z ha hb hz (hab.trans hba.symm),
      ← hL _ (P.closed a b ha hb) z hz, hab]
    exact hscalar _ ht z
  have hinv₁ : (r • L a).comp (s • L b) = LinearMap.id := by
    rw [LinearMap.smul_comp, LinearMap.comp_smul, hcompose, smul_smul,
      smul_smul, mul_inv_cancel₀ (mul_ne_zero hr.ne' hs.ne'), one_smul]
  have hright : Function.RightInverse (⇑(s • L b)) (⇑(r • L a)) := LinearMap.ext_iff.mp hinv₁
  have hinj := (LinearMap.injective_iff_surjective (f := r • L a)).mpr hright.surjective
  have hinv₂ : (s • L b).comp (r • L a) = LinearMap.id :=
    LinearMap.ext (hright.leftInverse_of_injective hinj)
  let g : V ≃ₗ[ℝ] V := LinearEquiv.ofLinearMap (r • L a) (s • L b) hinv₁ hinv₂
  refine ⟨g, ?_, fun y => ⟨?_, ?_⟩⟩
  · change r • L a (orderUnit V) = x
    rw [hunit a ha, hx]
    simp only [a, α, Finset.smul_sum, smul_smul, mul_div_cancel₀ _ hr.ne']
  · intro hy
    have h := OrderUnitSpace.smul_nonneg' hs.le (hpos b hb (g y) hy)
    change 0 ≤ g.symm (g y) at h
    simpa only [g.symm_apply_apply] using h
  · intro hy
    exact OrderUnitSpace.smul_nonneg' hr.le (hpos a ha y hy)

end TwoCopies.Selectors.Reconstruction
