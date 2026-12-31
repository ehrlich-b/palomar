module

public import SequentialRules.PhysicsDefinitions

@[expose] public section


noncomputable section
open scoped BigOperators
open EuclideanJordan
namespace SequentialRules.Split.Helpers.Core

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

theorem luders_compatible_iff_peirce (a b : J) (hb : IsEffect b)
    (h : inner ℝ (a * a) b = inner ℝ a (Q (sqrt b) a)) :
    Commute (jmulₗ J a) (jmulₗ J b) := by
  classical
  let R := resolve b
  let F := R.frame
  let lam := R.eigenvalue
  have hb' : b = ∑ i, lam i • F.p i := R.equation
  have hnonneg (i : Fin R.n) : 0 ≤ lam i := by
    have hs : IsSoS (jmulₗ J) b := by
      obtain ⟨x, hx⟩ := hb.1
      rw [isSoS_iff_exists_sq jmulₗ_comm jmulₗ_jordan jmulₗ_formallyReal
        jmulₗ_inner_assoc (1 : J) jmulₗ_one_mul]
      exact ⟨x, hx.symm⟩
    exact nonneg_coeff_of_isSoS jmulₗ_comm jmulₗ_jordan jmulₗ_inner_assoc
      F.orthIdem.idem F.orthIdem.orth hb' hs (F.p_ne_zero i)
  let s := Finset.univ.image lam
  let fiber (t : ℝ) := Finset.univ.filter (fun i => lam i = t)
  let p (t : ℝ) : J := ∑ i ∈ fiber t, F.p i
  have hgroup (f : ℝ → ℝ) : ∑ t ∈ s, f t • p t = ∑ i, f (lam i) • F.p i := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := s)
      (fun i hi => Finset.mem_image_of_mem lam hi) (fun i => f (lam i) • F.p i)]
    apply Finset.sum_congr rfl
    intro t ht
    dsimp only [p, fiber]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
  have hposval (t : ℝ) (ht : t ∈ s) : 0 ≤ t := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact hnonneg i
  have hpsum : ∑ t ∈ s, p t = 1 := by
    simpa only [one_smul, F.complete] using hgroup (fun _ => 1)
  have hpa (t : ℝ) (i : Fin R.n) : p t * F.p i = if lam i = t then F.p i else 0 := by
    unfold p
    rw [Finset.sum_mul]
    by_cases hi : lam i = t
    · rw [if_pos hi, Finset.sum_eq_single_of_mem i
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩), F.orthIdem.idem i]
      exact fun j _ hji => F.orthIdem.orth j i hji
    · rw [if_neg hi]
      apply Finset.sum_eq_zero
      intro j hj
      exact F.orthIdem.orth j i (fun e => hi (e ▸ (Finset.mem_filter.mp hj).2))
  have hpp (t u : ℝ) : p t * p u = if t = u then p u else 0 := by
    calc
      _ = ∑ i ∈ fiber u, p t * F.p i := Finset.mul_sum ..
      _ = ∑ i ∈ fiber u, if t = u then F.p i else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hpa, (Finset.mem_filter.mp hi).2]
        by_cases e : t = u
        · simp [e]
        · simp [e, Ne.symm e]
      _ = _ := by split <;> simp [p, *]
  have hpid (t : ℝ) : p t * p t = p t := by simp [hpp]
  have haux {q x : J} (hq : q * q = q) (hx : q * x = 0 ∨ q * x = x) (y : J) :
      q * (x * y) = x * (q * y) := by
    have he := two_nsmul_lie_lmul_lmul_add_add_eq_zero q q x
    have hv := DFunLike.congr_fun he y
    simp only [Ring.lie_def] at hv
    change (2 : ℕ) •
      (q * ((q * x) * y) - (q * x) * (q * y) +
       (q * ((x * q) * y) - (x * q) * (q * y)) +
       (x * ((q * q) * y) - (q * q) * (x * y))) = (0 : J) at hv
    rw [mul_comm x q, hq] at hv
    have hv' : q * ((q * x) * y) - (q * x) * (q * y) +
       (q * ((q * x) * y) - (q * x) * (q * y)) + (x * (q * y) - q * (x * y)) = 0 := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, smul_eq_zero] at hv
      exact hv.resolve_left two_ne_zero
    rcases hx with hx | hx
    · simp only [hx, zero_mul, mul_zero, sub_self, zero_add, sub_eq_zero] at hv'
      exact hv'.symm
    · rw [hx] at hv'
      apply sub_eq_zero.mp
      calc
        _ = _ := by abel
        _ = 0 := hv'
  let c := sqrt b
  have hc : c = ∑ t ∈ s, Real.sqrt t • p t := (hgroup Real.sqrt).symm
  have hbgroup : b = ∑ t ∈ s, t • p t := hb'.trans (hgroup id).symm
  have hcp (t : ℝ) (ht : t ∈ s) : c * p t = Real.sqrt t • p t := by
    rw [hc, Finset.sum_mul, Finset.sum_eq_single_of_mem t ht]
    · rw [smul_mul_assoc, hpid]
    · intro u hu hut
      rw [smul_mul_assoc, hpp, if_neg hut, smul_zero]
  have hcc : c * c = b := by
    calc
      c * c = c * (∑ t ∈ s, Real.sqrt t • p t) := congrArg (fun z => c * z) hc
      _ = ∑ t ∈ s, t • p t := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t ht
        rw [mul_smul_comm, hcp t ht, smul_smul, Real.mul_self_sqrt (hposval t ht)]
      _ = b := hbgroup.symm
  have hsym (q x y : J) : inner ℝ (q * x) y = inner ℝ x (q * y) := by
    exact EuclideanJordanAlgebra.inner_assoc q x y
  have hpos {q : J} (hq : q * q = q) (x : J) : 0 ≤ inner ℝ x (q * x) := by
    rw [← real_inner_comm x (q * x)]
    exact inner_mul_self_nonneg_of_idem jmulₗ_comm jmulₗ_jordan jmulₗ_inner_assoc hq x
  have hker {q x : J} (hq : q * q = q) (hx : inner ℝ x (q * x) = 0) : q * x = 0 := by
    suffices hu : inner ℝ (q * x) (q * x) = 0 from inner_self_eq_zero.mp hu
    have hcross : inner ℝ x (q * (q * x)) = inner ℝ (q * x) (q * x) := (hsym q x _).symm
    have hd := discrim_le_zero (a := inner ℝ (q * x) (q * (q * x)))
      (b := 2 * inner ℝ (q * x) (q * x)) (c := 0) fun r => by
        have hn := hpos hq (x + r • (q * x))
        simp only [mul_add, mul_smul_comm, inner_add_left, inner_add_right,
          real_inner_smul_left, real_inner_smul_right, hcross, hx] at hn
        nlinarith only [hn]
    simp only [discrim, mul_zero, sub_zero, sq_nonpos_iff, mul_eq_zero,
      two_ne_zero, false_or] at hd
    exact hd
  let w := c * a
  have hgap : inner ℝ a (b * a) = inner ℝ w w := by
    change inner ℝ (a * a) b = inner ℝ a (Q c a) at h
    rw [EuclideanJordanAlgebra.inner_assoc, mul_comm a b, Q, hcc, inner_sub_right,
      real_inner_smul_right, ← hsym c a (c * a)] at h
    change inner ℝ a (b * a) = inner ℝ (c * a) (c * a)
    linarith only [h]
  let v (t : ℝ) := Real.sqrt t • a - w
  have hterm (t : ℝ) (ht : t ∈ s) :
      inner ℝ (v t) (p t * v t) = inner ℝ a ((t • p t) * a) -
        2 * inner ℝ a ((Real.sqrt t • p t) * w) + inner ℝ w (p t * w) := by
    have hcross : inner ℝ w (p t * a) = inner ℝ a (p t * w) :=
      (real_inner_comm (p t * a) w).trans (hsym (p t) a w)
    dsimp only [v]
    simp only [mul_sub, mul_smul_comm, smul_mul_assoc, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, hcross]
    calc
      _ = Real.sqrt t * Real.sqrt t * inner ℝ a (p t * a) -
        2 * (Real.sqrt t * inner ℝ a (p t * w)) + inner ℝ w (p t * w) := by ring
      _ = _ := by rw [Real.mul_self_sqrt (hposval t ht)]
  have hcollect (f : ℝ → ℝ) (x y : J) :
      (∑ t ∈ s, inner ℝ x ((f t • p t) * y)) = inner ℝ x ((∑ t ∈ s, f t • p t) * y) := by
    rw [Finset.sum_mul, inner_sum]
  have hsum : ∑ t ∈ s, inner ℝ (v t) (p t * v t) = 0 := by
    calc
      _ = ∑ t ∈ s, (inner ℝ a ((t • p t) * a) -
        2 * inner ℝ a ((Real.sqrt t • p t) * w) + inner ℝ w (p t * w)) :=
        Finset.sum_congr rfl hterm
      _ = inner ℝ a (b * a) - 2 * inner ℝ a (c * w) + inner ℝ w w := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          hcollect (fun t => t) a a, hcollect Real.sqrt a w, ← inner_sum, ← Finset.sum_mul,
          ← hbgroup, ← hc, hpsum, EuclideanJordanAlgebra.one_mul]
      _ = 0 := by
        have hw : inner ℝ a (c * w) = inner ℝ w w := (hsym c a w).symm
        rw [hgap, hw]
        ring
  have hrel (t : ℝ) (ht : t ∈ s) : p t * w = Real.sqrt t • (p t * a) := by
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun t _ => hpos (hpid t) (v t))).mp hsum t ht
    have hk := hker (hpid t) hz
    dsimp only [v] at hk
    rw [mul_sub, mul_smul_comm, sub_eq_zero] at hk
    exact hk.symm
  have hswap (i j : ℝ) (x : J) : p i * (p j * x) = p j * (p i * x) := by
    by_cases hij : i = j
    · rw [hij]
    · exact haux (hpid i) (Or.inl (by rw [hpp, if_neg hij])) x
  have hoff (i j : ℝ) (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
      p i * (p j * a) = 0 := by
    have hne : Real.sqrt i ≠ Real.sqrt j := by
      intro he
      apply hij
      simpa only [Real.mul_self_sqrt (hposval i hi), Real.mul_self_sqrt (hposval j hj)] using
        congrArg (fun r : ℝ => r * r) he
    have hz : (Real.sqrt i - Real.sqrt j) • (p i * (p j * a)) = 0 := by
      rw [sub_smul, sub_eq_zero]
      calc
        _ = p j * (Real.sqrt i • (p i * a)) := by rw [mul_smul_comm, hswap j i a]
        _ = p i * (Real.sqrt j • (p j * a)) := by rw [← hrel i hi, ← hrel j hj, hswap j i w]
        _ = _ := mul_smul_comm ..
    exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)
  have hpeirce (t : ℝ) (ht : t ∈ s) : p t * a = p t * (p t * a) := by
    calc
      _ = p t * ((∑ j ∈ s, p j) * a) := by rw [hpsum, EuclideanJordanAlgebra.one_mul]
      _ = ∑ j ∈ s, p t * (p j * a) := by rw [Finset.sum_mul (s := s), Finset.mul_sum]
      _ = _ := Finset.sum_eq_single_of_mem t ht fun j hj hjt => hoff t j ht hj (Ne.symm hjt)
  have hcomm (t : ℝ) (ht : t ∈ s) (y : J) : p t * (a * y) = a * (p t * y) := by
    have h1 := haux (hpid t) (Or.inr (hpeirce t ht).symm) y
    have hz : p t * (a - p t * a) = 0 := by
      rw [mul_sub, sub_eq_zero]
      exact hpeirce t ht
    have h0 := haux (hpid t) (Or.inl hz) y
    simp only [sub_mul, mul_sub] at h0
    rw [h1] at h0
    simpa only [sub_add_cancel] using congrArg (fun z => z + (p t * a) * (p t * y)) h0
  apply LinearMap.ext
  intro y
  change a * (b * y) = b * (a * y)
  rw [hbgroup]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  exact Finset.sum_congr rfl fun t ht => by rw [hcomm t ht y]
