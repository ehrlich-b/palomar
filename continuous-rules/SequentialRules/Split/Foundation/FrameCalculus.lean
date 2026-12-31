module

public import SequentialRules.Lib.Established


@[expose] public section

noncomputable section
open scoped BigOperators
open EuclideanJordan
namespace SequentialRules.Split

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

/-- lem:frame-calculus. Every coefficient-guarded partial sum is an effect. -/
theorem cos_partial_effects {n : ℕ} (F : COS J n) (c : Fin n → ℝ)
    (hc : ∀ i, c i ∈ Set.Icc 0 1) (s : Finset (Fin n)) :
    IsEffect (∑ i ∈ s, c i • F.p i) := by
  classical
  let t : Finset (Fin n) := Finset.univ \ s
  have hu : s ∪ t = Finset.univ := by
    ext i
    simp [t]
  have hdis : Disjoint s t := by
    apply Finset.disjoint_left.mpr
    intro i his hit
    exact (Finset.mem_sdiff.mp hit).2 his
  have hsplit : (∑ i, F.p i) = (∑ i ∈ s, F.p i) + ∑ i ∈ t, F.p i := by
    rw [← hu, Finset.sum_union hdis]
  have hsub : (∑ i ∈ s, (1 - c i) • F.p i) =
      (∑ i ∈ s, F.p i) - ∑ i ∈ s, c i • F.p i := by
    simp_rw [sub_smul, one_smul]
    rw [Finset.sum_sub_distrib]
  have hdecomp : (1 : J) - (∑ i ∈ s, c i • F.p i) =
      (∑ i ∈ s, (1 - c i) • F.p i) + ∑ i ∈ t, F.p i := by
    rw [← F.complete, hsplit]
    calc
      (∑ i ∈ s, F.p i + ∑ i ∈ t, F.p i) - ∑ i ∈ s, c i • F.p i =
          ((∑ i ∈ s, F.p i) - ∑ i ∈ s, c i • F.p i) + ∑ i ∈ t, F.p i := by abel
      _ = (∑ i ∈ s, (1 - c i) • F.p i) + ∑ i ∈ t, F.p i := by rw [← hsub]
  have hsum : (∑ i ∈ s, (1 - c i) • F.p i) + ∑ i ∈ t, F.p i =
      ∑ i ∈ s ∪ t, (if i ∈ s then 1 - c i else 1) • F.p i := by
    rw [Finset.sum_union hdis]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      simp [hi]
    · apply Finset.sum_congr rfl
      intro i hi
      have hnot : i ∉ s := (Finset.mem_sdiff.mp hi).2
      simp [hnot]
  have toPositive {x : J} (hx : IsSoS (jmulₗ J) x) : Positive x := by
    obtain ⟨y, hy⟩ :=
      (isSoS_iff_exists_sq (jmulₗ_comm (J := J)) jmulₗ_jordan
        jmulₗ_formallyReal jmulₗ_inner_assoc (1 : J) jmulₗ_one_mul x).mp hx
    exact ⟨y, hy.symm⟩
  have hpos : Positive (∑ i ∈ s, c i • F.p i) := by
    apply toPositive
    apply isSoS_sum
    intro i _
    apply isSoS_smul_idem (m := jmulₗ J) (by exact (hc i).1) (F.idem i)
  have hcomp : Positive ((1 : J) - ∑ i ∈ s, c i • F.p i) := by
    apply toPositive
    rw [hdecomp, hsum]
    apply isSoS_sum
    intro i _
    by_cases his : i ∈ s
    · rw [if_pos his]
      exact isSoS_smul_idem (m := jmulₗ J)
        (sub_nonneg.mpr (hc i).2) (F.idem i)
    · rw [if_neg his]
      exact isSoS_smul_idem (m := jmulₗ J) (by norm_num) (F.idem i)
  exact ⟨hpos, hcomp⟩

/-- lem:frame-calculus. Establish the table on the idempotents. -/
theorem cos_atom_products (P : SequentialProduct J) {n : ℕ} (F : COS J n)
    (he : ∀ i, IsEffect (F.p i)) (i j : Fin n) :
    P.sp (F.p i) (F.p j) = if i = j then F.p i else 0 := by
  have hmul_comm : ∀ x y : J, x * y = y * x :=
    EuclideanJordanAlgebra.mul_comm (J := J)
  have hu : ∀ z : J, (1 : J) * z = z := by
    intro z
    exact EuclideanJordanAlgebra.one_mul z
  have hur : ∀ z : J, z * (1 : J) = z := by
    intro z
    rw [hmul_comm z 1, hu]
  have hone : IsEffect (1 : J) := by
    refine ⟨⟨1, hu 1⟩, ?_⟩
    exact ⟨0, by simp⟩
  have hzeroIdem : Idempotent (0 : J) := by simp [Idempotent]
  have hcompl (k : Fin n) : IsEffect (1 - F.p k) := by
    refine ⟨(he k).2, ?_⟩
    change Positive (1 - (1 - F.p k))
    have h : (1 : J) - (1 - F.p k) = F.p k := by abel
    rw [h]
    exact (he k).1
  have hcomplIdem (k : Fin n) : Idempotent (1 - F.p k) := by
    change (1 - F.p k) * (1 - F.p k) = 1 - F.p k
    have hp : F.p k * F.p k = F.p k := F.idem k
    simp only [sub_mul, mul_sub, hu, hur, hp]
    abel
  have hcross (k : Fin n) : P.sp (F.p k) (1 - F.p k) = 0 := by
    have hcomp := hcompl k
    have hcompat : Compatible P.sp (F.p k) (1 - F.p k) := by
      exact P.S6_compl (F.p k) (F.p k) (he k) (he k) rfl
    rcases zero_unit P (F.p k) (1 - F.p k) (he k) hcomp with
      ⟨_, _, _, _, hbelow⟩
    rcases zero_unit P (1 - F.p k) (F.p k) hcomp (he k) with
      ⟨_, _, _, hpos, hbelowcomp⟩
    have hp : F.p k * F.p k = F.p k := F.idem k
    have horth : F.p k * (1 - F.p k) = 0 := by
      simp only [mul_sub, hur, hp]
      abel
    have hpos' : Positive (P.sp (F.p k) (1 - F.p k)) := by
      rw [hcompat]
      exact hpos
    exact orth_idem (F.p k) (1 - F.p k) (P.sp (F.p k) (1 - F.p k))
      (F.idem k) (hcomplIdem k) horth hpos' hbelow (by
        rw [hcompat]
        exact hbelowcomp)
  have hself (k : Fin n) : P.sp (F.p k) (F.p k) = F.p k := by
    have hsum : F.p k + (1 - F.p k) = (1 : J) := by abel
    have hsumEff : IsEffect (F.p k + (1 - F.p k)) := by
      rw [hsum]
      exact hone
    have hadd := P.S1 (F.p k) (F.p k) (1 - F.p k)
      (he k) (he k) (hcompl k) hsumEff
    rw [hsum, hcross k, add_zero] at hadd
    exact hadd.symm.trans (zero_unit P (F.p k) (F.p k) (he k) (he k)).2.2.1
  by_cases hij : i = j
  · subst j
    simp [hself i]
  · have horth : F.p i * F.p j = 0 := F.orth i j hij
    have hrem : Idempotent (1 - F.p i - F.p j) := by
      change (1 - F.p i - F.p j) * (1 - F.p i - F.p j) =
        1 - F.p i - F.p j
      have hji : F.p j * F.p i = 0 := by
        rw [hmul_comm, horth]
      have hpi : F.p i * F.p i = F.p i := F.idem i
      have hpj : F.p j * F.p j = F.p j := F.idem j
      simp only [sub_mul, mul_sub, hu, hur, hpi, hpj, horth, hji]
      abel
    have hbelow : Below (F.p j) (1 - F.p i) := by
      change Positive ((1 - F.p i) - F.p j)
      have hEq : (1 - F.p i) - F.p j = 1 - F.p i - F.p j := by abel
      rw [hEq]
      exact ⟨1 - F.p i - F.p j, hrem⟩
    have hmono := monotone_right P (F.p i) (F.p j) (1 - F.p i)
      (he i) (he j) (hcompl i) hbelow
    rw [hcross i] at hmono
    rcases zero_unit P (F.p i) (F.p j) (he i) (he j) with
      ⟨_, _, _, hpos, hbelowi⟩
    have hz := orth_idem (F.p i) (0 : J) (P.sp (F.p i) (F.p j))
      (F.idem i) hzeroIdem (by simp) hpos hbelowi hmono
    simp [hij, hz]

/-- lem:frame-calculus. Extend compatibility by scaling and by S6 on partial sums. -/
theorem cos_diagonal_compatibility (P : SequentialProduct J) {n : ℕ} (F : COS J n)
    (he : ∀ i, IsEffect (F.p i))
    (hpart : ∀ (c : Fin n → ℝ), (∀ i, c i ∈ Set.Icc 0 1) →
      ∀ s : Finset (Fin n), IsEffect (∑ i ∈ s, c i • F.p i))
    (htable : ∀ i j : Fin n, P.sp (F.p i) (F.p j) = if i = j then F.p i else 0)
    (lam μ : Fin n → ℝ) (hlam : ∀ i, lam i ∈ Set.Icc 0 1) (hμ : ∀ i, μ i ∈ Set.Icc 0 1) :
    (∀ i, Compatible P.sp (F.p i) (∑ j, lam j • F.p j)) ∧
      Compatible P.sp (∑ j, lam j • F.p j) (∑ j, μ j • F.p j) := by
  have hscaled_effect (i : Fin n) (q : ℝ) (hq : q ∈ Set.Icc 0 1) :
      IsEffect (q • F.p i) := by
    let c : Fin n → ℝ := fun k => if k = i then q else 0
    have hc : ∀ k, c k ∈ Set.Icc 0 1 := by
      intro k
      by_cases h : k = i
      · simpa [c, h] using hq
      · simp [c, h]
    have hs := hpart c hc {i}
    simpa [c] using hs
  have hzero : IsEffect (0 : J) := by
    have hz := hpart lam hlam ∅
    simpa using hz
  have hone : IsEffect (1 : J) := by
    let c : Fin n → ℝ := fun _ => 1
    have hc : ∀ i, c i ∈ Set.Icc 0 1 := by intro i; simp [c]
    have hu := hpart c hc Finset.univ
    simpa [c, F.complete] using hu
  have hcompl (i : Fin n) : IsEffect (1 - F.p i) := by
    constructor
    · exact (he i).2
    · change Positive (1 - (1 - F.p i))
      have hh : 1 - (1 - F.p i) = F.p i := by abel
      rw [hh]
      exact (he i).1
  have hsum_effect (i : Fin n) : IsEffect (F.p i + (1 - F.p i)) := by
    have hh : F.p i + (1 - F.p i) = (1 : J) := by abel
    rw [hh]
    exact hone
  have hrightscale (a b : J) (ha : IsEffect a) (hb : IsEffect b)
      (q : ℝ) (hqb : IsEffect (q • b)) :
      P.sp a (q • b) = q • P.sp a b := by
    have hla := (linear_extension P a ha).1 (q • b) hqb
    have hbase := (linear_extension P a ha).1 b hb
    calc
      P.sp a (q • b) = leftMap P a (q • b) := hla.symm
      _ = q • leftMap P a b := map_smul (leftMap P a) q b
      _ = q • P.sp a b := by rw [hbase]
  have hatom (i j : Fin n) : Compatible P.sp (F.p i) (F.p j) := by
    change P.sp (F.p i) (F.p j) = P.sp (F.p j) (F.p i)
    rw [htable i j, htable j i]
    by_cases h : i = j
    · subst j
      simp
    · simp [h, Ne.symm h]
  have hatomscale (i j : Fin n) (q : ℝ) (hq : q ∈ Set.Icc 0 1) :
      Compatible P.sp (F.p i) (q • F.p j) := by
    have hqeff := hscaled_effect j q hq
    have hfwd : P.sp (F.p i) (q • F.p j) = if i = j then q • F.p i else 0 := by
      rw [hrightscale (F.p i) (F.p j) (he i) (he j) q hqeff, htable i j]
      by_cases hij : i = j
      · subst j
        simp
      · simp [hij]
    by_cases hij : i = j
    · subst j
      have hpp : P.sp (F.p i) (F.p i) = F.p i := by simpa using htable i i
      have hpc : Compatible P.sp (F.p i) (1 - F.p i) :=
        P.S6_compl (F.p i) (F.p i) (he i) (he i) (by change P.sp (F.p i) (F.p i) = P.sp (F.p i) (F.p i); rfl)
      have hadd := P.S1 (F.p i) (F.p i) (1 - F.p i)
        (he i) (he i) (hcompl i) (hsum_effect i)
      have hunitp := (zero_unit P (F.p i) 0 (he i) hzero).2.2.1
      have hsumprod : P.sp (F.p i) (F.p i) + P.sp (F.p i) (1 - F.p i) = F.p i := by
        calc
          _ = P.sp (F.p i) (F.p i + (1 - F.p i)) := hadd.symm
          _ = P.sp (F.p i) 1 := by congr 1; abel
          _ = F.p i := hunitp
      have hcomplzero : P.sp (F.p i) (1 - F.p i) = 0 := by
        have hcancel : F.p i + P.sp (F.p i) (1 - F.p i) = F.p i + 0 := by
          simpa [hpp] using hsumprod
        exact add_left_cancel hcancel
      have hcomplzero' : P.sp (1 - F.p i) (F.p i) = 0 := by
        rw [← hpc, hcomplzero]
      have hscaledzero : P.sp (1 - F.p i) (q • F.p i) = 0 := by
        rw [hrightscale (1 - F.p i) (F.p i) (hcompl i) (he i) q hqeff, hcomplzero']
        simp
      have hreversezero := P.S4 (1 - F.p i) (q • F.p i) (hcompl i) hqeff hscaledzero
      have hunitq := (zero_unit P (q • F.p i) 0 hqeff hzero).2.2.1
      have hreverse : P.sp (q • F.p i) (F.p i) = q • F.p i := by
        calc
          P.sp (q • F.p i) (F.p i) =
              P.sp (q • F.p i) (F.p i) + P.sp (q • F.p i) (1 - F.p i) := by
                rw [hreversezero]
                simp
          _ = P.sp (q • F.p i) (F.p i + (1 - F.p i)) := (P.S1 (q • F.p i) (F.p i) (1 - F.p i)
                hqeff (he i) (hcompl i) (hsum_effect i)).symm
          _ = P.sp (q • F.p i) 1 := by congr 1; abel
          _ = q • F.p i := hunitq
      change P.sp (F.p i) (q • F.p i) = P.sp (q • F.p i) (F.p i)
      rw [hfwd, hreverse]
      simp
    · have hfwdzero : P.sp (F.p i) (q • F.p j) = 0 := by
        rw [hfwd]
        simp [hij]
      have hrevzero := P.S4 (F.p i) (q • F.p j) (he i) hqeff hfwdzero
      change P.sp (F.p i) (q • F.p j) = P.sp (q • F.p j) (F.p i)
      rw [hfwdzero, hrevzero]
  have hscale_rev (i j : Fin n) (q : ℝ) (hq : q ∈ Set.Icc 0 1) :
      P.sp (q • F.p i) (F.p j) = q • P.sp (F.p i) (F.p j) := by
    have hcomp := hatomscale j i q hq
    change P.sp (F.p j) (q • F.p i) = P.sp (q • F.p i) (F.p j) at hcomp
    have hforward := hrightscale (F.p j) (F.p i) (he j) (he i) q (hscaled_effect i q hq)
    calc
      P.sp (q • F.p i) (F.p j) = P.sp (F.p j) (q • F.p i) := hcomp.symm
      _ = q • P.sp (F.p j) (F.p i) := hforward
      _ = q • P.sp (F.p i) (F.p j) := by rw [hatom j i]
  have hpartial (a : J) (ha : IsEffect a) (c : Fin n → ℝ)
      (hc : ∀ k, c k ∈ Set.Icc 0 1)
      (hbase : ∀ k, Compatible P.sp a (c k • F.p k)) (s : Finset (Fin n)) :
      Compatible P.sp a (∑ k ∈ s, c k • F.p k) := by
    classical
    induction s using Finset.induction_on with
    | empty =>
        have hzu := zero_unit P a 0 ha hzero
        have hzeroComp : Compatible P.sp a 0 := by
          change P.sp a 0 = P.sp 0 a
          rw [hzu.1, hzu.2.1]
        simpa using hzeroComp
    | @insert j s hj ih =>
        have hb : IsEffect (c j • F.p j) := hscaled_effect j (c j) (hc j)
        have hc' : IsEffect (∑ k ∈ s, c k • F.p k) := hpart c hc s
        have hsum : IsEffect ((c j • F.p j) + ∑ k ∈ s, c k • F.p k) := by
          simpa only [Finset.sum_insert hj] using hpart c hc (insert j s)
        simpa only [Finset.sum_insert hj] using
          P.S6_sum a (c j • F.p j) (∑ k ∈ s, c k • F.p k)
            ha hb hc' hsum (hbase j) ih
  let a : J := ∑ j, lam j • F.p j
  have ha : IsEffect a := hpart lam hlam Finset.univ
  have hfirst : ∀ i, Compatible P.sp (F.p i) a := by
    intro i
    have hbase : ∀ j, Compatible P.sp (F.p i) (lam j • F.p j) :=
      fun j => hatomscale i j (lam j) (hlam j)
    simpa [a] using hpartial (F.p i) (he i) lam hlam hbase Finset.univ
  refine ⟨?_, ?_⟩
  · intro i
    simpa [a] using hfirst i
  · have hbase : ∀ j, Compatible P.sp a (μ j • F.p j) := by
      intro j
      have hsumBase : P.sp (F.p j) a = ∑ k, lam k • P.sp (F.p j) (F.p k) := by
        calc
          P.sp (F.p j) a = leftMap P (F.p j) a := (linear_extension P (F.p j) (he j)).1 a ha |>.symm
          _ = leftMap P (F.p j) (∑ k, lam k • F.p k) := by dsimp [a]
          _ = ∑ k, lam k • P.sp (F.p j) (F.p k) := by
            simp only [map_sum, map_smul]
            apply Finset.sum_congr rfl
            intro k hk
            exact congrArg (fun x : J => lam k • x)
              ((linear_extension P (F.p j) (he j)).1 (F.p k) (he k))
      have hreverse : P.sp (μ j • F.p j) a = μ j • P.sp (F.p j) a := by
        calc
          P.sp (μ j • F.p j) a = leftMap P (μ j • F.p j) a :=
            (linear_extension P (μ j • F.p j) (hscaled_effect j (μ j) (hμ j))).1 a ha |>.symm
          _ = leftMap P (μ j • F.p j) (∑ k, lam k • F.p k) := by dsimp [a]
          _ = ∑ k, lam k • P.sp (μ j • F.p j) (F.p k) := by
            simp only [map_sum, map_smul]
            apply Finset.sum_congr rfl
            intro k hk
            exact congrArg (fun x : J => lam k • x)
              ((linear_extension P (μ j • F.p j) (hscaled_effect j (μ j) (hμ j))).1
                (F.p k) (he k))
          _ = ∑ k, lam k • (μ j • P.sp (F.p j) (F.p k)) := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [hscale_rev j k (μ j) (hμ j)]
          _ = μ j • P.sp (F.p j) a := by
            rw [hsumBase]
            calc
              ∑ k, lam k • (μ j • P.sp (F.p j) (F.p k)) =
                  ∑ k, μ j • (lam k • P.sp (F.p j) (F.p k)) := by
                    apply Finset.sum_congr rfl
                    intro k hk
                    rw [smul_smul, smul_smul, mul_comm]
              _ = μ j • ∑ k, lam k • P.sp (F.p j) (F.p k) := by rw [Finset.smul_sum]
      have hforward := hrightscale a (F.p j) ha (he j) (μ j)
        (hscaled_effect j (μ j) (hμ j))
      change P.sp a (μ j • F.p j) = P.sp (μ j • F.p j) a
      calc
        P.sp a (μ j • F.p j) = μ j • P.sp a (F.p j) := hforward
        _ = μ j • P.sp (F.p j) a := by rw [← hfirst j]
        _ = P.sp (μ j • F.p j) a := hreverse.symm
    have h := hpartial a ha μ hμ hbase Finset.univ
    simpa [a] using h

/-- lem:frame-calculus. Expand the guarded left maps against the atom table. -/
theorem cos_sequential_value (P : SequentialProduct J) {n : ℕ} (F : COS J n)
    (he : ∀ i, IsEffect (F.p i)) (lam μ : Fin n → ℝ)
    (ha : IsEffect (∑ j, lam j • F.p j)) (hb : IsEffect (∑ j, μ j • F.p j))
    (htable : ∀ i j : Fin n, P.sp (F.p i) (F.p j) = if i = j then F.p i else 0)
    (hcompat : ∀ i, Compatible P.sp (F.p i) (∑ j, lam j • F.p j)) :
    P.sp (∑ j, lam j • F.p j) (∑ j, μ j • F.p j) =
      ∑ j, (lam j * μ j) • F.p j := by
  let a : J := ∑ j, lam j • F.p j
  let b : J := ∑ j, μ j • F.p j
  have hval (j : Fin n) : P.sp a (F.p j) = lam j • F.p j := by
    have hc : P.sp (F.p j) a = P.sp a (F.p j) := by
      change P.sp (F.p j) (∑ i, lam i • F.p i) = P.sp (∑ i, lam i • F.p i) (F.p j)
      exact hcompat j
    rw [← hc]
    have hlin := (linear_extension P (F.p j) (he j)).1
    calc
      P.sp (F.p j) a = leftMap P (F.p j) a := (hlin a ha).symm
      _ = ∑ i, lam i • leftMap P (F.p j) (F.p i) := by simp [a, map_sum]
      _ = ∑ i, lam i • P.sp (F.p j) (F.p i) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hlin (F.p i) (he i)]
      _ = lam j • F.p j := by
        simp_rw [htable]
        simp
  change P.sp a b = ∑ j, (lam j * μ j) • F.p j
  have hlin := (linear_extension P a ha).1
  calc
    P.sp a b = leftMap P a b := (hlin b hb).symm
    _ = ∑ j, μ j • leftMap P a (F.p j) := by simp [b, map_sum]
    _ = ∑ j, (lam j * μ j) • F.p j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hlin (F.p j) (he j), hval j, smul_smul, mul_comm]

/-- lem:frame-calculus. Spectral evaluation is independent of COS refinement. -/
theorem cos_luders_value {n : ℕ} (F : COS J n) (lam μ : Fin n → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) :
    luders (∑ j, lam j • F.p j) (∑ j, μ j • F.p j) =
      ∑ j, (lam j * μ j) • F.p j := by
  classical
  let a : J := ∑ j, lam j • F.p j
  let R := resolve a
  let m : ℕ := R.n
  let G : JordanFrame J m := R.frame
  let ρ : Fin m → ℝ := R.eigenvalue
  have hR_eq : a = ∑ i, ρ i • G.p i := R.equation
  have hR_eig (i : Fin m) : a * G.p i = ρ i • G.p i := by
    rw [hR_eq, Finset.sum_mul]
    have hp (j : Fin m) : G.p j * G.p i = if j = i then G.p i else 0 := by
      split_ifs with h
      · subst j
        exact G.orthIdem.idem i
      · exact G.orthIdem.orth j i h
    simp [smul_mul_assoc, hp]
  have hF_eig (i : Fin n) : a * F.p i = lam i • F.p i := by
    dsimp [a]
    rw [Finset.sum_mul]
    have hp (j : Fin n) : F.p j * F.p i = if j = i then F.p i else 0 := by
      split_ifs with h
      · subst j
        exact F.idem i
      · exact F.orth j i h
    simp [smul_mul_assoc, hp]
  have crossEval {m' k : ℕ} (p : Fin m' → J) (u : Fin m' → ℝ)
      (q : Fin k → J) (v : Fin k → ℝ)
      (hpe : ∀ i, a * p i = u i • p i)
      (hqe : ∀ j, a * q j = v j • q j)
      (hps : ∑ i, p i = (1 : J)) (f : ℝ → ℝ) (j : Fin k) :
      inner ℝ (∑ i, f (u i) • p i) (q j) =
        f (v j) * inner ℝ (1 : J) (q j) := by
    rw [← hps]
    simp only [sum_inner, real_inner_smul_left, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    by_cases h : u i = v j
    · rw [h]
    · have he := EuclideanJordanAlgebra.inner_assoc a (p i) (q j)
      rw [hpe i, hqe j, real_inner_smul_left, real_inner_smul_right] at he
      have hz0 : (u i - v j) * inner ℝ (p i) (q j) = 0 := by
        rw [sub_mul, he, sub_self]
      have hz : inner ℝ (p i) (q j) = 0 :=
        (mul_eq_zero.mp hz0).resolve_left (sub_ne_zero.mpr h)
      simp [hz]
  let eR : (ℝ → ℝ) → J := fun f => ∑ i, f (ρ i) • G.p i
  let eF : (ℝ → ℝ) → J := fun f => ∑ i, f (lam i) • F.p i
  have hRF (j : Fin n) :
      inner ℝ (eR Real.sqrt) (F.p j) =
        Real.sqrt (lam j) * inner ℝ (1 : J) (F.p j) := by
    exact crossEval G.p ρ F.p lam hR_eig hF_eig
      G.complete Real.sqrt j
  have hFF (j : Fin n) :
      inner ℝ (eF Real.sqrt) (F.p j) =
        Real.sqrt (lam j) * inner ℝ (1 : J) (F.p j) := by
    exact crossEval F.p lam F.p lam hF_eig hF_eig F.complete Real.sqrt j
  have hFR (i : Fin m) :
      inner ℝ (eF Real.sqrt) (G.p i) =
        Real.sqrt (ρ i) * inner ℝ (1 : J) (G.p i) := by
    exact crossEval F.p lam G.p ρ hF_eig hR_eig
      F.complete Real.sqrt i
  have hRR (i : Fin m) :
      inner ℝ (eR Real.sqrt) (G.p i) =
        Real.sqrt (ρ i) * inner ℝ (1 : J) (G.p i) := by
    exact crossEval G.p ρ G.p ρ hR_eig hR_eig G.complete Real.sqrt i
  have hEval : eR Real.sqrt = eF Real.sqrt := by
    let w : J := eR Real.sqrt - eF Real.sqrt
    have hwF (j : Fin n) : inner ℝ w (F.p j) = 0 := by
      change inner ℝ (eR Real.sqrt - eF Real.sqrt) (F.p j) = 0
      rw [inner_sub_left, hRF j, hFF j]
      ring
    have hwR (i : Fin m) : inner ℝ w (G.p i) = 0 := by
      change inner ℝ (eR Real.sqrt - eF Real.sqrt) (G.p i) = 0
      rw [inner_sub_left, hRR i, hFR i]
      ring
    have hwRe : inner ℝ w (eR Real.sqrt) = 0 := by
      simp only [eR, inner_sum, real_inner_smul_right]
      apply Finset.sum_eq_zero
      intro i hi
      rw [hwR i]
      simp
    have hwFe : inner ℝ w (eF Real.sqrt) = 0 := by
      simp only [eF, inner_sum, real_inner_smul_right]
      apply Finset.sum_eq_zero
      intro i hi
      rw [hwF i]
      simp
    have hw : inner ℝ w w = 0 := by
      change inner ℝ w (eR Real.sqrt - eF Real.sqrt) = 0
      rw [inner_sub_right, hwRe, hwFe, sub_self]
    have hw0 : w = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp hw
    dsimp [w] at hw0
    exact sub_eq_zero.mp hw0
  have hsqrt : sqrt a = eF Real.sqrt := by
    simpa [sqrt, cfc, eR] using hEval
  have hp (i j : Fin n) : F.p i * F.p j = if i = j then F.p i else 0 := by
    split_ifs with h
    · subst j
      exact F.idem i
    · exact F.orth i j h
  have hact (v : Fin n → ℝ) (i : Fin n) :
      (∑ k, v k • F.p k) * F.p i = v i • F.p i := by
    rw [Finset.sum_mul]
    simp [smul_mul_assoc, hp]
  have hmul (u v : Fin n → ℝ) :
      (∑ k, u k • F.p k) * (∑ k, v k • F.p k) =
        ∑ k, (u k * v k) • F.p k := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_comm, mul_smul_comm, hact v i]
    simp [smul_smul]
  let r : Fin n → ℝ := fun i => Real.sqrt (lam i)
  have hsq (i : Fin n) : r i * r i = lam i := Real.mul_self_sqrt (hlam i)
  have hz : (∑ i, (r i * (r i * μ i)) • F.p i) =
      ∑ i, (lam i * μ i) • F.p i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [← mul_assoc, hsq i]
  have hleft' :
      (∑ i, r i • F.p i) * (∑ i, (r i * μ i) • F.p i) =
        ∑ i, (lam i * μ i) • F.p i := by
    rw [hmul]
    exact hz
  have hleft :
      (∑ i, r i • F.p i) *
        ((∑ i, r i • F.p i) * (∑ i, μ i • F.p i)) =
          ∑ i, (lam i * μ i) • F.p i := by
    rw [hmul r μ]
    exact hleft'
  have hright' :
      (∑ i, (r i * r i) • F.p i) * (∑ i, μ i • F.p i) =
        ∑ i, (lam i * μ i) • F.p i := by
    rw [hmul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hsq i]
  have hright :
      ((∑ i, r i • F.p i) * (∑ i, r i • F.p i)) *
        (∑ i, μ i • F.p i) = ∑ i, (lam i * μ i) • F.p i := by
    rw [hmul r r]
    exact hright'
  unfold luders Q
  rw [hsqrt, hleft, hright, two_smul]
  abel

/-- lem:frame-calculus. Assemble the table, compatibility, and the two values. -/
theorem frame_calculus (P : SequentialProduct J) {n : ℕ} (F : COS J n) (lam μ : Fin n → ℝ) (hlam : ∀ i, lam i ∈ Set.Icc 0 1) (hμ : ∀ i, μ i ∈ Set.Icc 0 1) : let a := ∑ i, lam i • F.p i; let b := ∑ i, μ i • F.p i; Compatible P.sp a b ∧ P.sp a b = (∑ i, (lam i*μ i) • F.p i) ∧ P.sp a b = luders a b := by
  have he (i : Fin n) : IsEffect (F.p i) := by
    simpa using cos_partial_effects F (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩) {i}
  have htable := cos_atom_products P F he
  obtain ⟨hcompat, hab⟩ :=
    cos_diagonal_compatibility P F he (cos_partial_effects F) htable lam μ hlam hμ
  have hsp := cos_sequential_value P F he lam μ (cos_partial_effects F lam hlam Finset.univ)
    (cos_partial_effects F μ hμ Finset.univ) htable hcompat
  exact ⟨hab, hsp, hsp.trans (cos_luders_value F lam μ (fun i => (hlam i).1)).symm⟩

/-- prop:theta. Use a scaled reciprocal and S5, then extend from effects. -/
theorem positive_inverse (P : SequentialProduct J) (a : J) (ha : IsEffect a) (hi : StrictPositive a) : ∃ b : J, IsEffect b ∧ ∃ μ : ℝ, 0 < μ ∧ (leftMap P a).comp (μ • leftMap P b) = ContinuousLinearMap.id ℝ J ∧ (μ • leftMap P b).comp (leftMap P a) = ContinuousLinearMap.id ℝ J := by
  classical
  have hsos (x : J) : IsSoS (jmulₗ J) x ↔ Positive x := by
    rw [isSoS_iff_exists_sq (jmulₗ_comm (J := J)) jmulₗ_jordan jmulₗ_formallyReal
      jmulₗ_inner_assoc (1 : J) jmulₗ_one_mul]
    exact exists_congr fun _ => eq_comm
  have hcoeff {n : ℕ} (F : JordanFrame J n) (c : Fin n → ℝ)
      (hp : Positive (∑ i, c i • F.p i)) (i : Fin n) : 0 ≤ c i :=
    nonneg_coeff_of_isSoS jmulₗ_comm jmulₗ_jordan jmulₗ_inner_assoc
      F.orthIdem.idem F.orthIdem.orth rfl ((hsos _).mpr hp) (F.primitive i).ne_zero
  have hdiag {n : ℕ} (F : JordanFrame J n) (c : Fin n → ℝ)
      (hc : ∀ i, 0 ≤ c i) : Positive (∑ i, c i • F.p i) := by
    apply (hsos _).mp
    apply isSoS_sum
    intro i _
    exact isSoS_smul_idem (m := jmulₗ J) (hc i) (F.orthIdem.idem i)
  have heffect {n : ℕ} (F : JordanFrame J n) (c : Fin n → ℝ)
      (hc : ∀ i, c i ∈ Set.Icc 0 1) : IsEffect (∑ i, c i • F.p i) := by
    refine ⟨hdiag F c (fun i => (hc i).1), ?_⟩
    simpa only [Below, sub_smul, one_smul, Finset.sum_sub_distrib, F.complete] using
      hdiag F (fun i => 1 - c i) (fun i => sub_nonneg.mpr (hc i).2)
  have hpart {n : ℕ} (F : JordanFrame J n) (c : Fin n → ℝ)
      (hc : ∀ i, c i ∈ Set.Icc 0 1) (s : Finset (Fin n)) :
      IsEffect (∑ i ∈ s, c i • F.p i) := by
    have h := heffect F (fun i => if i ∈ s then c i else 0) (fun i => by
      split
      · exact hc i
      · exact ⟨le_rfl, zero_le_one⟩)
    simpa only [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter] using h
  have hbounds {n : ℕ} (F : JordanFrame J n) (c : Fin n → ℝ)
      (hx : IsEffect (∑ i, c i • F.p i)) (i : Fin n) : c i ∈ Set.Icc 0 1 := by
    refine ⟨hcoeff F c hx.1 i, sub_nonneg.mp (hcoeff F (fun j => 1 - c j) ?_ i)⟩
    simpa only [Below, sub_smul, one_smul, Finset.sum_sub_distrib, F.complete] using hx.2
  have hone : IsEffect (1 : J) :=
    ⟨⟨1, EuclideanJordanAlgebra.one_mul 1⟩, ⟨0, by simp⟩⟩
  have hleft {x y : J} (hx : IsEffect x) (hy : IsEffect y) : leftMap P x y = P.sp x y :=
    (leftMap_spec P x hx).1 y hy
  -- Compatibility and the product value on a frame, using only the effect-guarded axioms.
  have hframe {n : ℕ} (F : JordanFrame J n) (c d : Fin n → ℝ)
      (hc : ∀ i, c i ∈ Set.Icc 0 1) (hd : ∀ i, d i ∈ Set.Icc 0 1) :
      Compatible P.sp (∑ i, c i • F.p i) (∑ i, d i • F.p i) ∧
      P.sp (∑ i, c i • F.p i) (∑ i, d i • F.p i) = ∑ i, (c i * d i) • F.p i := by
    have hscaled (i : Fin n) (r : ℝ) (hr : r ∈ Set.Icc 0 1) : IsEffect (r • F.p i) := by
      simpa only [Finset.sum_singleton] using hpart F (fun _ => r) (fun _ => hr) {i}
    have hatom (i : Fin n) : IsEffect (F.p i) := by
      simpa only [one_smul] using hscaled i 1 ⟨zero_le_one, le_rfl⟩
    have hcompl (i : Fin n) : IsEffect (1 - F.p i) :=
      ⟨(hatom i).2, by simpa only [Below, sub_sub_cancel] using (hatom i).1⟩
    have hzeroAtom (i : Fin n) : P.sp (1 - F.p i) (F.p i) = 0 := by
      have hp : F.p i * (1 - F.p i) = 0 := by
        rw [mul_sub, mul_comm (F.p i) (1 : J), EuclideanJordanAlgebra.one_mul,
          F.orthIdem.idem, sub_self]
      have hq : Idempotent (1 - F.p i) := by
        change (1 - F.p i) * (1 - F.p i) = 1 - F.p i
        rw [sub_mul, EuclideanJordanAlgebra.one_mul, hp, sub_zero]
      have hcomm : P.sp (F.p i) (1 - F.p i) = P.sp (1 - F.p i) (F.p i) :=
        P.S6_compl _ _ (hatom i) (hatom i) rfl
      have h := zero_unit P _ _ (hcompl i) (hatom i)
      refine orth_idem _ _ _ (F.orthIdem.idem i) hq hp h.2.2.2.1 ?_ h.2.2.2.2
      rw [← hcomm]
      exact (zero_unit P _ _ (hatom i) (hcompl i)).2.2.2.2
    have hbase (i j : Fin n) (r : ℝ) (hr : r ∈ Set.Icc 0 1) :
        leftMap P (r • F.p i) (F.p j) = if i = j then r • F.p i else 0 := by
      have he := hscaled i r hr
      have hz : leftMap P (r • F.p i) (1 - F.p i) = 0 := by
        rw [hleft he (hcompl i)]
        apply P.S4 _ _ (hcompl i) he
        rw [← hleft (hcompl i) he, map_smul, hleft (hcompl i) (hatom i), hzeroAtom, smul_zero]
      by_cases hij : i = j
      · subst j
        have hu := (hleft he hone).trans (zero_unit P _ _ he hone).2.2.1
        rw [map_sub, hu, sub_eq_zero] at hz
        rw [if_pos rfl]
        exact hz.symm
      · rw [if_neg hij]
        have hpair : IsEffect (F.p i + F.p j) := by
          simpa only [Finset.sum_pair hij, one_smul] using
            hpart F (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩) {i, j}
        have hpos : Positive ((1 - F.p i) - F.p j) := by
          rw [sub_sub]
          exact hpair.2
        have hpres := (leftMap_spec P _ he).2.1 _ hpos
        rw [map_sub, hz] at hpres
        exact orth_idem 0 0 _ (by simp [Idempotent]) (by simp [Idempotent]) (by simp)
          ((leftMap_spec P _ he).2.1 _ (hatom j).1) hpres hpres
    have hmul (i j : Fin n) (r s : ℝ) (hr : r ∈ Set.Icc 0 1) (hs : s ∈ Set.Icc 0 1) :
        P.sp (r • F.p i) (s • F.p j) = if i = j then (r * s) • F.p i else 0 := by
      rw [← hleft (hscaled i r hr) (hscaled j s hs), map_smul, hbase i j r hr]
      by_cases hij : i = j <;> simp [hij, smul_smul, mul_comm]
    have hcompat (i j : Fin n) : Compatible P.sp (c i • F.p i) (d j • F.p j) := by
      change P.sp _ _ = P.sp _ _
      rw [hmul i j _ _ (hc i) (hd j), hmul j i _ _ (hd j) (hc i)]
      by_cases hij : i = j
      · subst j
        simp [mul_comm]
      · simp [hij, Ne.symm hij]
    have hsum {x : J} (hx : IsEffect x) (l : Fin n → ℝ)
        (hl : ∀ i, l i ∈ Set.Icc 0 1) (h : ∀ i, Compatible P.sp x (l i • F.p i))
        (s : Finset (Fin n)) : Compatible P.sp x (∑ i ∈ s, l i • F.p i) := by
      induction s using Finset.induction_on with
      | empty =>
          have hz := zero_unit P x x hx hx
          simp only [Finset.sum_empty, Compatible, hz.1, hz.2.1]
      | @insert i s hi ih =>
          have hguard := hpart F l hl (insert i s)
          rw [Finset.sum_insert hi] at hguard ⊢
          exact P.S6_sum _ _ _ hx (hscaled i _ (hl i)) (hpart F l hl s) hguard (h i) ih
    have hcd (i : Fin n) : Compatible P.sp (c i • F.p i) (∑ j, d j • F.p j) :=
      hsum (hscaled i _ (hc i)) d hd (hcompat i) Finset.univ
    have hab : P.sp (∑ i, c i • F.p i) (∑ i, d i • F.p i) =
        P.sp (∑ i, d i • F.p i) (∑ i, c i • F.p i) :=
      Eq.symm (hsum (heffect F d hd) c hc (fun i => Eq.symm (hcd i)) Finset.univ)
    refine ⟨hab, ?_⟩
    rw [hab, ← hleft (heffect F d hd) (heffect F c hc), map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hleft (heffect F d hd) (hscaled i _ (hc i)), Eq.symm (hcd i),
      ← hleft (hscaled i _ (hc i)) (heffect F d hd), map_sum]
    simp only [map_smul, hbase i _ _ (hc i), smul_ite, smul_zero, smul_smul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_comm]
  obtain ⟨ε, hε, hεa⟩ := hi
  let t : ℝ := min ε 1
  have htpos : 0 < t := lt_min_iff.mpr ⟨hε, zero_lt_one⟩
  have ht : t ∈ Set.Icc 0 1 := ⟨htpos.le, min_le_right _ _⟩
  have hconst {n : ℕ} (F : JordanFrame J n) (r : ℝ) :
      (∑ i, r • F.p i) = r • (1 : J) := by
    rw [← Finset.smul_sum, F.complete]
  have hscalar (z : J) (hz : IsEffect z) : P.sp (t • (1 : J)) z = t • z := by
    obtain ⟨m, G, l, rfl⟩ := primitive_spectral_frame z
    have h := (hframe G (fun _ => t) l (fun _ => ht) (hbounds G l hz)).2
    rw [hconst] at h
    simpa only [Finset.smul_sum, smul_smul] using h
  -- The reciprocal coefficients are at most one because t ≤ ε ≤ c i.
  obtain ⟨n, F, c, haeq⟩ := primitive_spectral_frame a
  have hc (i : Fin n) : ε ≤ c i := by
    refine sub_nonneg.mp (hcoeff F (fun j => c j - ε) ?_ i)
    simpa only [Below, sub_smul, Finset.sum_sub_distrib, hconst, ← haeq] using hεa
  have hcpos (i : Fin n) : 0 < c i := hε.trans_le (hc i)
  let d : Fin n → ℝ := fun i => t / c i
  have hd (i : Fin n) : d i ∈ Set.Icc 0 1 :=
    ⟨div_nonneg ht.1 (hcpos i).le, (div_le_one (hcpos i)).mpr ((min_le_left _ _).trans (hc i))⟩
  let b : J := ∑ i, d i • F.p i
  have hb : IsEffect b := heffect F d hd
  obtain ⟨hcompat, hvalue⟩ := hframe F c d (hbounds F c (haeq ▸ ha)) hd
  have hab : Compatible P.sp a b := by
    rw [haeq]
    exact hcompat
  have hsp : P.sp a b = t • (1 : J) := by
    have hprod (i : Fin n) : c i * d i = t := by
      dsimp [d]
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ (hcpos i).ne']
    rw [haeq, hvalue]
    simp only [hprod, hconst]
  -- S5 gives the composition on effects; uniqueness extends it to all of J.
  have hmaps (x y : J) (hx : IsEffect x) (hy : IsEffect y)
      (hxy : Compatible P.sp x y) (hp : P.sp x y = t • (1 : J)) :
      (leftMap P x).comp (leftMap P y) = t • ContinuousLinearMap.id ℝ J := by
    have he : IsEffect (t • (1 : J)) := hp ▸ P.closed x y hx hy
    have hu := (leftMap_spec P _ he).2.2
    refine (hu _ ?_).trans (hu _ ?_).symm
    · intro z hz
      rw [ContinuousLinearMap.comp_apply, hleft hy hz, hleft hx (P.closed y z hy hz),
        P.S5 x y z hx hy hz hxy, hp]
    · intro z hz
      exact (hscalar z hz).symm
  refine ⟨b, hb, t⁻¹, inv_pos.mpr htpos, ?_, ?_⟩
  · rw [ContinuousLinearMap.comp_smul, hmaps a b ha hb hab hsp,
      smul_smul, inv_mul_cancel₀ htpos.ne', one_smul]
  · rw [ContinuousLinearMap.smul_comp, hmaps b a hb ha (Eq.symm hab) ((Eq.symm hab).trans hsp),
      smul_smul, inv_mul_cancel₀ htpos.ne', one_smul]


end SequentialRules.Split
