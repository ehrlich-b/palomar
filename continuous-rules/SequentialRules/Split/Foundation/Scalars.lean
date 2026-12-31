module

public import SequentialRules.Lib.Established


@[expose] public section

noncomputable section
open scoped BigOperators
open EuclideanJordan
namespace SequentialRules.Split

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

/-- lem:scalars. Guard all the partial sums used in the S6 induction. -/
theorem scalar_effect (a : J) (ha : IsEffect a) (q : ℝ) (hq : q ∈ Set.Icc 0 1) :
    IsEffect (q • a) := by
  have hresult : PSigma (fun _ : OrderUnitSpace J => IsEffect (q • a)) := by
    letI : OrderUnitSpace J :=
      orderUnitSpaceOfBilinear (jmulₗ J) jmulₗ_comm jmulₗ_jordan jmulₗ_formallyReal
        1 jmulₗ_one_mul
    have hpos (x : J) : 0 ≤ x ↔ Positive x := by
      change IsSoS (jmulₗ J) (x - 0) ↔ Positive x
      rw [sub_zero, isSoS_iff_exists_sq jmulₗ_comm jmulₗ_jordan jmulₗ_formallyReal
        jmulₗ_inner_assoc (1 : J) jmulₗ_one_mul]
      exact exists_congr fun _ => eq_comm
    have ha₀ : 0 ≤ a := (hpos a).2 ha.1
    have h₁a : 0 ≤ (1 : J) - a := (hpos ((1 : J) - a)).2 ha.2
    have hleft : 0 ≤ (1 - q) • (1 : J) :=
      OrderUnitSpace.smul_nonneg' (sub_nonneg.mpr hq.2) OrderUnitSpace.ousUnit_nonneg
    have hright : 0 ≤ q • ((1 : J) - a) :=
      OrderUnitSpace.smul_nonneg' hq.1 h₁a
    have hdecomp : (1 : J) - q • a =
        (1 - q) • (1 : J) + q • ((1 : J) - a) := by
      calc
        (1 : J) - q • a = ((1 : ℝ) • (1 : J)) - q • a := by rw [one_smul]
        _ = ((1 - q) • (1 : J) + q • (1 : J)) - q • a := by
          rw [← add_smul]
          simp
        _ = (1 - q) • (1 : J) + q • ((1 : J) - a) := by
          rw [smul_sub]
          abel
    have h₀ : 0 ≤ q • a := OrderUnitSpace.smul_nonneg' hq.1 ha₀
    have h₁ : 0 ≤ (1 : J) - q • a := by
      rw [hdecomp]
      exact OrderUnitSpace.add_nonneg hleft hright
    exact ⟨inferInstance, ⟨(hpos _).1 h₀, (hpos _).1 h₁⟩⟩
  exact hresult.2

/-- lem:scalars. Repeated S6 addition first at 1/n and then at k/n. -/
theorem scalar_left_rational (P : SequentialProduct J)
    (hscale : ∀ a : J, IsEffect a → ∀ q ∈ Set.Icc (0 : ℝ) 1, IsEffect (q • a))
    (a : J) (ha : IsEffect a) (q : ℚ) (hq : q ∈ Set.Icc 0 1) :
    P.sp ((q : ℝ) • (1 : J)) a = (q : ℝ) • a := by
  let r (k : ℕ) : ℝ := (k : ℝ) / (q.den : ℝ)
  have hd : 0 < (q.den : ℝ) := Nat.cast_pos.mpr q.den_pos
  have hr (k : ℕ) (hk : k ≤ q.den) : r k ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hd.le, (div_le_one hd).2 (Nat.cast_le.mpr hk)⟩
  have hr_add (x : J) (k : ℕ) : r (k + 1) • x = r k • x + r 1 • x := by
    simp [r, Nat.cast_add, add_div, add_smul]
  have hr_den : r q.den = 1 := div_self hd.ne'
  have hmultiple (b x : J) (hb : IsEffect b) (hx : IsEffect x)
      (hc : Compatible P.sp b (r 1 • x)) :
      ∀ k : ℕ, k ≤ q.den → Compatible P.sp b (r k • x) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hz := zero_unit P b b hb hb
      simp [r, Compatible, hz.1, hz.2.1]
    | succ k ih =>
      intro hk
      have he := hscale x hx _ (hr (k + 1) hk)
      rw [hr_add] at he ⊢
      exact P.S6_sum b _ _ hb (hscale x hx _ (hr k (Nat.le_of_succ_le hk)))
        (hscale x hx _ (hr 1 q.den_pos)) he (ih (Nat.le_of_succ_le hk)) hc
  have hself (x : J) (hx : IsEffect x) : Compatible P.sp (r 1 • x) x := by
    have h := hmultiple (r 1 • x) x (hscale x hx _ (hr 1 q.den_pos)) hx rfl q.den le_rfl
    simpa only [hr_den, one_smul] using h
  have hone : IsEffect (1 : J) := ⟨⟨1, EuclideanJordanAlgebra.one_mul _⟩, ⟨0, by simp⟩⟩
  have hcompl : IsEffect (1 - a) := ⟨ha.2, by simpa [Below] using ha.1⟩
  have hcomm : Compatible P.sp a (r 1 • (1 : J)) := by
    have hca := P.S6_compl _ _ (hscale _ hcompl _ (hr 1 q.den_pos)) hcompl (hself _ hcompl)
    rw [sub_sub_cancel] at hca
    have hadd : r 1 • a + r 1 • (1 - a) = r 1 • (1 : J) := by
      rw [← smul_add, add_comm a, sub_add_cancel]
    rw [← hadd]
    exact P.S6_sum a _ _ ha (hscale _ ha _ (hr 1 q.den_pos))
      (hscale _ hcompl _ (hr 1 q.den_pos))
      (by rw [hadd]; exact hscale _ hone _ (hr 1 q.den_pos)) (hself a ha).symm hca.symm
  have hnum : (q.num : ℝ) = (q.num.toNat : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq.1)).symm
  have hqval : (q : ℝ) = r q.num.toNat := by
    simp only [Rat.cast_def, hnum, r]
  have hk : q.num.toNat ≤ q.den := by
    have hqle : (q : ℝ) ≤ 1 := by exact_mod_cast hq.2
    rw [hqval] at hqle
    exact Nat.cast_le.mp ((div_le_one hd).mp hqle)
  have hright := (leftMap_spec P a ha).1
  have he : IsEffect ((q : ℝ) • (1 : J)) := by
    rw [hqval]
    exact hscale _ hone _ (hr _ hk)
  calc
    P.sp ((q : ℝ) • (1 : J)) a = P.sp a ((q : ℝ) • (1 : J)) := by
      rw [hqval]
      exact (hmultiple a 1 ha hone hcomm _ hk).symm
    _ = leftMap P a ((q : ℝ) • (1 : J)) := (hright _ he).symm
    _ = (q : ℝ) • P.sp a 1 := by rw [map_smul, hright _ hone]
    _ = (q : ℝ) • a := by rw [(zero_unit P a a ha ha).2.2.1]

/-- lem:scalars. Extend the rational identity to the closed scalar interval by S2. -/
theorem scalar_left_real (P : SequentialProduct J)
    (hscale : ∀ a : J, IsEffect a → ∀ q ∈ Set.Icc (0 : ℝ) 1, IsEffect (q • a))
    (hrat : ∀ (a : J), IsEffect a → ∀ q : ℚ, q ∈ Set.Icc 0 1 →
      P.sp ((q : ℝ) • (1 : J)) a = (q : ℝ) • a)
    (a : J) (ha : IsEffect a) (q : ℝ) (hq : q ∈ Set.Icc 0 1) :
    P.sp (q • (1 : J)) a = q • a := by
  classical
  have hunit : (1 : J) * (1 : J) = 1 := by
    exact EuclideanJordanAlgebra.one_mul (1 : J)
  have hposScale (c : ℝ) (hc : 0 ≤ c) (x : J) (hx : Positive x) :
      Positive (c • x) := by
    obtain ⟨v, hv⟩ := hx
    refine ⟨Real.sqrt c • v, ?_⟩
    calc
      (Real.sqrt c • v) * (Real.sqrt c • v) =
          Real.sqrt c • (Real.sqrt c • (v * v)) := by
            rw [smul_mul_assoc, mul_smul_comm]
      _ = c • x := by rw [hv, smul_smul, Real.mul_self_sqrt hc]
  have hunitPos : Positive (1 : J) := ⟨1, hunit⟩
  have hposScalar (c : ℝ) (hc : 0 ≤ c) : Positive (c • (1 : J)) :=
    hposScale c hc 1 hunitPos
  have hconeadd {x y : J} (hx : Positive x) (hy : Positive y) :
      Positive (x + y) := by
    apply (square_cone_selfdual (x + y)).2
    intro z hz
    rw [inner_add_left]
    exact add_nonneg ((square_cone_selfdual x).1 hx z hz)
      ((square_cone_selfdual y).1 hy z hz)
  have hzero : Positive (0 : J) := by
    simpa using hposScalar 0 (by norm_num)
  have hone : IsEffect (1 : J) := by
    refine ⟨hunitPos, ?_⟩
    simpa [Below] using hzero
  have hunitBound (c : ℝ) :
      0 ≤ |c| ∧ Below (-|c| • (1 : J)) (c • (1 : J)) ∧
        Below (c • (1 : J)) (|c| • (1 : J)) := by
    refine ⟨abs_nonneg c, ?_, ?_⟩
    · change Positive (c • (1 : J) - (-(|c|) • (1 : J)))
      have heq : c • (1 : J) - (-(|c|) • (1 : J)) =
          (c + |c|) • (1 : J) := by
        rw [← sub_smul]
        congr 1
        ring
      rw [heq]
      apply hposScalar
      linarith [neg_le_abs c]
    · change Positive ((|c|) • (1 : J) - c • (1 : J))
      have heq : (|c|) • (1 : J) - c • (1 : J) =
          (|c| - c) • (1 : J) := by rw [← sub_smul]
      rw [heq]
      exact hposScalar _ (sub_nonneg.mpr (le_abs_self c))
  have hnormLe (x : J) (r : ℝ) (hr : 0 ≤ r)
      (hl : Below (-r • (1 : J)) x) (hu : Below x (r • (1 : J))) :
      ouNorm x ≤ r := by
    unfold ouNorm
    apply csInf_le
    · exact ⟨0, fun _ hs => hs.1⟩
    · exact ⟨hr, hl, hu⟩
  have hnormScalar (c : ℝ) : ouNorm (c • (1 : J)) ≤ |c| :=
    hnormLe _ _ (abs_nonneg c) (hunitBound c).2.1 (hunitBound c).2.2
  have habsBounds (c : ℝ) :
      Positive (|c| • (1 : J) + c • a) ∧
        Positive (|c| • (1 : J) - c • a) := by
    by_cases hc : 0 ≤ c
    · have hca := hposScale c hc a ha.1
      have hp1 := hposScalar c hc
      have hcomp := hposScale c hc (1 - a) ha.2
      constructor
      · simpa [abs_of_nonneg hc] using hconeadd hp1 hca
      · have heq : |c| • (1 : J) - c • a = c • (1 - a) := by
          rw [abs_of_nonneg hc]
          module
        rw [heq]
        exact hcomp
    · have hcneg : c ≤ 0 := le_of_not_ge hc
      have hk : 0 ≤ -c := by linarith
      have hcomp := hposScale (-c) hk (1 - a) ha.2
      have hp1 := hposScalar (-c) hk
      have hca := hposScale (-c) hk a ha.1
      constructor
      · have heq : |c| • (1 : J) + c • a = (-c) • (1 - a) := by
          rw [abs_of_nonpos hcneg]
          module
        rw [heq]
        exact hcomp
      · have heq : |c| • (1 : J) - c • a = (-c) • (1 : J) + (-c) • a := by
          rw [abs_of_nonpos hcneg]
          module
        rw [heq]
        exact hconeadd hp1 hca
  have hnonemptyDiff (x y : J) (hx : IsEffect x) (hy : IsEffect y) :
      {r : ℝ | 0 ≤ r ∧ Below (-r • (1 : J)) (x - y) ∧
        Below (x - y) (r • (1 : J))}.Nonempty := by
    refine ⟨1, by norm_num, ?_, ?_⟩
    · change Positive ((x - y) - ((-1 : ℝ) • (1 : J)))
      have heq : (x - y) - ((-1 : ℝ) • (1 : J)) = x + (1 - y) := by
        simp only [neg_one_smul]
        abel
      rw [heq]
      exact hconeadd hx.1 hy.2
    · change Positive ((1 : ℝ) • (1 : J) - (x - y))
      have heq : (1 : ℝ) • (1 : J) - (x - y) = (1 - x) + y := by
        simp only [one_smul]
        abel
      rw [heq]
      exact hconeadd hx.2 hy.1
  have hsmall (η : ℝ) (hη : 0 < η) :
      Positive (η • (1 : J) + (q • a - P.sp (q • (1 : J)) a)) ∧
      Positive (η • (1 : J) - (q • a - P.sp (q • (1 : J)) a)) := by
    obtain ⟨δ, hδ, hcont⟩ := P.S2 a ha (q • (1 : J))
      (hscale (1 : J) hone q hq) (η / 2) (by linarith)
    let ν := min δ (η / 2)
    have hν : 0 < ν := lt_min hδ (by linarith)
    have hνδ : ν ≤ δ := min_le_left _ _
    have hνη : ν ≤ η / 2 := min_le_right _ _
    have hchoose : ∃ r : ℚ, (r : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
        |q - (r : ℝ)| < ν := by
      by_cases hqone : q = 1
      · subst q
        refine ⟨1, by norm_num, ?_⟩
        simpa using hν
      · have hq_lt : q < 1 := lt_of_le_of_ne hq.2 hqone
        have hu : q < min (q + ν) 1 := lt_min (by linarith) hq_lt
        obtain ⟨r, hqr, hru⟩ := exists_rat_btwn hu
        have hrcc : (r : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
          refine ⟨le_trans hq.1 hqr.le, (hru.trans_le (min_le_right _ _)).le⟩
        have hruq : (r : ℝ) < q + ν := hru.trans_le (min_le_left _ _)
        have hdist : |(r : ℝ) - q| < ν := by
          rw [abs_of_pos (sub_pos.mpr hqr)]
          linarith
        have habs : |q - (r : ℝ)| = |(r : ℝ) - q| := by
          have heq : q - (r : ℝ) = -((r : ℝ) - q) := by ring
          rw [heq, abs_neg]
        exact ⟨r, hrcc, habs.trans_lt hdist⟩
    obtain ⟨r, hrcc, hρapprox⟩ := hchoose
    have hρsymm : |(r : ℝ) - q| = |q - (r : ℝ)| := by
      have heq : (r : ℝ) - q = -(q - (r : ℝ)) := by ring
      rw [heq, abs_neg]
    have hinputeq : (r : ℝ) • (1 : J) - q • (1 : J) =
        ((r : ℝ) - q) • (1 : J) := by rw [← sub_smul]
    have hinput : ouNorm ((r : ℝ) • (1 : J) - q • (1 : J)) < δ := by
      rw [hinputeq]
      exact lt_of_le_of_lt (hnormScalar ((r : ℝ) - q))
        (lt_of_lt_of_le (hρsymm ▸ hρapprox) hνδ)
    have hrEff : IsEffect ((r : ℝ) • (1 : J)) := hscale 1 hone (r : ℝ) hrcc
    have hclose := hcont ((r : ℝ) • (1 : J)) hrEff hinput
    have hrq : r ∈ Set.Icc (0 : ℚ) 1 := by
      refine ⟨(Rat.cast_nonneg (K := ℝ)).mp hrcc.1, ?_⟩
      apply (Rat.cast_le (K := ℝ)).mp
      simpa using hrcc.2
    have hratid := hrat a ha r hrq
    let y : J := P.sp (q • (1 : J)) a
    have hra : IsEffect ((r : ℝ) • a) := hscale a ha (r : ℝ) hrcc
    have hy : IsEffect y := P.closed (q • (1 : J)) a
      (hscale 1 hone q hq) ha
    have hclose' : ouNorm ((r : ℝ) • a - y) < η / 2 := by
      simpa [y, hratid] using hclose
    rcases exists_lt_of_csInf_lt (hnonemptyDiff ((r : ℝ) • a) y hra hy)
        (by simpa [ouNorm] using hclose') with ⟨t, ht, htlt⟩
    let ρ := |q - (r : ℝ)|
    let w := (q - (r : ℝ)) • a
    let z := (r : ℝ) • a - y
    let d := q • a - y
    have hρlt : ρ < η / 2 := by dsimp [ρ]; exact lt_of_lt_of_le hρapprox hνη
    have hrem : 0 ≤ η - ρ - t := by linarith
    have hwplus : Positive (ρ • (1 : J) + w) := by
      simpa [ρ, w] using (habsBounds (q - (r : ℝ))).1
    have hwminus : Positive (ρ • (1 : J) - w) := by
      simpa [ρ, w] using (habsBounds (q - (r : ℝ))).2
    have hzplus : Positive (t • (1 : J) + z) := by
      have hh := ht.2.1
      change Positive (z - ((-t) • (1 : J))) at hh
      simpa [neg_smul, sub_neg_eq_add, add_comm] using hh
    have hzminus : Positive (t • (1 : J) - z) := ht.2.2
    have hd : d = w + z := by
      dsimp [d, w, z]
      module
    have hprem : Positive ((η - ρ - t) • (1 : J)) := hposScalar _ hrem
    have heqplus : (ρ • (1 : J) + w) + (t • (1 : J) + z) +
        ((η - ρ - t) • (1 : J)) = η • (1 : J) + d := by
      rw [hd]
      module
    have heqminus : (ρ • (1 : J) - w) + (t • (1 : J) - z) +
        ((η - ρ - t) • (1 : J)) = η • (1 : J) - d := by
      rw [hd]
      module
    constructor
    · rw [← heqplus]
      exact hconeadd (hconeadd hwplus hzplus) hprem
    · rw [← heqminus]
      exact hconeadd (hconeadd hwminus hzminus) hprem
  let d := q • a - P.sp (q • (1 : J)) a
  have hpair (x : J) (hx : IsEffect x) : inner ℝ d x = 0 := by
    by_contra hne
    let c := inner ℝ d x
    have hcne : c ≠ 0 := by simpa [c] using hne
    have hcpos : 0 < |c| := abs_pos.mpr hcne
    let b := inner ℝ (1 : J) x
    have hb : 0 ≤ b := (square_cone_selfdual (1 : J)).1 hunitPos x hx.1
    let ε := |c| / (2 * (b + 1))
    have hε : 0 < ε := by
      dsimp [ε]
      exact div_pos hcpos (by positivity)
    obtain ⟨hp, hm⟩ := hsmall ε hε
    have hlo : -(ε * b) ≤ c := by
      have hh := (square_cone_selfdual (ε • (1 : J) + d)).1 hp x hx.1
      rw [inner_add_left, real_inner_smul_left] at hh
      dsimp [b, c] at hh ⊢
      linarith
    have hhi : c ≤ ε * b := by
      have hh := (square_cone_selfdual (ε • (1 : J) - d)).1 hm x hx.1
      rw [inner_sub_left, real_inner_smul_left] at hh
      dsimp [b, c] at hh ⊢
      linarith
    have habs : |c| ≤ ε * b := abs_le.mpr ⟨hlo, hhi⟩
    have hden : 0 < 2 * (b + 1) := by positivity
    have hbsmall : b < 2 * (b + 1) := by linarith
    have hmul : |c| * b < |c| * (2 * (b + 1)) :=
      mul_lt_mul_of_pos_left hbsmall hcpos
    have hlt : ε * b < |c| := by
      dsimp [ε]
      calc
        |c| / (2 * (b + 1)) * b = (|c| * b) / (2 * (b + 1)) := by ring
        _ < |c| := (div_lt_iff₀ hden).2 (by simpa using hmul)
    linarith
  let K : Submodule ℝ J :=
    { carrier := {x | inner ℝ d x = 0}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        change inner ℝ d (x + y) = 0
        rw [inner_add_right, hx, hy, add_zero]
      smul_mem' := by
        intro r x hx
        change inner ℝ d (r • x) = 0
        rw [real_inner_smul_right, hx]
        simp }
  have heffSpan : Submodule.span ℝ {x : J | IsEffect x} = ⊤ :=
    (SequentialRules.span (J := J)).2
  have hspanK : Submodule.span ℝ {x : J | IsEffect x} ≤ K := by
    apply Submodule.span_le.mpr
    intro x hx
    exact hpair x hx
  have hdK : d ∈ K := hspanK (by rw [heffSpan]; exact Submodule.mem_top)
  change inner ℝ d d = 0 at hdK
  have hd0 : d = 0 := inner_self_eq_zero.mp hdK
  have heq : q • a = P.sp (q • (1 : J)) a := sub_eq_zero.mp hd0
  exact heq.symm

/-- lem:scalars. S5 at a compatible scalar gives first-slot homogeneity. -/
theorem scalar_first_slot (P : SequentialProduct J)
    (hscale : ∀ a : J, IsEffect a → ∀ q ∈ Set.Icc (0 : ℝ) 1, IsEffect (q • a))
    (a : J) (ha : IsEffect a) (q : ℝ) (hq : q ∈ Set.Icc 0 1)
    (hcompat : Compatible P.sp a (q • (1 : J)))
    (hleft : leftMap P (q • (1 : J)) = q • ContinuousLinearMap.id ℝ J) :
    leftMap P (q • a) = q • leftMap P a := by
  have hone : IsEffect (1 : J) := by
    refine ⟨⟨1, EuclideanJordanAlgebra.one_mul (1 : J)⟩, ?_⟩
    change Positive ((1 : J) - 1)
    rw [sub_self]
    exact ⟨0, by simp⟩
  have hqone : IsEffect (q • (1 : J)) := hscale 1 hone q hq
  have hqa : IsEffect (q • a) := hscale a ha q hq
  have hspecOne := (leftMap_spec P (q • (1 : J)) hqone).1
  have hspecA := (leftMap_spec P a ha).1
  have hscalar (b : J) (hb : IsEffect b) :
      P.sp (q • (1 : J)) b = q • b := by
    rw [← hspecOne b hb, hleft]
    simp
  have hleftprod : P.sp a (q • (1 : J)) = q • a := by
    calc
      P.sp a (q • (1 : J)) = P.sp (q • (1 : J)) a := hcompat
      _ = q • a := hscalar a ha
  have hprod (b : J) (hb : IsEffect b) :
      P.sp (q • a) b = q • P.sp a b := by
    calc
      P.sp (q • a) b = P.sp (P.sp a (q • (1 : J))) b := by rw [hleftprod]
      _ = P.sp a (P.sp (q • (1 : J)) b) := (P.S5 a (q • (1 : J)) b ha hqone hb hcompat).symm
      _ = P.sp a (q • b) := by rw [hscalar b hb]
      _ = leftMap P a (q • b) := (hspecA (q • b) (hscale b hb q hq)).symm
      _ = q • leftMap P a b := by simp
      _ = q • P.sp a b := by rw [hspecA b hb]
  have huniq := (leftMap_spec P (q • a) hqa).2.2
  apply Eq.symm
  apply huniq
  intro b hb
  change q • leftMap P a b = P.sp (q • a) b
  rw [hspecA b hb]
  exact (hprod b hb).symm

/-- lem:scalars. Convert effect agreement to equality of left maps. -/
theorem scalars (P : SequentialProduct J) (a : J) (ha : IsEffect a) (q : ℝ) (hq : q ∈ Set.Icc 0 1) : Compatible P.sp a (q • (1 : J)) ∧ leftMap P (q • (1 : J)) = q • ContinuousLinearMap.id ℝ J ∧ leftMap P (q • a) = q • leftMap P a := by
  have h1 : IsEffect (1 : J) := by
    refine ⟨⟨1, EuclideanJordanAlgebra.one_mul _⟩, ?_⟩
    change Positive ((1 : J) - 1)
    rw [sub_self]
    exact ⟨0, by simp⟩
  have hq1 := scalar_effect 1 h1 q hq
  have heval := scalar_left_real P scalar_effect (scalar_left_rational P scalar_effect)
  have hcompat : Compatible P.sp a (q • (1 : J)) := by
    change P.sp a (q • (1 : J)) = P.sp (q • (1 : J)) a
    rw [heval a ha q hq, ← (linear_extension P a ha).1 _ hq1, map_smul,
      (linear_extension P a ha).1 _ h1, (zero_unit P a 1 ha h1).2.2.1]
  have hleft : leftMap P (q • (1 : J)) = q • ContinuousLinearMap.id ℝ J := by
    symm
    apply (linear_extension P (q • (1 : J)) hq1).2.2
    intro b hb
    exact (heval b hb q hq).symm
  exact ⟨hcompat, hleft, scalar_first_slot P scalar_effect a ha q hq hcompat hleft⟩


end SequentialRules.Split
