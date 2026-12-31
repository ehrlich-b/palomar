module

public import SequentialRules.Lib.Established
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import EuclideanJordan.TraceForm


@[expose] public section

noncomputable section
open scoped BigOperators ComplexOrder
open EuclideanJordan

namespace SequentialRules.ProofSupply.spin_s5_helpers

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

def inFrame {d : ℕ} (v : Vec d) (p q : ℝ) : Spin d :=
  p • spinAtom v + q • spinAtom (-v)


/-- sec:spin-suff. Use collinearity from the existing
SpinCompatibility lemma, spectral expansion, and the cone bounds.
A scalar can use its partner's frame. There is no required sphere witness
when both factors are scalar. -/
theorem compatible_frame {d : ℕ} (A : AxisField d) (a b : Spin d)
    (ha : spinEffect a) (hb : spinEffect b)
    (hab : spinProduct A a b = spinProduct A b a)
    (hna : a.2 ≠ 0) (hnb : b.2 ≠ 0) :
    ∃ (v : Vec d) (p q r s : ℝ), ‖v‖ = 1 ∧
      p ∈ Set.Icc 0 1 ∧ q ∈ Set.Icc 0 1 ∧ r ∈ Set.Icc 0 1 ∧ s ∈ Set.Icc 0 1 ∧
      a = inFrame v p q ∧ b = inFrame v r s := by
  let v : Vec d := ‖a.2‖⁻¹ • a.2
  let p : ℝ := a.1 + ‖a.2‖
  let q : ℝ := a.1 - ‖a.2‖
  let z : ℝ := inner ℝ v b.2
  let r : ℝ := b.1 + z
  let s : ℝ := b.1 - z
  have hv : ‖v‖ = 1 := by
    simpa [v] using (spin_spectral a hna).1
  have hspec : a = (a.1 + ‖a.2‖) • spinAtom v +
      (a.1 - ‖a.2‖) • spinAtom (-v) := by
    simpa [v] using (spin_spectral a hna).2
  obtain ⟨t, hcol⟩ :=
    SpinCompatibility.compatible_implies_collinear A a b hb hna hnb hab
  have ht : t ≠ 0 := by
    intro ht
    rw [ht, zero_smul] at hcol
    exact hna hcol
  have hk : ‖a.2‖⁻¹ * t ≠ 0 :=
    mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hna)) ht
  have hvb : v = (‖a.2‖⁻¹ * t) • b.2 := by
    dsimp [v]
    calc
      ‖a.2‖⁻¹ • a.2 = ‖a.2‖⁻¹ • (t • b.2) :=
        congrArg (fun x : Vec d => ‖a.2‖⁻¹ • x) hcol
      _ = (‖a.2‖⁻¹ * t) • b.2 := by rw [smul_smul]
  have hbvec0 : b.2 = (‖a.2‖⁻¹ * t)⁻¹ • v := by
    rw [hvb, smul_smul, inv_mul_cancel₀ hk, one_smul]
  have hz : z = (‖a.2‖⁻¹ * t)⁻¹ := by
    dsimp [z]
    rw [hbvec0, real_inner_smul_right, real_inner_self_eq_norm_sq, hv]
    simp
  have hbvec : b.2 = z • v := by
    rw [hbvec0, ← hz]
  have hnormz : |z| = ‖b.2‖ := by
    rw [hbvec, norm_smul, Real.norm_eq_abs, hv, mul_one]
  have haL : ‖a.2‖ ≤ a.1 := by
    simpa [spinPositive] using ha.1
  have haU : ‖a.2‖ ≤ 1 - a.1 := by
    simpa [spinPositive, spinUnit] using ha.2
  have hbL : ‖b.2‖ ≤ b.1 := by
    simpa [spinPositive] using hb.1
  have hbU : ‖b.2‖ ≤ 1 - b.1 := by
    simpa [spinPositive, spinUnit] using hb.2
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := by
    constructor <;> dsimp [p] <;> nlinarith [norm_nonneg a.2]
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := by
    constructor <;> dsimp [q] <;> nlinarith [norm_nonneg a.2]
  have hza : |z| ≤ b.1 := by rw [hnormz]; exact hbL
  have hzb : |z| ≤ 1 - b.1 := by rw [hnormz]; exact hbU
  have hza' := abs_le.mp hza
  have hzb' := abs_le.mp hzb
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · dsimp [r]
      linarith [hza'.1]
    · dsimp [r]
      linarith [hzb'.2]
  have hs : s ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · dsimp [s]
      linarith [hza'.2]
    · dsimp [s]
      linarith [hzb'.1]
  have haeq : a = inFrame v p q := by
    simpa [inFrame, p, q] using hspec
  have hbeq : b = inFrame v r s := by
    apply Prod.ext
    · change b.1 = (b.1 + z) * (1 / 2 : ℝ) + (b.1 - z) * (1 / 2 : ℝ)
      ring
    · change b.2 = (b.1 + z) • ((1 / 2 : ℝ) • v) +
        (b.1 - z) • ((1 / 2 : ℝ) • (-v))
      rw [hbvec]
      simp only [smul_neg, smul_smul]
      module
  exact ⟨v, p, q, r, s, hv, hp, hq, hr, hs, haeq, hbeq⟩

/-- ax:S5. Scalar multiplication commutes with the spin
product in its second argument. In the first argument a positive rescaling
preserves the axis and log-ratio, and zero has its own scalar branch. -/
theorem scalar_associativity {d : ℕ} (A : AxisField d) (a b c : Spin d)
    (ha : spinEffect a) (hb : spinEffect b) (h : a.2 = 0 ∨ b.2 = 0) :
    spinProduct A a (spinProduct A b c) = spinProduct A (spinProduct A a b) c := by
  have hscaleSecond (x y : Spin d) (r : ℝ) :
      spinProduct A x (r • y) = r • spinProduct A x y := by
    by_cases hx : x.2 = 0
    · apply Prod.ext
      · simp [spinProduct, hx]
        ring
      · simp [spinProduct, hx, smul_smul]
        module
    · apply Prod.ext
      · simp [spinProduct, hx, Prod.smul_fst, Prod.smul_snd, inner_smul_right,
          inner_smul_left]
        ring
      · simp [spinProduct, hx, Prod.smul_fst, Prod.smul_snd, inner_smul_right,
          inner_smul_left, map_smul, smul_smul]
        module
  have hscaleFirst (x y : Spin d) (r : ℝ) (hr : 0 ≤ r) :
      spinProduct A (r • x) y = r • spinProduct A x y := by
    by_cases hr0 : r = 0
    · subst r
      simp [spinProduct]
    have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    have hnorm : ‖r • x.2‖ = r * ‖x.2‖ := by
      simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
    have haxis : ‖r • x.2‖⁻¹ • (r • x.2) = ‖x.2‖⁻¹ • x.2 := by
      by_cases hx0 : x.2 = 0
      · simp [hx0]
      · rw [hnorm, smul_smul]
        have hnx : ‖x.2‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
        congr 1
        field_simp [hrpos.ne', hnx]
    have hrot : spinRotation A (r • x) = spinRotation A x := by
      by_cases hx0 : x.2 = 0
      · simp [spinRotation, hx0]
      · have hcondiff :
            (x.2 = 0 ∨ x.1 ≤ ‖x.2‖) ↔
              ((r • x).2 = 0 ∨ (r • x).1 ≤ ‖(r • x).2‖) := by
          constructor
          · rintro (hz | hle)
            · left
              change r • x.2 = 0
              rw [hz]
              simp
            · right
              change r * x.1 ≤ ‖r • x.2‖
              rw [hnorm]
              exact mul_le_mul_of_nonneg_left hle hr
          · rintro (hz | hle)
            · left
              change r • x.2 = 0 at hz
              exact (smul_eq_zero.mp hz).resolve_left hrpos.ne'
            · right
              change r * x.1 ≤ ‖r • x.2‖ at hle
              rw [hnorm] at hle
              exact le_of_mul_le_mul_left hle hrpos
        by_cases hcond : x.2 = 0 ∨ x.1 ≤ ‖x.2‖
        · have hcond' := hcondiff.mp hcond
          unfold spinRotation
          rw [if_pos hcond, if_pos hcond']
        · have hcond' :
              ¬ ((r • x).2 = 0 ∨ (r • x).1 ≤ ‖(r • x).2‖) := by
            intro hh
            exact hcond (hcondiff.mpr hh)
          have hden : x.1 - ‖x.2‖ ≠ 0 := by
            have hlt : ‖x.2‖ < x.1 := lt_of_not_ge (by
              intro hh
              exact hcond (Or.inr hh))
            exact sub_ne_zero.mpr (ne_of_gt hlt)
          have hden' : r * x.1 - r * ‖x.2‖ ≠ 0 := by
            rw [← mul_sub]
            exact mul_ne_zero hrpos.ne' hden
          have hratio :
              (r * x.1 + ‖r • x.2‖) / (r * x.1 - ‖r • x.2‖) =
                (x.1 + ‖x.2‖) / (x.1 - ‖x.2‖) := by
            rw [hnorm]
            field_simp [hrpos.ne', hden, hden']
          unfold spinRotation
          rw [if_neg hcond, if_neg hcond']
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          rw [haxis, hratio]
    have hsqrt : Real.sqrt ((r * x.1) ^ 2 - ‖r • x.2‖ ^ 2) =
        r * Real.sqrt (x.1 ^ 2 - ‖x.2‖ ^ 2) := by
      rw [hnorm]
      have heq : (r * x.1) ^ 2 - (r * ‖x.2‖) ^ 2 =
          r ^ 2 * (x.1 ^ 2 - ‖x.2‖ ^ 2) := by ring
      rw [heq, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]
    by_cases hxzero : x.2 = 0
    · simp [spinProduct, hxzero, Prod.smul_fst, Prod.smul_snd, smul_smul]
    · apply Prod.ext
      · simp [spinProduct, hxzero, hr0, Prod.smul_fst, Prod.smul_snd, inner_smul_left]
        ring
      · simp [spinProduct, hxzero, hr0, Prod.smul_fst, Prod.smul_snd,
          haxis, hrot, hsqrt, inner_smul_left, smul_smul, map_smul]
        module
  rcases h with ha0 | hb0
  · have har : 0 ≤ a.1 := by
      have hh : ‖a.2‖ ≤ a.1 := ha.1
      simpa [ha0] using hh
    calc
      spinProduct A a (spinProduct A b c) = a.1 • spinProduct A b c := by
        simp [spinProduct, ha0]
      _ = spinProduct A (a.1 • b) c := (hscaleFirst b c a.1 har).symm
      _ = spinProduct A (spinProduct A a b) c := by
        congr 1
        simp [spinProduct, ha0]
  · have hbr : 0 ≤ b.1 := by
      have hh : ‖b.2‖ ≤ b.1 := hb.1
      simpa [hb0] using hh
    have hbform : b = (b.1, 0) := Prod.ext rfl hb0
    have hright : spinProduct A a b = b.1 • a := by
      have htmp : spinProduct A a (b.1, (0 : Vec d)) = b.1 • a := by
        by_cases ha0 : a.2 = 0
        · apply Prod.ext
          · simp [spinProduct, ha0]
            ring
          · simp [spinProduct, ha0]
        · apply Prod.ext
          · simp [spinProduct, ha0]
            ring
          · simp [spinProduct, ha0]
      rw [← hbform] at htmp
      exact htmp
    calc
      spinProduct A a (spinProduct A b c) = b.1 • spinProduct A a c := by
        rw [show spinProduct A b c = b.1 • c by simp [spinProduct, hb0]]
        exact hscaleSecond a c b.1
      _ = spinProduct A (b.1 • a) c := (hscaleFirst a c b.1 hbr).symm
      _ = spinProduct A (spinProduct A a b) c := by rw [hright]

/-- eq:spin-formula. The two frame rays are eigenvectors.
This calculation includes equal and zero coefficients. -/
theorem frame_pair_product {d : ℕ} (A : AxisField d) (v : Vec d) (hv : ‖v‖ = 1)
    (p q r s : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    spinProduct A (inFrame v p q) (inFrame v r s) = inFrame v (p * r) (q * s) := by
  have hvv : inner ℝ v v = 1 := by
    rw [real_inner_self_eq_norm_sq, hv]
    norm_num
  have hframe (c e : ℝ) : inFrame v c e = ((c + e) / 2, ((c - e) / 2) • v) := by
    apply Prod.ext
    · simp [inFrame, spinAtom]
      ring
    · change c • ((1 / 2 : ℝ) • v) + e • ((1 / 2 : ℝ) • (-v)) = ((c - e) / 2) • v
      rw [smul_smul, smul_smul, smul_neg, ← neg_smul, ← add_smul]
      congr 1
      ring
  by_cases hpq : p = q
  · subst q
    have hz : (inFrame v p p).2 = 0 := by
      rw [hframe]
      simp
    rw [spinProduct, if_pos hz, hframe p p, hframe r s, hframe (p * r) (p * s)]
    apply Prod.ext
    · simp
      ring
    · simp only [Prod.smul_snd]
      rw [smul_smul]
      congr 1
      ring
  · let x : ℝ := (p - q) / 2
    let y : ℝ := (r - s) / 2
    let α : ℝ := (p + q) / 2
    let γ : ℝ := (r + s) / 2
    have hx : x ≠ 0 := by
      dsimp [x]
      intro h
      apply hpq
      linarith
    have hv0 : v ≠ 0 := by
      intro h
      simp [h] at hv
    have hax : x • v ≠ 0 := smul_ne_zero hx hv0
    have hxnorm : ‖x • v‖ = |x| := by
      rw [norm_smul, Real.norm_eq_abs, hv, mul_one]
    let k : ℝ := ‖x • v‖⁻¹ * x
    have hk : k ^ 2 = 1 := by
      dsimp [k]
      rw [hxnorm]
      have habs : |x| ≠ 0 := abs_ne_zero.mpr hx
      field_simp
      nlinarith [sq_abs x]
    have huval : ‖x • v‖⁻¹ • (x • v) = k • v := by
      dsimp [k]
      rw [smul_smul]
    have hprojbase : inner ℝ (k • v) (y • v) = k * y := by
      calc
        inner ℝ (k • v) (y • v) = k * (y * inner ℝ v v) := by
          rw [real_inner_smul_left, real_inner_smul_right]
        _ = k * y := by simp only [hvv, mul_one]
    have hproj : (inner ℝ (‖x • v‖⁻¹ • (x • v)) (y • v)) •
        (‖x • v‖⁻¹ • (x • v)) = y • v := by
      rw [huval, hprojbase, smul_smul]
      congr 1
      calc
        k * y * k = y * k ^ 2 := by ring
        _ = y := by rw [hk]; ring
    have hinner : inner ℝ (x • v) (y • v) = x * y := by
      calc
        inner ℝ (x • v) (y • v) = x * (y * inner ℝ v v) := by
          rw [real_inner_smul_left, real_inner_smul_right]
        _ = x * y := by simp only [hvv, mul_one]
    have hpq_nonneg : 0 ≤ p * q := mul_nonneg hp hq
    have hroot : Real.sqrt (p * q) = Real.sqrt p * Real.sqrt q := by
      have hsq1 := Real.sq_sqrt hpq_nonneg
      have hsq2 : (Real.sqrt p * Real.sqrt q) ^ 2 = p * q := by
        rw [mul_pow, Real.sq_sqrt hp, Real.sq_sqrt hq]
      have hnonneg1 : 0 ≤ Real.sqrt (p * q) := Real.sqrt_nonneg _
      have hnonneg2 : 0 ≤ Real.sqrt p * Real.sqrt q :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      nlinarith
    have hdisc : α ^ 2 - ‖x • v‖ ^ 2 = p * q := by
      rw [hxnorm]
      dsimp [α, x]
      rw [sq_abs]
      ring
    have hrootdisc : Real.sqrt (α ^ 2 - ‖x • v‖ ^ 2) = Real.sqrt p * Real.sqrt q := by
      rw [hdisc]
      exact hroot
    rw [hframe p q, hframe r s, hframe (p * r) (q * s)]
    change spinProduct A (α, x • v) (γ, y • v) =
      ((p * r + q * s) / 2, ((p * r - q * s) / 2) • v)
    rw [spinProduct, if_neg hax]
    apply Prod.ext
    · dsimp only [Prod.fst, Prod.snd]
      rw [hinner]
      dsimp [α, γ, x, y]
      ring
    · dsimp only [Prod.fst, Prod.snd]
      rw [← smul_smul, hproj, hrootdisc]
      simp only [sub_self, map_zero, smul_zero, add_zero]
      simp only [smul_smul]
      dsimp [α, γ, x, y]
      rw [← add_smul]
      congr 1
      ring

/-- ax:S5. On the common transverse complement the geometric
means multiply, and the two exponentials have the same oriented generator.
If the larger eigenvalue changes sides, oddness of A restores the same
orientation. If a coefficient vanishes, the transverse part is zero. -/
theorem frame_left_maps_compose {d : ℕ} (A : AxisField d) (v : Vec d) (hv : ‖v‖ = 1)
    (p q r s : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (c : Spin d) :
    spinProduct A (inFrame v p q) (spinProduct A (inFrame v r s) c) =
      spinProduct A (inFrame v (p * r) (q * s)) c := by
  let m (a b : ℝ) := (a + b) / 2
  let n (a b : ℝ) := (a - b) / 2
  let R (u : Vec d) (a b : ℝ) := NormedSpace.exp ((Real.log a - Real.log b) • A.A u)
  let W (u : Vec d) (a b : ℝ) (w : Vec d) := Real.sqrt (a * b) • R u a b w
  have frame_fst (u : Vec d) (a b : ℝ) : (inFrame u a b).1 = m a b := by
    simp [inFrame, spinAtom, smul_eq_mul, m]
    ring
  have frame_snd (u : Vec d) (a b : ℝ) : (inFrame u a b).2 = n a b • u := by
    simp only [inFrame, spinAtom, Prod.snd_add, Prod.smul_snd, n]
    module
  let frameAction (u : Vec d) (a b : ℝ) (z : Spin d) : Spin d :=
    (m a b * z.1 + n a b * inner ℝ u z.2,
     (n a b * z.1 + m a b * inner ℝ u z.2) • u + W u a b (z.2 - inner ℝ u z.2 • u))
  -- First orient the axis toward the larger frame coefficient.
  have ordered (u : Vec d) (hu : ‖u‖ = 1) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
      (hab : b ≤ a) (z : Spin d) : spinProduct A (inFrame u a b) z = frameAction u a b z := by
    dsimp only [frameAction]
    rcases eq_or_lt_of_le hab with heq | hlt
    · subst b
      have hm : m a a = a := by dsimp [m]; ring
      have hn : n a a = 0 := by simp [n]
      have hR0 : R u a a = 1 := by
        dsimp only [R]
        rw [sub_self, zero_smul ℝ (A.A u), NormedSpace.exp_zero]
      have hz : (inFrame u a a).2 = 0 := by simp [frame_snd, hn]
      rw [spinProduct, if_pos hz]
      apply Prod.ext
      · simp [frame_fst, hm, hn, smul_eq_mul]
      · simp only [Prod.smul_snd, frame_fst, hm, hn, zero_mul, zero_add,
          W, Real.sqrt_mul_self ha, hR0, one_apply_eq_self]
        module
    · have hn : 0 < n a b := div_pos (sub_pos.mpr hlt) (by norm_num)
      have hnorm : ‖(inFrame u a b).2‖ = n a b := by
        simp [frame_snd, norm_smul, Real.norm_eq_abs, abs_of_pos hn, hu]
      have hz : (inFrame u a b).2 ≠ 0 :=
        norm_ne_zero_iff.mp (hnorm.symm ▸ hn.ne')
      have haxis : ‖(inFrame u a b).2‖⁻¹ • (inFrame u a b).2 = u := by
        rw [hnorm, frame_snd, smul_smul, inv_mul_cancel₀ (ne_of_gt hn), one_smul]
      have hsq : m a b ^ 2 - n a b ^ 2 = a * b := by dsimp [m, n]; ring
      have hW (w : Vec d) :
          Real.sqrt (a * b) • spinRotation A (inFrame u a b) w = W u a b w := by
        by_cases hb0 : b = 0
        · simp [W, hb0]
        · have hplus : m a b + n a b = a := by dsimp [m, n]; ring
          have hminus : m a b - n a b = b := by dsimp [m, n]; ring
          have hm : n a b < m a b := by
            rw [← sub_pos, hminus]
            exact lt_of_le_of_ne hb (Ne.symm hb0)
          have hreg : ¬ ((inFrame u a b).2 = 0 ∨ (inFrame u a b).1 ≤ ‖(inFrame u a b).2‖) := by
            rw [frame_fst, hnorm]
            exact not_or.mpr ⟨hz, not_le.mpr hm⟩
          rw [spinRotation, if_neg hreg, haxis, frame_fst, hnorm, hplus, hminus,
            Real.log_div (ne_of_gt (hb.trans_lt hlt)) hb0]
      rw [spinProduct, if_neg hz]
      dsimp only
      rw [haxis, frame_fst, hnorm, hsq, hW, frame_snd, real_inner_smul_left]
      congr 1
      module
  have action (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (z : Spin d) :
      spinProduct A (inFrame v a b) z = frameAction v a b z := by
    by_cases hab : b ≤ a
    · exact ordered v hv a b ha hb hab z
    · have hflip : inFrame v a b = inFrame (-v) b a := by
        simp [inFrame, add_comm]
      rw [hflip, ordered (-v) (by simpa only [norm_neg] using hv) b a hb ha (le_of_not_ge hab) z]
      have hm : m b a = m a b := by dsimp [m]; ring
      have hn : n b a = -n a b := by dsimp [n]; ring
      have hR : R (-v) b a = R v a b := by
        simp only [R, A.odd v hv, smul_neg, ← neg_smul, neg_sub]
      have hW (w : Vec d) : W (-v) b a w = W v a b w := by
        simp only [W, hR, mul_comm b a]
      simp only [frameAction, hm, hn, inner_neg_left, neg_mul, mul_neg, neg_neg, ← neg_add,
        neg_smul_neg, hW]
  -- Use the two frame coordinates and the transverse component of a spin.
  let Y (z : Spin d) := inner ℝ v z.2
  let P (z : Spin d) := z.2 - Y z • v
  have hvv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have orth (a b : ℝ) (z : Spin d) : inner ℝ v (W v a b (P z)) = 0 := by
    rw [real_inner_comm (W v a b (P z)) v]
    simp only [W, R, real_inner_smul_left,
      SpinCompatibility.exp_inner (A.A v) (A.skew v hv) v (A.fixes v hv),
      P, inner_sub_left, hvv, mul_one, Y, real_inner_comm v z.2, sub_self, mul_zero]
  have coordinates (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (z : Spin d) :
      let out := spinProduct A (inFrame v a b) z
      out.1 + Y out = a * (z.1 + Y z) ∧
      out.1 - Y out = b * (z.1 - Y z) ∧
      P out = W v a b (P z) := by
    dsimp only
    rw [action a b ha hb z]
    let x := m a b * z.1 + n a b * Y z
    let y := n a b * z.1 + m a b * Y z
    let w := W v a b (P z)
    change x + Y (x, y • v + w) = _ ∧ x - Y (x, y • v + w) = _ ∧ P (x, y • v + w) = w
    have hy : Y (x, y • v + w) = y := by
      change inner ℝ v (y • v + w) = y
      rw [inner_add_right, real_inner_smul_right, hvv, mul_one, orth a b z, add_zero]
    rw [hy]
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [x, y, m, n]; ring
    · dsimp only [x, y, m, n]; ring
    · change y • v + w - Y (x, y • v + w) • v = w
      rw [hy, add_sub_cancel_left]
  have coord_ext {x y : Spin d} (hplus : x.1 + Y x = y.1 + Y y)
      (hminus : x.1 - Y x = y.1 - Y y) (hperp : P x = P y) : x = y := by
    have hy : Y x = Y y := by linarith only [hplus, hminus]
    apply Prod.ext
    · linarith only [hplus, hminus]
    · change x.2 - Y x • v = y.2 - Y y • v at hperp
      rw [hy] at hperp
      exact sub_left_inj.mp hperp
  have transverse (w : Vec d) : W v p q (W v r s w) = W v (p * r) (q * s) w := by
    dsimp only [W]
    rw [map_smul, smul_smul, ← Real.sqrt_mul (mul_nonneg hp hq),
      show (p * q) * (r * s) = (p * r) * (q * s) by ring]
    by_cases hz : (p * r) * (q * s) = 0
    · simp [hz]
    · obtain ⟨hpr, hqs⟩ := mul_ne_zero_iff.mp hz
      obtain ⟨hp0, hr0⟩ := mul_ne_zero_iff.mp hpr
      obtain ⟨hq0, hs0⟩ := mul_ne_zero_iff.mp hqs
      have hcomm (x y : ℝ) : Commute (x • A.A v) (y • A.A v) := by
        show (x • A.A v) * (y • A.A v) = (y • A.A v) * (x • A.A v)
        apply ContinuousLinearMap.ext
        intro z
        simp only [mul_apply_eq_comp, smul_apply, map_smul, smul_smul, mul_comm x y]
      have hlog : (Real.log p - Real.log q) + (Real.log r - Real.log s) =
          Real.log (p * r) - Real.log (q * s) := by
        rw [Real.log_mul hp0 hr0, Real.log_mul hq0 hs0]
        ring
      have hsum : (Real.log p - Real.log q) • A.A v + (Real.log r - Real.log s) • A.A v =
          (Real.log (p * r) - Real.log (q * s)) • A.A v :=
        (add_smul _ _ (A.A v)).symm.trans (congrArg (fun t : ℝ => t • A.A v) hlog)
      have hexp := NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)
        (hcomm (Real.log p - Real.log q) (Real.log r - Real.log s))
        (by rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)
        (by rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)
      dsimp only [R]
      rw [← hsum, hexp, mul_apply_eq_comp]
  obtain ⟨hrPlus, hrMinus, hrPerp⟩ := coordinates r s hr hs c
  obtain ⟨hpPlus, hpMinus, hpPerp⟩ := coordinates p q hp hq (spinProduct A (inFrame v r s) c)
  obtain ⟨hprPlus, hprMinus, hprPerp⟩ := coordinates (p * r) (q * s)
    (mul_nonneg hp hr) (mul_nonneg hq hs) c
  apply coord_ext
  · rw [hpPlus, hrPlus, hprPlus, mul_assoc]
  · rw [hpMinus, hrMinus, hprMinus, mul_assoc]
  · rw [hpPerp, hrPerp, hprPerp, transverse]

/-- ax:S5. Compatible products are composition of the left maps. -/
theorem spin_s5 {d : ℕ} (A : AxisField d) (a b c : Spin d) (ha : spinEffect a) (hb : spinEffect b) (hc : spinEffect c) (hab : spinProduct A a b = spinProduct A b a) : spinProduct A a (spinProduct A b c) = spinProduct A (spinProduct A a b) c := by
  by_cases h : a.2 = 0 ∨ b.2 = 0
  · exact scalar_associativity A a b c ha hb h
  · obtain ⟨v, p, q, r, s, hv, hp, hq, hr, hs, rfl, rfl⟩ :=
      compatible_frame A a b ha hb hab (not_or.mp h).1 (not_or.mp h).2
    rw [frame_pair_product A v hv p q r s hp.1 hq.1]
    exact frame_left_maps_compose A v hv p q r s hp.1 hq.1 hr.1 hs.1 c


end SequentialRules.ProofSupply.spin_s5_helpers
