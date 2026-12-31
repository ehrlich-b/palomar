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

theorem spin_frame_group_exponential_axis (P : SequentialProduct J) {d : ℕ} (M : SpinModel J d) (hd : 2 ≤ d) (v : sphere d) :
    ∃ O : ℝ → (Vec d →L[ℝ] Vec d), ∀ s : ℝ, ∀ y : J,
      M.equiv (coneTheta P (frameElement M v.val (Real.exp s) 1) y) =
        ((M.equiv y).1, O s (M.equiv y).2) := by
  classical
  let atom (w : Vec d) : J := M.equiv.symm (spinAtom w)
  let D (w : Vec d) (r l : ℝ) : J := r • atom w + l • atom (-w)
  let ev (w : Vec d) : J →ₗ[ℝ] ℝ :=
    (LinearMap.fst ℝ ℝ (Vec d) + (innerSL ℝ w).toLinearMap.comp
      (LinearMap.snd ℝ ℝ (Vec d))).comp M.equiv.toLinearMap
  have ev_apply (w : Vec d) (z : J) : ev w z = (M.equiv z).1 + inner ℝ w (M.equiv z).2 := rfl
  have atom_map (w : Vec d) : M.equiv (atom w) = spinAtom w := M.equiv.apply_symm_apply _
  have self_inner {w : Vec d} (hw : ‖w‖ = 1) : inner ℝ w w = 1 := by
    simp [hw]
  have ev_one (w : Vec d) : ev w 1 = 1 := by simp [ev_apply, M.unit, spinUnit]
  have ev_atom {w : Vec d} (hw : ‖w‖ = 1) : ev w (atom w) = 1 := by
    norm_num [ev_apply, atom_map, spinAtom, real_inner_smul_right, hw]
  have ev_opp {w : Vec d} (hw : ‖w‖ = 1) : ev w (atom (-w)) = 0 := by
    norm_num [ev_apply, atom_map, spinAtom, real_inner_smul_right, hw]
  have ev_diag {w : Vec d} (hw : ‖w‖ = 1) (r l : ℝ) : ev w (D w r l) = r := by
    simp [D, ev_atom hw, ev_opp hw]
  have sum_atom (w : Vec d) : atom w + atom (-w) = 1 := by
    apply M.equiv.injective
    rw [map_add, atom_map, atom_map, M.unit]
    apply Prod.ext
    · norm_num [spinAtom, spinUnit]
    · simp [spinAtom, spinUnit, smul_neg]
  have square_atom {w : Vec d} (hw : ‖w‖ = 1) : atom w * atom w = atom w := by
    apply M.equiv.injective
    rw [M.mul, atom_map]
    apply Prod.ext
    · norm_num [spinMul, spinAtom, norm_smul, hw]
    · simp only [spinMul, spinAtom, smul_smul]
      module
  have mul_atom_neg {w : Vec d} (hw : ‖w‖ = 1) : atom w * atom (-w) = 0 := by
    have h := congrArg (fun z : J => atom w * z) (sum_atom w)
    change atom w * (atom w + atom (-w)) = atom w * 1 at h
    rw [mul_add, square_atom hw, EuclideanJordanAlgebra.mul_comm (atom w) 1,
      EuclideanJordanAlgebra.one_mul] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  have diag_unit (w : Vec d) : D w 1 1 = 1 := by simpa [D] using sum_atom w
  have diag_mul {w : Vec d} (hw : ‖w‖ = 1) (r l u t : ℝ) :
      D w r l * D w u t = D w (r*u) (l*t) := by
    have hn : ‖-w‖ = 1 := by simpa using hw
    have hswap : atom (-w) * atom w = 0 :=
      (EuclideanJordanAlgebra.mul_comm _ _).trans (mul_atom_neg hw)
    simp only [D, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, square_atom hw,
      square_atom hn, mul_atom_neg hw, hswap, smul_smul, smul_zero, add_zero, zero_add]
    rw [mul_comm u r, mul_comm t l]
  have diag_sub (w : Vec d) (r l u t : ℝ) : D w r l - D w u t = D w (r-u) (l-t) := by
    simp only [D, sub_smul]
    abel
  have diag_pos {w : Vec d} (hw : ‖w‖ = 1) {r l : ℝ} (hr : 0 ≤ r) (hl : 0 ≤ l) :
      Positive (D w r l) := by
    refine ⟨D w (Real.sqrt r) (Real.sqrt l), ?_⟩
    rw [diag_mul hw, Real.mul_self_sqrt hr, Real.mul_self_sqrt hl]
  have diag_eff {w : Vec d} (hw : ‖w‖ = 1) {r l : ℝ}
      (hr : 0 ≤ r) (hl : 0 ≤ l) (hr' : r ≤ 1) (hl' : l ≤ 1) : IsEffect (D w r l) := by
    refine ⟨diag_pos hw hr hl, ?_⟩
    change Positive (1 - D w r l)
    rw [← diag_unit w, diag_sub]
    exact diag_pos hw (sub_nonneg.mpr hr') (sub_nonneg.mpr hl')
  have ev_pos {w : Vec d} (hw : ‖w‖ = 1) {z : J} (hz : Positive z) : 0 ≤ ev w z := by
    obtain ⟨y, rfl⟩ := hz
    have he : ev w (y * y) = ‖(M.equiv y).1 • w + (M.equiv y).2‖ ^ 2 := by
      rw [ev_apply, M.mul, ← real_inner_self_eq_norm_sq]
      simp only [spinMul, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, self_inner hw]
      rw [real_inner_comm (M.equiv y).2 w]
      ring
    rw [he]
    positivity
  have diag_smul (w : Vec d) (c r l : ℝ) : c • D w r l = D w (c*r) (c*l) := by
    simp only [D, smul_add, smul_smul]
  have ev_mul_atom {w : Vec d} (hw : ‖w‖ = 1) (z : J) :
      ev w (atom w * z) = ev w z := by
    simp only [ev_apply, M.mul, atom_map, spinAtom, spinMul, real_inner_smul_left,
      real_inner_smul_right, inner_add_right, self_inner hw]
    ring
  have ev_mul_diag {w : Vec d} (hw : ‖w‖ = 1) (r l : ℝ) (z : J) :
      ev w (D w r l * z) = r * ev w z := by
    have h := congrArg (fun u : J => ev w (u * z)) (sum_atom w)
    change ev w ((atom w + atom (-w)) * z) = ev w (1 * z) at h
    rw [add_mul, map_add, ev_mul_atom hw, EuclideanJordanAlgebra.one_mul] at h
    have he := add_left_cancel (h.trans (add_zero _).symm)
    simp [D, add_mul, smul_mul_assoc, ev_mul_atom hw, he, smul_eq_mul]
  have ev_Q {w : Vec d} (hw : ‖w‖ = 1) (r l : ℝ) (z : J) :
      ev w (Q (D w r l) z) = (r*r) * ev w z := by
    simp only [Q, map_sub, map_smul, smul_eq_mul, ev_mul_diag hw, diag_mul hw]
    ring
  -- The functional calculus on the two diagonal rays is pointwise.
  have cfc_diag {w : Vec d} (hw : ‖w‖ = 1) (f : ℝ → ℝ) (r l : ℝ) :
      cfc f (D w r l) = D w (f r) (f l) := by
    let x := D w r l
    let R := resolve x
    have sum_mul_atom (a : Fin R.n → ℝ) (i : Fin R.n) :
        (∑ j, a j • R.frame.p j) * R.frame.p i = a i • R.frame.p i := by
      rw [Finset.sum_mul, Finset.sum_eq_single i]
      · rw [smul_mul_assoc, R.frame.orthIdem.idem i]
      · intro j _ hji
        rw [smul_mul_assoc, R.frame.orthIdem.orth j i hji, smul_zero]
      · simp
    have heig (i : Fin R.n) : x * R.frame.p i = R.eigenvalue i • R.frame.p i := by
      nth_rw 1 [R.equation]
      exact sum_mul_atom R.eigenvalue i
    have hpoly : x*x = (r+l) • x - (r*l) • (1 : J) := by
      change D w r l * D w r l = (r+l) • D w r l - (r*l) • (1 : J)
      rw [diag_mul hw, ← diag_unit w, diag_smul, diag_smul, diag_sub]
      congr 1 <;> ring
    have hsq : x*x = ∑ i, (R.eigenvalue i * R.eigenvalue i) • R.frame.p i := by
      nth_rw 2 [R.equation]
      rw [Finset.mul_sum]
      simp only [mul_smul_comm, heig, smul_smul]
    have roots (i : Fin R.n) : R.eigenvalue i = r ∨ R.eigenvalue i = l := by
      have hx : (x*x) * R.frame.p i = (R.eigenvalue i * R.eigenvalue i) • R.frame.p i := by
        rw [hsq]
        exact sum_mul_atom (fun j => R.eigenvalue j * R.eigenvalue j) i
      have h := congrArg (fun z : J => z * R.frame.p i) hpoly
      change (x*x) * R.frame.p i = ((r+l) • x - (r*l) • (1 : J)) * R.frame.p i at h
      rw [hx, sub_mul, smul_mul_assoc, smul_mul_assoc, EuclideanJordanAlgebra.one_mul,
        heig, smul_smul, ← sub_smul] at h
      have hz := sub_eq_zero.mpr h
      rw [← sub_smul] at hz
      have hz' := (smul_eq_zero.mp hz).resolve_right (R.frame.primitive i).ne_zero
      have hp : (R.eigenvalue i - r) * (R.eigenvalue i - l) = 0 := by
        linear_combination hz'
      exact (mul_eq_zero.mp hp).imp sub_eq_zero.mp sub_eq_zero.mp
    let u := (f r - f l) / (r-l)
    let b := f l - u*l
    have hr : u*r + b = f r := by
      by_cases h : r = l
      · simp [u, b, h]
      · dsimp [u, b]
        field_simp [sub_ne_zero.mpr h]
        ring
    have hl : u*l + b = f l := by dsimp [b]; ring
    have hf (i : Fin R.n) : f (R.eigenvalue i) = u * R.eigenvalue i + b := by
      rcases roots i with h | h
      · rw [h, hr]
      · rw [h, hl]
    change (∑ i, f (R.eigenvalue i) • R.frame.p i) = _
    simp_rw [hf, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    rw [← R.equation, R.frame.complete]
    change u • D w r l + b • (1 : J) = _
    rw [← diag_unit w, diag_smul, diag_smul, mul_one, ← hr, ← hl]
    simp only [D, add_smul]
    abel
  have ev_sum (w : Vec d) (z : J) : ev w z + ev (-w) z = 2 * (M.equiv z).1 := by
    simp only [ev_apply, inner_neg_left]
    ring
  -- Every spatial vector has a unit direction, including a choice of direction at zero.
  have axis (u : Vec d) : ∃ w : Vec d, ‖w‖ = 1 ∧ u = ‖u‖ • w := by
    by_cases hu : u = 0
    · subst u
      let : Nonempty (Fin d) := ⟨⟨0, zero_lt_two.trans_le hd⟩⟩
      obtain ⟨w, hw⟩ := exists_norm_eq (Vec d) zero_le_one
      exact ⟨w, hw, by simp⟩
    · refine ⟨‖u‖⁻¹ • u, norm_smul_inv_norm (𝕜 := ℝ) hu, ?_⟩
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu), one_smul]
  have cone_bound {z : J} (hz : Positive z) : ‖(M.equiv z).2‖ ≤ (M.equiv z).1 := by
    obtain ⟨u, hu, he⟩ := axis (M.equiv z).2
    have hn : ‖-u‖ = 1 := by simpa using hu
    have h := ev_pos hn hz
    rw [ev_apply, inner_neg_left, he, real_inner_smul_right, self_inner hu, mul_one] at h
    exact sub_nonneg.mp (by simpa only [sub_eq_add_neg] using h)
  have pos_eq_zero {w : Vec d} {z : J} (hz : Positive z) (hp : ev w z = 0)
      (hq : ev (-w) z = 0) : z = 0 := by
    have h : (M.equiv z).1 = 0 := by linarith only [ev_sum w z, hp, hq]
    have h₂ := norm_eq_zero.mp (le_antisymm ((cone_bound hz).trans_eq h) (norm_nonneg _))
    apply M.equiv.injective
    rw [map_zero]
    exact Prod.ext h h₂
  have atom_eff {w : Vec d} (hw : ‖w‖ = 1) : IsEffect (atom w) := by
    simpa [D] using diag_eff hw (r := 1) (l := 0) zero_le_one le_rfl le_rfl zero_le_one
  have scaled_atom_eff {w : Vec d} (hw : ‖w‖ = 1) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
      IsEffect (r • atom w) := by
    simpa [D] using diag_eff hw hr (l := 0) le_rfl hr' zero_le_one
  have left_unit {a : J} (ha : IsEffect a) : leftMap P a 1 = a := by
    have h0 : IsEffect (0 : J) := by
      simpa [D] using diag_eff v.property (r := 0) (l := 0) le_rfl le_rfl zero_le_one zero_le_one
    have h1 : IsEffect (1 : J) := by
      rw [← diag_unit v.val]
      exact diag_eff v.property zero_le_one zero_le_one le_rfl le_rfl
    have hz : P.sp a 0 = 0 := by rw [← (leftMap_spec P a ha).1 _ h0, map_zero]
    have hc : Compatible P.sp a 0 := hz.trans (P.S4 a 0 ha h0 hz).symm
    have hu := P.S6_compl a 0 ha h0 hc
    rw [(leftMap_spec P a ha).1 1 h1]
    exact (by simpa only [Compatible, sub_zero] using hu : P.sp a 1 = P.sp 1 a).trans
      (P.S3 a ha)
  -- Complementary atoms commute, and their product is below each of them.
  have left_opp {w : Vec d} (hw : ‖w‖ = 1) : leftMap P (atom w) (atom (-w)) = 0 := by
    have hn : ‖-w‖ = 1 := by simpa using hw
    have hp := atom_eff hw
    have hq := atom_eff hn
    have hcomp : 1 - atom w = atom (-w) := (sub_eq_iff_eq_add.mpr ((add_comm _ _).trans (sum_atom w)).symm)
    have hc : Compatible P.sp (atom w) (atom (-w)) := hcomp ▸ P.S6_compl _ _ hp hp rfl
    have heq : leftMap P (atom w) (atom (-w)) = leftMap P (atom (-w)) (atom w) :=
      ((leftMap_spec P _ hp).1 _ hq).trans (hc.trans ((leftMap_spec P _ hq).1 _ hp).symm)
    let z := leftMap P (atom w) (atom (-w))
    have hz : Positive z := (leftMap_spec P _ hp).2.1 _ hq.1
    have below {a b : J} (ha : IsEffect a) (hb : IsEffect b) :
        Positive (a - leftMap P a b) := by
      have h := (leftMap_spec P a ha).2.1 (1 - b) hb.2
      rwa [map_sub, left_unit ha] at h
    have hz₁ : Positive (atom w - z) := below hp hq
    have hz₂ : Positive (atom (-w) - z) := by
      change Positive (atom (-w) - leftMap P (atom w) (atom (-w)))
      rw [heq]
      exact below hq hp
    apply pos_eq_zero hz
    · have h := ev_pos hw hz₂
      rw [map_sub, ev_opp hw] at h
      linarith [ev_pos hw hz]
    · have h := ev_pos hn hz₁
      rw [map_sub, show ev (-w) (atom w) = 0 by simpa only [neg_neg] using ev_opp hn] at h
      linarith [ev_pos hn hz]
  have scaled_opp {w : Vec d} (hw : ‖w‖ = 1) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
      leftMap P (r • atom w) (atom (-w)) = 0 := by
    have hn : ‖-w‖ = 1 := by simpa using hw
    have hq := atom_eff hn
    have hrp := scaled_atom_eff hw hr hr'
    have h : P.sp (atom (-w)) (r • atom w) = 0 := by
      rw [← (leftMap_spec P _ hq).1 _ hrp, map_smul]
      simp [show leftMap P (atom (-w)) (atom w) = 0 by simpa only [neg_neg] using left_opp hn]
    rw [(leftMap_spec P _ hrp).1 _ hq]
    exact P.S4 _ _ hq hrp h
  have scaled_self {w : Vec d} (hw : ‖w‖ = 1) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
      leftMap P (r • atom w) (atom w) = r • atom w := by
    have h := map_add (leftMap P (r • atom w)) (atom w) (atom (-w))
    rw [sum_atom w, left_unit (scaled_atom_eff hw hr hr'), scaled_opp hw hr hr', add_zero] at h
    exact h.symm
  have diag_left {w : Vec d} (hw : ‖w‖ = 1) {r l : ℝ}
      (hr : 0 ≤ r) (hl : 0 ≤ l) (hr' : r ≤ 1) (hl' : l ≤ 1) :
      leftMap P (D w r l) (atom w) = r • atom w := by
    have hn : ‖-w‖ = 1 := by simpa using hw
    have hp := atom_eff hw
    have hrp := scaled_atom_eff hw hr hr'
    have hlq := scaled_atom_eff hn hl hl'
    have ha := diag_eff hw hr hl hr' hl'
    have hpp : leftMap P (atom w) (atom w) = atom w := by
      simpa only [one_smul] using scaled_self hw zero_le_one le_rfl
    have hpr : Compatible P.sp (atom w) (r • atom w) := by
      unfold Compatible
      rw [← (leftMap_spec P _ hp).1 _ hrp, ← (leftMap_spec P _ hrp).1 _ hp, map_smul,
        hpp, scaled_self hw hr hr']
    have hpl : Compatible P.sp (atom w) (l • atom (-w)) := by
      unfold Compatible
      rw [← (leftMap_spec P _ hp).1 _ hlq, ← (leftMap_spec P _ hlq).1 _ hp, map_smul,
        left_opp hw, smul_zero]
      simpa only [neg_neg] using (scaled_opp hn hl hl').symm
    have h := P.S6_sum _ _ _ hp hrp hlq ha hpr hpl
    change P.sp (atom w) (D w r l) = P.sp (D w r l) (atom w) at h
    rw [← (leftMap_spec P _ hp).1 _ ha, ← (leftMap_spec P _ ha).1 _ hp] at h
    simpa [D, map_add, map_smul, hpp, left_opp hw] using h.symm
  -- A positive functional vanishing at one atom is proportional to evaluation
  -- at the other. Positivity on squares gives the vanishing on mixed products.
  have support {w : Vec d} (hw : ‖w‖ = 1) (F : J →ₗ[ℝ] ℝ)
      (hF : ∀ z, Positive z → 0 ≤ F z) (hzero : F (atom (-w)) = 0) (z : J) :
      F z = F (atom w) * ev w z := by
    let q := atom (-w)
    have hn : ‖-w‖ = 1 := by simpa using hw
    have hq : q*q = q := square_atom hn
    change F q = 0 at hzero
    have hline (t : ℝ) : 0 ≤ 2*t*F (q*z) + F (z*z) := by
      have h := hF ((t • q + z) * (t • q + z)) ⟨_, rfl⟩
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hq,
        EuclideanJordanAlgebra.mul_comm z q, map_add, map_smul, smul_eq_mul,
        hzero, mul_zero, zero_add] at h
      linarith
    have hprod : F (q*z) = 0 := by
      by_contra hnz
      let t := (-F (z*z) - 1) / (2 * F (q*z))
      have ht : 2*t*F (q*z) = -F (z*z) - 1 := by
        dsimp [t]
        field_simp [hnz]
      linarith [hline t, ht]
    have hsplit : z = (2 : ℝ) • (q*z) + ev w z • atom w - ev (-w) z • q := by
      apply M.equiv.injective
      rcases h : M.equiv z with ⟨α, β⟩
      simp only [q, map_sub, map_add, map_smul, M.mul, atom_map, ev_apply, h]
      apply Prod.ext
      · change α = 2 * ((1/2)*α + inner ℝ ((1/2 : ℝ) • (-w)) β) +
          (α + inner ℝ w β) * (1/2) - (α + inner ℝ (-w) β) * (1/2)
        simp only [real_inner_smul_left, inner_neg_left]
        ring
      · change β = (2 : ℝ) • ((1/2 : ℝ) • β + α • ((1/2 : ℝ) • (-w))) +
          (α + inner ℝ w β) • ((1/2 : ℝ) • w) - (α + inner ℝ (-w) β) • ((1/2 : ℝ) • (-w))
        rw [inner_neg_left]
        module
    have h := congrArg (fun y => F y) hsplit
    change F z = F ((2 : ℝ) • (q*z) + ev w z • atom w - ev (-w) z • q) at h
    simp only [map_sub, map_add, map_smul, smul_eq_mul, hprod, hzero, mul_zero,
      zero_add, sub_zero] at h
    exact h.trans (mul_comm _ _)
  have diag_flip (w : Vec d) (r l : ℝ) : D (-w) l r = D w r l := by
    simp [D, add_comm]
  have ev_left {w : Vec d} (hw : ‖w‖ = 1) {r l : ℝ}
      (hr : 0 ≤ r) (hl : 0 ≤ l) (hr' : r ≤ 1) (hl' : l ≤ 1) (z : J) :
      ev w (leftMap P (D w r l) z) = r * ev w z := by
    have hn : ‖-w‖ = 1 := by simpa using hw
    let L := leftMap P (D w r l)
    let F := (ev w).comp L.toLinearMap
    have hF (y : J) (hy : Positive y) : 0 ≤ F y :=
      ev_pos hw ((leftMap_spec P _ (diag_eff hw hr hl hr' hl')).2.1 _ hy)
    have hLq : L (atom (-w)) = l • atom (-w) := by
      change leftMap P (D w r l) (atom (-w)) = _
      rw [← diag_flip w r l, diag_left hn hl hr hl' hr']
    have hzero : F (atom (-w)) = 0 := by
      change ev w (L (atom (-w))) = 0
      simp [hLq, ev_opp hw]
    have hval : F (atom w) = r := by
      change ev w (leftMap P (D w r l) (atom w)) = r
      simp [diag_left hw hr hl hr' hl', ev_atom hw]
    have h := support hw F hF hzero z
    rw [hval] at h
    exact h
  -- Each diagonal coefficient is bounded by the order-unit norm.
  have diag_bound {w : Vec d} (hw : ‖w‖ = 1) {r l : ℝ} (hr : 0 ≤ r) (hl : 0 ≤ l) :
      max r l ≤ ouNorm (D w r l) := by
    have hn : ‖-w‖ = 1 := by simpa using hw
    let S : Set ℝ := {t | 0 ≤ t ∧ Below (-t • (1 : J)) (D w r l) ∧ Below (D w r l) (t • (1 : J))}
    change max r l ≤ sInf S
    have hm : max r l ∈ S := by
      have hmr := le_max_left r l
      have hml := le_max_right r l
      refine ⟨hr.trans hmr, ?_, ?_⟩
      · change Positive (D w r l - (-(max r l)) • (1 : J))
        rw [← diag_unit w, diag_smul, mul_one, diag_sub]
        exact diag_pos hw (by linarith) (by linarith)
      · change Positive ((max r l) • (1 : J) - D w r l)
        rw [← diag_unit w, diag_smul, mul_one, diag_sub]
        exact diag_pos hw (sub_nonneg.mpr hmr) (sub_nonneg.mpr hml)
    refine le_csInf ⟨_, hm⟩ ?_
    intro t ht
    have ht' : Positive (t • (1 : J) - D w r l) := ht.2.2
    have h := ev_pos hw ht'
    have h' := ev_pos hn ht'
    rw [← diag_flip w r l] at h'
    simp only [map_sub, map_smul, smul_eq_mul, ev_one, mul_one, ev_diag hw] at h
    simp only [map_sub, map_smul, smul_eq_mul, ev_one, mul_one, ev_diag hn] at h'
    exact max_le (sub_nonneg.mp h) (sub_nonneg.mp h')
  have Q_diag {w : Vec d} (hw : ‖w‖ = 1) (a b r l : ℝ) :
      Q (D w a b) (D w r l) = D w (a*a*r) (b*b*l) := by
    simp only [Q, diag_mul hw, diag_smul, diag_sub]
    congr 1 <;> ring
  let T (x : J) : J →ₗ[ℝ] J :=
    let b := inverseSqrt x
    ((2 : ℝ) • (jmulₗ J b).comp (jmulₗ J b) - jmulₗ J (b*b)).comp (coneLeft P x).toLinearMap
  have inv_sq {r : ℝ} (hr : 0 < r) : (Real.sqrt r)⁻¹ * (Real.sqrt r)⁻¹ * r = 1 := by
    field_simp [(Real.sqrt_pos.2 hr).ne']
    nlinarith only [Real.mul_self_sqrt hr.le]
  have compare {w : Vec d} (hw : ‖w‖ = 1) {r l : ℝ} (hr : 0 < r) (hl : 0 < l) :
      (∀ y, ev w (T (D w r l) y) = ev w y) ∧ T (D w r l) 1 = 1 := by
    let c := normalization (D w r l)
    have hc : 0 < c := zero_lt_one.trans_le (le_max_left _ _)
    have hc' : max r l ≤ c := (diag_bound hw hr.le hl.le).trans (le_max_right _ _)
    have scale_le (u : ℝ) (hu : u ≤ c) : c⁻¹ * u ≤ 1 := by
      rw [← div_eq_inv_mul]
      exact (div_le_one hc).mpr hu
    have hr₀ : 0 ≤ c⁻¹*r := mul_nonneg (inv_nonneg.mpr hc.le) hr.le
    have hl₀ : 0 ≤ c⁻¹*l := mul_nonneg (inv_nonneg.mpr hc.le) hl.le
    have hr₁ := scale_le r ((le_max_left r l).trans hc')
    have hl₁ := scale_le l ((le_max_right r l).trans hc')
    have hL (y : J) : coneLeft P (D w r l) y = c • leftMap P (D w (c⁻¹*r) (c⁻¹*l)) y := by
      change c • leftMap P (c⁻¹ • D w r l) y = _
      rw [diag_smul]
    have hB : inverseSqrt (D w r l) = D w (Real.sqrt r)⁻¹ (Real.sqrt l)⁻¹ :=
      cfc_diag hw (fun t => (Real.sqrt t)⁻¹) r l
    have cancel (u : ℝ) : c * (c⁻¹ * u) = u := by rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    constructor
    · intro y
      change ev w (Q (inverseSqrt (D w r l)) (coneLeft P (D w r l) y)) = _
      rw [hB, ev_Q hw, hL, map_smul, smul_eq_mul, ev_left hw hr₀ hl₀ hr₁ hl₁,
        ← mul_assoc c (c⁻¹*r), cancel, ← mul_assoc, inv_sq hr, one_mul]
    · change Q (inverseSqrt (D w r l)) (coneLeft P (D w r l) 1) = 1
      rw [hL, left_unit (diag_eff hw hr₀ hl₀ hr₁ hl₁), diag_smul, cancel, cancel,
        hB, Q_diag hw, inv_sq hr, inv_sq hl, diag_unit]
  let x (s : ℝ) := D v.val (Real.exp s) 1
  let O (s : ℝ) : Vec d →ₗ[ℝ] Vec d :=
    (LinearMap.snd ℝ ℝ (Vec d)).comp (M.equiv.toLinearMap.comp ((T (x s)).comp
      (M.equiv.symm.toLinearMap.comp (LinearMap.inr ℝ ℝ (Vec d)))))
  refine ⟨fun s => (O s).toContinuousLinearMap, ?_⟩
  intro s y
  have hx : frameElement M v.val (Real.exp s) 1 = x s := by
    simp only [x, D, atom, map_add, map_smul]
  change M.equiv (T (frameElement M v.val (Real.exp s) 1) y) = _
  rw [hx]
  have hp := compare v.property (Real.exp_pos s) zero_lt_one
  have hn : ‖-v.val‖ = 1 := by simpa using v.property
  have hq := compare hn zero_lt_one (Real.exp_pos s)
  rw [diag_flip] at hq
  apply Prod.ext
  · change (M.equiv (T (x s) y)).1 = (M.equiv y).1
    linarith only [ev_sum v.val (T (x s) y), ev_sum v.val y, hp.1 y, hq.1 y]
  · change (M.equiv (T (x s) y)).2 =
      (M.equiv (T (x s) (M.equiv.symm (0, (M.equiv y).2)))).2
    have hsplit : y = (M.equiv y).1 • (1 : J) + M.equiv.symm (0, (M.equiv y).2) := by
      apply M.equiv.injective
      rw [map_add, map_smul, M.unit, M.equiv.apply_symm_apply]
      apply Prod.ext
      · change (M.equiv y).1 = (M.equiv y).1 * 1 + 0
        simp
      · change (M.equiv y).2 = (M.equiv y).1 • (0 : Vec d) + (M.equiv y).2
        simp
    nth_rw 1 [hsplit]
    rw [map_add, map_smul, hp.2, map_add, map_smul, M.unit]
    change (M.equiv y).1 • (0 : Vec d) + _ = _
    simp
