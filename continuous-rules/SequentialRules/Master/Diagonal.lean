module

public import SequentialRules.Split.Foundation.FrameCalculus
public import SequentialRules.Lib.Geometry


@[expose] public section

noncomputable section
open scoped BigOperators
open EuclideanJordan
namespace SequentialRules.Master

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

theorem cos_left_composition (P : SequentialProduct J) {n : ℕ} (F : COS J n)
    (a b : J) (ha : IsEffect a) (hb : IsEffect b)
    (hia : StrictPositive a) (hib : StrictPositive b)
    (hfa : Diagonal F.p a) (hfb : Diagonal F.p b) :
    StrictPositive (a * b) ∧ leftMap P (a * b) = (leftMap P a).comp (leftMap P b) := by
  classical
  let d (r : Fin n → ℝ) : J := ∑ i, r i • F.p i
  have hd_one : d (fun _ => 1) = 1 := by
    simpa [d] using F.complete
  have hd_sub (r s : Fin n → ℝ) : d r - d s = d (fun i => r i - s i) := by
    simp only [d, sub_smul, Finset.sum_sub_distrib]
  have hd_const (t : ℝ) : d (fun _ => t) = t • (1 : J) := by
    rw [← F.complete, Finset.smul_sum]
  have hp_mul (i : Fin n) (r : Fin n → ℝ) : F.p i * d r = r i • F.p i := by
    change F.p i * (∑ j, r j • F.p j) = _
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [mul_smul_comm, F.idem i]
    · intro j _ hj
      rw [mul_smul_comm, F.orth i j hj.symm, smul_zero]
    · simp
  have hd_mul (r s : Fin n → ℝ) : d r * d s = d (fun i => r i * s i) := by
    change (∑ i, r i • F.p i) * d s = ∑ i, (r i * s i) • F.p i
    simp only [Finset.sum_mul, smul_mul_assoc, hp_mul, smul_smul]
  have hd_pos (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i) : Positive (d r) := by
    refine ⟨d (fun i => Real.sqrt (r i)), ?_⟩
    rw [hd_mul]
    simp only [Real.mul_self_sqrt (hr _)]
  have hcoeff (r : Fin n → ℝ) (hr : Positive (d r)) (i : Fin n) : 0 ≤ r i := by
    apply nonneg_coeff_of_inner_nonneg jmulₗ_inner_assoc F.idem F.orth
      (show d r = _ from rfl) (F.nonzero i)
    rw [real_inner_comm]
    exact (square_cone_selfdual (d r)).mp hr (F.p i) ⟨F.p i, F.idem i⟩
  have hbounds (r : Fin n → ℝ) (hr : IsEffect (d r)) (i : Fin n) : r i ∈ Set.Icc 0 1 := by
    refine ⟨hcoeff r hr.1 i, sub_nonneg.mp ?_⟩
    have hh : Positive ((1 : J) - d r) := hr.2
    rw [← hd_one, hd_sub] at hh
    exact hcoeff _ hh i
  have hstrict (r : Fin n → ℝ) (hr : StrictPositive (d r)) :
      ∃ t : ℝ, 0 < t ∧ ∀ i, t ≤ r i := by
    obtain ⟨t, ht, ht'⟩ := hr
    change Positive (d r - t • (1 : J)) at ht'
    rw [← hd_const t, hd_sub] at ht'
    exact ⟨t, ht, fun i => sub_nonneg.mp (hcoeff _ ht' i)⟩
  obtain ⟨r, rfl⟩ := hfa
  obtain ⟨s, rfl⟩ := hfb
  constructor
  · obtain ⟨u, hu, hru⟩ := hstrict r hia
    obtain ⟨v, hv, hsv⟩ := hstrict s hib
    refine ⟨u * v, mul_pos hu hv, ?_⟩
    change Positive (d r * d s - (u * v) • (1 : J))
    rw [hd_mul, ← hd_const (u * v), hd_sub]
    exact hd_pos _ fun i => sub_nonneg.mpr (mul_le_mul (hru i) (hsv i) hv.le (hu.le.trans (hru i)))
  · obtain ⟨hc, hv, _⟩ := Split.frame_calculus P F r s (hbounds r ha) (hbounds s hb)
    have hab : P.sp (d r) (d s) = d r * d s := hv.trans (hd_mul r s).symm
    have hab_effect : IsEffect (d r * d s) := by
      rw [← hab]
      exact P.closed _ _ ha hb
    refine ((leftMap_spec P _ hab_effect).2.2 _ ?_).symm
    intro c hc'
    rw [ContinuousLinearMap.comp_apply, (leftMap_spec P _ hb).1 _ hc',
      (leftMap_spec P _ ha).1 _ (P.closed _ _ hb hc'), ← hab]
    exact P.S5 _ _ _ ha hb hc' hc

/-- Refine once, keeping the index of the original idempotent for every new atom. -/
theorem refine_cos {n : ℕ} (F : COS J n) :
    ∃ m, ∃ G : JordanFrame J m, ∃ π : Fin m → Fin n,
      ∀ w : Fin n → ℝ, (∑ i, w i • F.p i) = ∑ j, w (π j) • G.p j := by
  classical
  have pieces (i : Fin n) := idempotent_has_primitive_frame (F.idem i) (F.nonzero i)
  choose m p hp hprim hone htotal using pieces
  let I := Σ i : Fin n, Fin (m i)
  let q : I → J := fun t => p t.1 t.2
  have hq : IsOrthIdemFamily q := by
    constructor
    · intro t
      exact (hp t.1).idem t.2
    · rintro ⟨i, k⟩ ⟨j, l⟩ hkl
      by_cases hij : i = j
      · subst j
        exact (hp i).orth k l (fun h => hkl (by cases h; rfl))
      · have hz : F.p i * p j l = 0 := by
          simpa only [mul_comm] using
            eigen_one_mul_zero (F.idem j) (hone j l) (F.orth j i (Ne.symm hij))
        exact eigen_one_mul_zero (F.idem i) (hone i k) hz
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let G : JordanFrame J (Fintype.card I) :=
    { p := fun i => q (e i)
      orthIdem := ⟨fun i => hq.idem (e i), fun i j hij => hq.orth (e i) (e j)
        (fun h => hij (e.injective h))⟩
      primitive := fun i => hprim (e i).1 (e i).2
      complete := by rw [Equiv.sum_comp e, Fintype.sum_sigma]; simp only [q, htotal, F.complete] }
  have refined (w : Fin n → ℝ) : (∑ i, w i • F.p i) = ∑ j, w (e j).1 • G.p j := by
    change (∑ i, w i • F.p i) = ∑ j, w (e j).1 • q (e j)
    rw [Equiv.sum_comp e (fun j : I => w j.1 • q j), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    change w i • F.p i = ∑ j : Fin (m i), w i • p i j
    rw [← Finset.smul_sum, htotal]
  exact ⟨_, G, fun j => (e j).1, refined⟩

theorem cos_square_root_diagonal {n : ℕ} (F : COS J n) (b : J)
    (hb : Diagonal F.p b) : Diagonal F.p (sqrt b) := by
  obtain ⟨w, hw⟩ := hb
  obtain ⟨m, G, π, hG⟩ := refine_cos F
  let R : Resolution b := ⟨m, G, fun j => w (π j), hw.trans (hG w)⟩
  refine ⟨fun i => Real.sqrt (w i), ?_⟩
  exact (cfc_eq_resolution b R Real.sqrt).trans (hG (fun i => Real.sqrt (w i))).symm

theorem cos_quadratic_cancellation {n : ℕ} (F : COS J n) (a b : J)
    (ha : StrictPositive a) (hb : StrictPositive b)
    (hfa : Diagonal F.p a) (hfb : Diagonal F.p b) (x : J) :
    Q (inverseSqrt (a * b)) (Q (sqrt a) (Q (sqrt b) x)) = x := by
  classical
  let d {m : ℕ} (G : JordanFrame J m) (u : Fin m → ℝ) : J := ∑ i, u i • G.p i
  have d_atom {m : ℕ} (G : JordanFrame J m) (u : Fin m → ℝ) (i : Fin m) :
      d G u * G.p i = u i • G.p i := by
    change (∑ j, u j • G.p j) * G.p i = _
    rw [Finset.sum_mul, Finset.sum_eq_single i]
    · rw [smul_mul_assoc, G.orthIdem.idem i]
    · intro j _ hji
      rw [smul_mul_assoc, G.orthIdem.orth j i hji, smul_zero]
    · simp
  have d_mul {m : ℕ} (G : JordanFrame J m) (u v : Fin m → ℝ) :
      d G u * d G v = d G (fun i => u i * v i) := by
    change d G u * (∑ i, v i • G.p i) = ∑ i, (u i * v i) • G.p i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul_comm, d_atom, smul_smul, mul_comm (v i) (u i)]
  have d_cfc {m : ℕ} (G : JordanFrame J m) (u : Fin m → ℝ) (f : ℝ → ℝ) :
      cfc f (d G u) = d G (fun i => f (u i)) :=
    cfc_eq_resolution (d G u) ⟨m, G, u, rfl⟩ f
  have d_pos {m : ℕ} (G : JordanFrame J m) (u : Fin m → ℝ)
      (hu : StrictPositive (d G u)) (i : Fin m) : 0 < u i := by
    obtain ⟨ε, hε, hpos⟩ := hu
    have hi := (square_cone_selfdual (d G u - ε • (1 : J))).mp hpos (G.p i)
      ⟨G.p i, G.orthIdem.idem i⟩
    have hinner := EuclideanJordanAlgebra.inner_assoc (d G u) (1 : J) (G.p i)
    rw [mul_comm (d G u) (1 : J), EuclideanJordanAlgebra.one_mul, d_atom,
      real_inner_smul_right] at hinner
    have hp := EuclideanJordanAlgebra.inner_assoc (G.p i) (1 : J) (G.p i)
    rw [mul_comm (G.p i) (1 : J), EuclideanJordanAlgebra.one_mul, G.orthIdem.idem i] at hp
    rw [inner_sub_left, real_inner_smul_left, hinner, ← sub_mul, ← hp] at hi
    exact hε.trans_le (sub_nonneg.mp (nonneg_of_mul_nonneg_left hi
      (real_inner_self_pos.mpr (G.primitive i).ne_zero)))
  let qmap (z : J) : J →ₗ[ℝ] J := (2 : ℝ) • (jmulₗ J z).comp (jmulₗ J z) - jmulₗ J (z * z)
  have q_atom {m : ℕ} (G : JordanFrame J m) (u : Fin m → ℝ) (i : Fin m) :
      Q (d G u) (G.p i) = (u i * u i) • G.p i := by
    rw [Q, d_atom, mul_smul_comm, d_atom, d_mul, d_atom, smul_smul, smul_smul, ← sub_smul]
    congr 1
    ring
  -- On each Peirce block the quadratic maps act by scalar multiplication.
  have q_comp {m : ℕ} (G : JordanFrame J m) (u v : Fin m → ℝ) (y : J) :
      Q (d G u) (Q (d G v) y) = Q (d G (fun i => u i * v i)) y := by
    have heq : (qmap (d G u)).comp (qmap (d G v)) = qmap (d G (fun i => u i * v i)) := by
      refine LinearMap.ext_on (frame_peirce_span G) ?_
      intro z hz
      change Q (d G u) (Q (d G v) z) = Q (d G (fun i => u i * v i)) z
      have step (i j : Fin m) (he : ∀ w, Q (d G w) z = (w i * w j) • z) :
          Q (d G u) (Q (d G v) z) = Q (d G (fun k => u k * v k)) z := by
        have hsmul (s : ℝ) : Q (d G u) (s • z) = s • Q (d G u) z :=
          (qmap (d G u)).map_smul s z
        rw [he v, hsmul, he u, he (fun k => u k * v k), smul_smul]
        congr 1
        ring
      rcases hz with ⟨i, rfl⟩ | ⟨i, j, hij, hz⟩
      · exact step i i (fun w => q_atom G w i)
      · exact step i j (fun w => q_block G w i j hij z hz)
    exact LinearMap.congr_fun heq y
  have cancel_frame {m : ℕ} (G : JordanFrame J m) (u v : Fin m → ℝ)
      (hu : StrictPositive (d G u)) (hv : StrictPositive (d G v)) :
      Q (inverseSqrt (d G u * d G v)) (Q (sqrt (d G u)) (Q (sqrt (d G v)) x)) = x := by
    simp only [d_mul, sqrt, inverseSqrt, d_cfc, q_comp]
    have heq : (fun i : Fin m => (Real.sqrt (u i * v i))⁻¹ *
        (Real.sqrt (u i) * Real.sqrt (v i))) = fun _ => (1 : ℝ) := by
      funext i
      rw [Real.sqrt_mul (d_pos G u hu i).le]
      exact inv_mul_cancel₀ (mul_ne_zero (Real.sqrt_pos.2 (d_pos G u hu i)).ne'
        (Real.sqrt_pos.2 (d_pos G v hv i)).ne')
    rw [heq, show d G (fun _ => 1) = 1 by simpa only [d, one_smul] using G.complete]
    simp [Q, two_smul, EuclideanJordanAlgebra.one_mul]
  -- Refine the common COS to a single primitive frame.
  obtain ⟨u, hau⟩ := hfa
  obtain ⟨v, hbv⟩ := hfb
  obtain ⟨m, G, π, refined⟩ := refine_cos F
  rw [hau.trans (refined u)] at ha ⊢
  rw [hbv.trans (refined v)] at hb ⊢
  exact cancel_frame G _ _ ha hb

end SequentialRules.Master
