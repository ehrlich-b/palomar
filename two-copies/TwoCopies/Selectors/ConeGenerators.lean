module

public import TwoCopies.Selectors.OrderCone

@[expose] public section

/-! Use nearest lifts and scaled limits to construct generators of cone automorphisms. -/

noncomputable section
open scoped BigOperators Polynomial Topology
open Filter EuclideanJordan

namespace TwoCopies.Selectors.Reconstruction

variable {V : Type} [OrderUnitSpace V] [FiniteDimensional ℝ V]

/-- Koecher–Vinberg preliminaries. The order-norm
bounds and the Archimedean property imply closedness. A strict lower
bound by the unit gives an interior ball. Conversely, at an interior
point subtract a small positive multiple of the order unit. -/
theorem order_cone_topology (harch : ArchimedeanCone V) (hnorm : OrderNorm V) :
    IsClosed {x : V | 0 ≤ x} ∧ ∀ x : V, strictlyPositive x ↔ x ∈ interior {y : V | 0 ≤ y} := by
  have lower_bound (x y : V) {r : ℝ} (hr : 0 ≤ r) (hxy : ‖y - x‖ ≤ r) :
      x - r • orderUnit V ≤ y := by
    have h := ((hnorm (y - x) r hr).mp hxy).1
    have h' := OrderUnitSpace.add_le_add_left _ _ h x
    rwa [← sub_eq_add_neg, add_comm x, sub_add_cancel] at h'
  constructor
  · apply closure_subset_iff_isClosed.mp
    intro x hx
    change 0 ≤ x
    apply harch x
    intro ε hε
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx ε hε
    change 0 ≤ y at hy
    calc
      -(ε • orderUnit V) ≤ y - ε • orderUnit V := by
        simpa only [zero_add, sub_eq_add_neg] using
          OrderUnitSpace.add_le_add_right' hy (-(ε • orderUnit V))
      _ ≤ x := lower_bound y x hε.le (by simpa only [dist_eq_norm] using hxy.le)
  · intro x
    constructor
    · rintro ⟨ε, hε, hx⟩
      -- The sum of the norms of the basis components bounds the ambient norm.
      let b := Module.finBasis ℝ V
      let F : V → ℝ := fun v => ∑ i, ‖b.coord i v • b i‖
      have hF : Continuous F := by
        refine continuous_finsetSum _ fun i _ => ?_
        exact ((b.coord i).continuous_of_finiteDimensional.smul continuous_const).norm
      refine interior_maximal (t := {v : V | F (v - x) < ε}) ?_
        (isOpen_lt (hF.comp (continuous_id.sub continuous_const)) continuous_const) ?_
      · intro y hy
        change F (y - x) < ε at hy
        have hsize : ‖y - x‖ ≤ F (y - x) := by
          simpa only [F, Module.Basis.coord_apply, b.sum_repr] using
            norm_sum_le Finset.univ (fun i => b.coord i (y - x) • b i)
        exact (OrderUnitSpace.sub_nonneg_of_le hx).trans
          (lower_bound x y hε.le (hsize.trans hy.le))
      · simpa [F] using hε
    · intro hx
      have hf : Continuous (fun t : ℝ => x - t • orderUnit V) :=
        continuous_const.sub (continuous_id.smul continuous_const)
      have h0 : Tendsto (fun t : ℝ => x - t • orderUnit V) (𝓝 0) (𝓝 x) := by
        simpa only [zero_smul, sub_zero] using (hf.continuousAt (x := (0 : ℝ))).tendsto
      obtain ⟨ε, hε, hpos⟩ := (h0.eventually (mem_interior_iff_mem_nhds.mp hx)).exists_gt
      exact ⟨ε, hε, OrderUnitSpace.le_of_sub_nonneg hpos⟩

/-- Koecher–Vinberg preliminaries. Take an
orthonormal basis for the positive definite symmetric form B and use its
coordinates to transport the cone and the inner-product polarity. -/
theorem self_dual_cone_coordinates (hdual : selfDual V) : Nonempty (ConeCoordinates V) := by
  rcases hdual with ⟨B, hsymm, hpositive, hcone⟩
  let cpre : PreInnerProductSpace.Core ℝ V := {
    toInner := ⟨fun x y => B x y⟩
    conj_inner_symm := by
      intro x y
      simp [hsymm]
    re_inner_nonneg := by
      intro x
      by_cases hx : x = 0
      · subst x
        simp
      · have hh := hpositive x hx
        simpa using le_of_lt hh
    add_left := by
      intro x y z
      change B (x + y) z = B x z + B y z
      simp
    smul_left := by
      intro x y r
      change B (r • x) y = r * B x y
      simp
  }
  let c : InnerProductSpace.Core ℝ V := {
    toCore := cpre
    definite := by
      intro x hx
      by_contra hn
      exact (ne_of_gt (hpositive x hn)) hx
  }
  let coords : ConeCoordinates V := by
    letI : Module ℝ V := inferInstance
    letI : InnerProductSpace.Core ℝ V := c
    letI : NormedAddCommGroup V := c.toNormedAddCommGroup
    letI : InnerProductSpace ℝ V := InnerProductSpace.ofCore cpre
    let b := stdOrthonormalBasis ℝ V
    let e : V ≃ₗ[ℝ] Vec (Module.finrank ℝ V) := b.repr.toLinearEquiv
    have hcoord (x y : V) : inner ℝ (e x) (e y) = B x y := by
      change inner ℝ (b.repr x) (b.repr y) = inner ℝ x y
      exact b.repr.inner_map_map x y
    refine ⟨Module.finrank ℝ V, e, {z | 0 ≤ e.symm z}, ?_, ?_⟩
    · intro x
      simp
    · intro z
      change (0 ≤ e.symm z ↔ ∀ w, 0 ≤ e.symm w → 0 ≤ inner ℝ z w)
      have hcoord' (z w : Vec (Module.finrank ℝ V)) :
          inner ℝ z w = B (e.symm z) (e.symm w) := by
        simpa using hcoord (e.symm z) (e.symm w)
      constructor
      · intro hz w hw
        rw [hcoord']
        exact (hcone (e.symm z)).mp hz (e.symm w) hw
      · intro hz
        apply (hcone (e.symm z)).mpr
        intro y hy
        have hy' : 0 ≤ e.symm (e y) := by
          simpa using hy
        have hh := hz (e y) hy'
        rw [hcoord'] at hh
        simpa using hh
  exact ⟨coords⟩

/-- Use positive interior balls for u and for each
v in a smaller ball about u. The images under g and g⁻¹ of those balls
are contained in two-sided cone intervals. A pointed closed cone bounds
these intervals uniformly when the endpoints are bounded: otherwise
normalize an unbounded sequence to obtain opposite nonzero cone vectors. -/
theorem nearby_lifts_uniformly_bounded
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} {u : E} (hC : ProperCone C u) :
    ∃ M : ℝ, ∀ᶠ v in 𝓝 u, ∀ g : E ≃ₗ[ℝ] E, ConeOn C g → g u = v →
      ‖asOperator g‖ ≤ M ∧ ‖asOperator g.symm‖ ≤ M := by
  classical
  let I : Set E := {z | ∃ v : E, ‖v - u‖ ≤ 1 ∧ v + z ∈ C ∧ v - z ∈ C}
  have hI : Bornology.IsBounded I := by
    by_contra hI
    have hlarge : ∀ n : ℕ, ∃ z : E, z ∈ I ∧ (n : ℝ) < ‖z‖ := by
      intro n
      by_contra hn
      push Not at hn
      exact hI ((isBounded_iff_forall_norm_le).2 ⟨(n : ℝ), hn⟩)
    choose z hz using hlarge
    have hdata : ∀ n : ℕ, ∃ v : E, ‖v - u‖ ≤ 1 ∧ v + z n ∈ C ∧ v - z n ∈ C := by
      intro n
      exact (hz n).1
    choose v hv using hdata
    let s : ℕ → E := fun n => (‖z n‖)⁻¹ • z n
    let w : ℕ → E := fun n => (‖z n‖)⁻¹ • v n
    have hzpos (n : ℕ) : 0 < ‖z n‖ := by
      have := (hz n).2
      exact lt_of_le_of_lt (Nat.cast_nonneg n) this
    have hsphere (n : ℕ) : s n ∈ Metric.sphere (0 : E) 1 := by
      rw [Metric.mem_sphere, dist_eq_norm, sub_zero]
      change ‖(‖z n‖)⁻¹ • z n‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hzpos n))]
      exact inv_mul_cancel₀ (ne_of_gt (hzpos n))
    obtain ⟨x, hx, φ, hφ, hlim⟩ :=
      (isCompact_sphere (0 : E) 1).tendsto_subseq hsphere
    have hxnorm : ‖x‖ = 1 := by
      simpa [Metric.mem_sphere, dist_eq_norm] using hx
    have hvnorm (n : ℕ) : ‖v n‖ ≤ ‖u‖ + 1 := by
      calc
        ‖v n‖ = ‖(v n - u) + u‖ := by congr 1; abel
        _ ≤ ‖v n - u‖ + ‖u‖ := norm_add_le _ _
        _ ≤ 1 + ‖u‖ := by linarith [((hv n).1)]
        _ = ‖u‖ + 1 := by ring
    have hnormw (n : ℕ) : ‖w n‖ ≤ (‖u‖ + 1) * (‖z n‖)⁻¹ := by
      calc
        ‖w n‖ = (‖z n‖)⁻¹ * ‖v n‖ := by simp [w, norm_smul]
        _ ≤ (‖z n‖)⁻¹ * (‖u‖ + 1) :=
          mul_le_mul_of_nonneg_left (hvnorm n) (inv_nonneg.mpr (le_of_lt (hzpos n)))
        _ = (‖u‖ + 1) * (‖z n‖)⁻¹ := by ring
    have hnormz : Tendsto (fun n : ℕ => ‖z n‖) atTop atTop :=
      tendsto_atTop_mono (fun n => le_of_lt (hz n).2) tendsto_natCast_atTop_atTop
    have hinv : Tendsto (fun n : ℕ => (‖z n‖)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hnormz
    have hweight : Tendsto (fun n : ℕ => (‖u‖ + 1) * (‖z n‖)⁻¹) atTop (𝓝 0) := by
      simpa using
        ((tendsto_const_nhds : Tendsto (fun _ : ℕ => ‖u‖ + 1) atTop (𝓝 (‖u‖ + 1))).mul hinv)
    have hnormwlim : Tendsto (fun n : ℕ => ‖w n‖) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)) hweight
        (fun n => norm_nonneg (w n)) hnormw
    have hwlim : Tendsto w atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact hnormwlim
    have hplus (n : ℕ) : w n + s n ∈ C := by
      have hh := hC.smul_mem ((‖z n‖)⁻¹) (inv_nonneg.mpr (le_of_lt (hzpos n)))
        (v n + z n) (hv n).2.1
      simpa [w, s, smul_add] using hh
    have hminus (n : ℕ) : w n - s n ∈ C := by
      have hh := hC.smul_mem ((‖z n‖)⁻¹) (inv_nonneg.mpr (le_of_lt (hzpos n)))
        (v n - z n) (hv n).2.2
      simpa [w, s, smul_sub] using hh
    have hpluslim : Tendsto (fun n : ℕ => w (φ n) + s (φ n)) atTop (𝓝 x) := by
      simpa [Function.comp_def] using (hwlim.comp hφ.tendsto_atTop).add hlim
    have hminuslim : Tendsto (fun n : ℕ => w (φ n) - s (φ n)) atTop (𝓝 (-x)) := by
      simpa [Function.comp_def] using (hwlim.comp hφ.tendsto_atTop).sub hlim
    have hxC : x ∈ C := hC.closed.mem_of_tendsto hpluslim
      (Filter.Eventually.of_forall fun n => hplus (φ n))
    have hxnegC : -x ∈ C := hC.closed.mem_of_tendsto hminuslim
      (Filter.Eventually.of_forall fun n => hminus (φ n))
    have hxzero := hC.pointed x hxC (by simpa using hxnegC)
    rw [hxzero] at hxnorm
    norm_num at hxnorm
  obtain ⟨B, hB⟩ := hI.exists_norm_le
  let B₀ : ℝ := max B 0 + 1
  have hB₀ : ∀ z ∈ I, ‖z‖ ≤ B₀ := by
    intro z hz
    dsimp [B₀]
    exact (hB z hz).trans (by linarith [le_max_left B 0])
  obtain ⟨r, hrpos, hrC⟩ := Metric.mem_nhds_iff.mp
    (mem_interior_iff_mem_nhds.mp hC.unit_interior)
  let δ : ℝ := r / 4
  let η : ℝ := min 1 (r / 4)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηr : η ≤ r / 4 := min_le_right _ _
  have hsum : η + δ < r := by dsimp [δ] at *; nlinarith
  let M : ℝ := B₀ / δ
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hshift (a : E) (ha : ‖a - u‖ < η) (y : E) (hy : ‖y‖ = 1) :
      a + δ • y ∈ C ∧ a - δ • y ∈ C := by
    have hscl : ‖δ • y‖ = δ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ, hy, mul_one]
    have hplus : ‖a + δ • y - u‖ < r := by
      calc
        ‖a + δ • y - u‖ = ‖(a - u) + δ • y‖ := by congr 1; abel
        _ ≤ ‖a - u‖ + ‖δ • y‖ := norm_add_le _ _
        _ < η + δ := by rw [hscl]; linarith
        _ < r := hsum
    have hminus : ‖a - δ • y - u‖ < r := by
      calc
        ‖a - δ • y - u‖ = ‖(a - u) - δ • y‖ := by congr 1; abel
        _ ≤ ‖a - u‖ + ‖δ • y‖ := norm_sub_le _ _
        _ < η + δ := by rw [hscl]; linarith
        _ < r := hsum
    constructor
    · apply hrC
      apply Metric.mem_ball.mpr
      rw [dist_eq_norm]
      exact hplus
    · apply hrC
      apply Metric.mem_ball.mpr
      rw [dist_eq_norm]
      exact hminus
  have hoperator_bound (f : E ≃ₗ[ℝ] E) (hf : ConeOn C f) (a b : E)
      (hab : f a = b) (hb : ‖b - u‖ ≤ 1)
      (hinput : ∀ y : E, ‖y‖ = 1 → a + δ • y ∈ C ∧ a - δ • y ∈ C) :
      ‖asOperator f‖ ≤ M := by
    apply (asOperator f).opNorm_le_bound' hM
    intro x hx
    have hxne : x ≠ 0 := by
      intro hx0
      apply hx
      simp [hx0]
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hxne
    let y : E := (‖x‖)⁻¹ • x
    have hynorm : ‖y‖ = 1 := by
      change ‖(‖x‖)⁻¹ • x‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos)]
      exact inv_mul_cancel₀ (ne_of_gt hxpos)
    have hrep : x = ‖x‖ • y := by
      simp [y, smul_smul, mul_inv_cancel₀ hxpos.ne']
    have hplus : b + δ • f y ∈ C := by
      have hh := (hf (a + δ • y)).mpr (hinput y hynorm).1
      simpa [map_add, map_smul, hab] using hh
    have hminus : b - δ • f y ∈ C := by
      have hh := (hf (a - δ • y)).mpr (hinput y hynorm).2
      simpa [map_sub, map_smul, hab] using hh
    let z : E := δ • f y
    have hzI : z ∈ I := by
      refine ⟨b, hb, ?_, ?_⟩
      · simpa [z] using hplus
      · simpa [z] using hminus
    have hzle : δ * ‖f y‖ ≤ B₀ := by
      calc
        δ * ‖f y‖ = ‖δ • f y‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
        _ = ‖z‖ := rfl
        _ ≤ B₀ := hB₀ z hzI
    have hybound : ‖f y‖ ≤ M := by
      dsimp [M]
      exact (le_div_iff₀ hδ).2 (by simpa [mul_comm] using hzle)
    change ‖f x‖ ≤ M * ‖x‖
    calc
      ‖f x‖ = ‖f (‖x‖ • y)‖ := congrArg (fun q : E => ‖f q‖) hrep
      _ = ‖x‖ * ‖f y‖ := by
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hxpos]
      _ ≤ ‖x‖ * M := mul_le_mul_of_nonneg_left hybound (norm_nonneg x)
      _ = M * ‖x‖ := by ring
  have hinputU : ∀ y : E, ‖y‖ = 1 → u + δ • y ∈ C ∧ u - δ • y ∈ C := by
    intro y hy
    exact hshift u (by simp [hη]) y hy
  refine ⟨M, ?_⟩
  filter_upwards [Metric.ball_mem_nhds u hη] with v hv
  intro g hcone hgu
  have hnear : ‖v - u‖ < η := by
    simpa [Metric.mem_ball, dist_eq_norm] using hv
  have hbv : ‖v - u‖ ≤ 1 := hnear.le.trans hη1
  exact ⟨hoperator_bound g hcone u v hgu hbv hinputU,
    hoperator_bound g.symm (by
      intro x
      have hh := hcone (g.symm x)
      simpa using hh.symm) v u (by
        apply g.injective
        simp [hgu]) (by simp) (hshift v hnear)⟩

/-- Pass to limits of uniformly bounded pairs
(g,g⁻¹) in the finite-dimensional product of operator spaces. Composition
and the closed cone establish invertibility and cone preservation in the
limit. Use the closed fiber equation to get compact fibers near u. -/
theorem compact_lifts_near_unit
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} {u : E} (hC : ProperCone C u)
    (hbound : ∃ M : ℝ, ∀ᶠ v in 𝓝 u, ∀ g : E ≃ₗ[ℝ] E, ConeOn C g → g u = v →
      ‖asOperator g‖ ≤ M ∧ ‖asOperator g.symm‖ ≤ M) :
    ∃ K : Set (ConeOp E), IsCompact K ∧
      (∀ A ∈ K, ∃ g : E ≃ₗ[ℝ] E, ConeOn C g ∧ asOperator g = A) ∧
      ∀ᶠ v in 𝓝 u, IsCompact (coneLifts C u v) ∧ coneLifts C u v ⊆ K := by
  obtain ⟨M, hM⟩ := hbound
  let R : ℝ := |M|
  let Op := ConeOp E
  let S : Set (Op × Op) := {z |
    (∀ x ∈ C, z.1 x ∈ C) ∧
    (∀ x ∈ C, z.2 x ∈ C) ∧
    (∀ x, z.1 (z.2 x) = x) ∧
    (∀ x, z.2 (z.1 x) = x) ∧
    ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R}
  have hpa : IsClosed {z : Op × Op | ∀ x ∈ C, z.1 x ∈ C} := by
    rw [show {z : Op × Op | ∀ x ∈ C, z.1 x ∈ C} = ⋂ x : C, {z : Op × Op | z.1 x.1 ∈ C} by
      ext z
      simp]
    apply isClosed_iInter
    intro x
    exact hC.closed.preimage (by continuity)
  have hpb : IsClosed {z : Op × Op | ∀ x ∈ C, z.2 x ∈ C} := by
    rw [show {z : Op × Op | ∀ x ∈ C, z.2 x ∈ C} = ⋂ x : C, {z : Op × Op | z.2 x.1 ∈ C} by
      ext z
      simp]
    apply isClosed_iInter
    intro x
    exact hC.closed.preimage (by continuity)
  have hab : IsClosed {z : Op × Op | ∀ x, z.1 (z.2 x) = x} := by
    rw [show {z : Op × Op | ∀ x, z.1 (z.2 x) = x} = ⋂ x : E,
      {z : Op × Op | z.1 (z.2 x) = x} by ext z; simp]
    apply isClosed_iInter
    intro x
    exact isClosed_eq (by continuity) continuous_const
  have hba : IsClosed {z : Op × Op | ∀ x, z.2 (z.1 x) = x} := by
    rw [show {z : Op × Op | ∀ x, z.2 (z.1 x) = x} = ⋂ x : E,
      {z : Op × Op | z.2 (z.1 x) = x} by ext z; simp]
    apply isClosed_iInter
    intro x
    exact isClosed_eq (by continuity) continuous_const
  have hnorm₁ : IsClosed {z : Op × Op | ‖z.1‖ ≤ R} := by
    exact isClosed_Iic.preimage (continuous_norm.comp continuous_fst)
  have hnorm₂ : IsClosed {z : Op × Op | ‖z.2‖ ≤ R} := by
    exact isClosed_Iic.preimage (continuous_norm.comp continuous_snd)
  have hSclosed : IsClosed S := by
    change IsClosed ({z : Op × Op | ∀ x ∈ C, z.1 x ∈ C} ∩
      ({z : Op × Op | ∀ x ∈ C, z.2 x ∈ C} ∩
      ({z : Op × Op | ∀ x, z.1 (z.2 x) = x} ∩
      ({z : Op × Op | ∀ x, z.2 (z.1 x) = x} ∩
      ({z : Op × Op | ‖z.1‖ ≤ R} ∩ {z : Op × Op | ‖z.2‖ ≤ R})))))
    exact hpa.inter (hpb.inter (hab.inter (hba.inter (hnorm₁.inter hnorm₂))))
  have hScompact : IsCompact S := by
    have hb : IsCompact (Metric.closedBall (0 : Op) R ×ˢ Metric.closedBall (0 : Op) R) :=
      (isCompact_closedBall (0 : Op) R).prod (isCompact_closedBall (0 : Op) R)
    apply hb.of_isClosed_subset hSclosed
    intro z hz
    change (∀ x ∈ C, z.1 x ∈ C) ∧ (∀ x ∈ C, z.2 x ∈ C) ∧
      (∀ x, z.1 (z.2 x) = x) ∧ (∀ x, z.2 (z.1 x) = x) ∧
      ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R at hz
    rcases hz with ⟨_, _, _, _, hn₁, hn₂⟩
    change z.1 ∈ Metric.closedBall 0 R ∧ z.2 ∈ Metric.closedBall 0 R
    exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hn₁,
      by simpa [Metric.mem_closedBall, dist_zero_right] using hn₂⟩
  let K : Set Op := Prod.fst '' S
  have hKcompact : IsCompact K := hScompact.image continuous_fst
  have pair_lift (z : Op × Op) (hz : z ∈ S) :
      ∃ g : E ≃ₗ[ℝ] E, ConeOn C g ∧ asOperator g = z.1 := by
    change (∀ x ∈ C, z.1 x ∈ C) ∧
      (∀ x ∈ C, z.2 x ∈ C) ∧
      (∀ x, z.1 (z.2 x) = x) ∧
      (∀ x, z.2 (z.1 x) = x) ∧
      ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R at hz
    rcases hz with ⟨hpres₁, hpres₂, h₁₂, h₂₁, hnorm₁', hnorm₂'⟩
    have hinj : Function.Injective z.1 := by
      intro x y hxy
      calc
        x = z.2 (z.1 x) := (h₂₁ x).symm
        _ = z.2 (z.1 y) := congrArg z.2 hxy
        _ = y := h₂₁ y
    have hsurj : Function.Surjective z.1 := by
      intro x
      exact ⟨z.2 x, h₁₂ x⟩
    let g : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective z.1.toLinearMap ⟨hinj, hsurj⟩
    have hga (x : E) : g x = z.1 x := by
      rfl
    have hcone : ConeOn C g := by
      intro x
      constructor
      · intro hx
        have hx' : z.2 (z.1 x) ∈ C := hpres₂ (z.1 x) (by rw [← hga]; exact hx)
        simpa [h₂₁ x] using hx'
      · intro hx
        rw [hga]
        exact hpres₁ x hx
    refine ⟨g, hcone, ?_⟩
    ext x
    rfl
  have hM' : ∀ᶠ v in 𝓝 u, ∀ g : E ≃ₗ[ℝ] E,
      ConeOn C g → g u = v →
      ‖asOperator g‖ ≤ R ∧ ‖asOperator g.symm‖ ≤ R := by
    filter_upwards [hM] with v hv
    intro g hg hgu
    obtain ⟨h₁, h₂⟩ := hv g hg hgu
    exact ⟨le_trans h₁ (le_abs_self M), le_trans h₂ (le_abs_self M)⟩
  refine ⟨K, hKcompact, ?_, ?_⟩
  · intro A hA
    change ∃ z ∈ S, z.1 = A at hA
    obtain ⟨z, hz, hza⟩ := hA
    obtain ⟨g, hg, hgz⟩ := pair_lift z hz
    exact ⟨g, hg, hgz.trans hza⟩
  · filter_upwards [hM'] with v hv
    have hEq : coneLifts C u v = {A | A ∈ K ∧ A u = v} := by
        ext A
        constructor
        · rintro ⟨g, hg, rfl, hgu⟩
          constructor
          · change ∃ z ∈ S, z.1 = asOperator g
            refine ⟨(asOperator g, asOperator g.symm), ?_, rfl⟩
            change (∀ x ∈ C, asOperator g x ∈ C) ∧
              (∀ x ∈ C, asOperator g.symm x ∈ C) ∧
              (∀ x, asOperator g (asOperator g.symm x) = x) ∧
              (∀ x, asOperator g.symm (asOperator g x) = x) ∧
              ‖asOperator g‖ ≤ R ∧ ‖asOperator g.symm‖ ≤ R
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro x hx
              exact (hg x).2 hx
            · intro x hx
              have hx' : g (g.symm x) ∈ C := by simpa using hx
              simpa using (hg (g.symm x)).1 hx'
            · intro x
              simp [asOperator]
            · intro x
              simp [asOperator]
            · exact (hv g hg hgu).1
            · exact (hv g hg hgu).2
          · change g u = v
            exact hgu
        · rintro ⟨hAK, hAv⟩
          change ∃ z ∈ S, z.1 = A at hAK
          obtain ⟨z, hz, rfl⟩ := hAK
          obtain ⟨g, hg, hgz⟩ := pair_lift z hz
          refine ⟨g, hg, ?_, ?_⟩
          · exact hgz
          · have : asOperator g u = v := by rw [hgz]; exact hAv
            simpa [asOperator] using this
    constructor
    · have heval : IsClosed {A : Op | A u = v} := isClosed_eq (by fun_prop) continuous_const
      have hclosed : IsClosed (coneLifts C u v) := by
        rw [hEq]
        exact hKcompact.isClosed.inter heval
      exact hKcompact.of_isClosed_subset hclosed (by
        intro A hA
        rw [hEq] at hA
        exact hA.1)
    · intro A hA
      rw [hEq] at hA
      exact hA.1

/-- Infinitesimal cone automorphisms. Compare
Gₙᵏ to exp(rₙ A)ᵏ using the telescoping identity for the difference of
powers. The local error is o(rₙ) by the strict derivative of exp at zero;
both norm bounds raised to power k stay bounded when k rₙ has a limit. -/
theorem scaled_operator_powers_tendsto
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (G : ℕ → ConeOp E) (r : ℕ → ℝ) (A : ConeOp E) (k : ℕ → ℕ) (t : ℝ)
    (hr : ∀ n, 0 < r n) (hzero : Tendsto r atTop (𝓝 0))
    (hscaled : Tendsto (fun n => (r n)⁻¹ • (G n - 1)) atTop (𝓝 A))
    (hstep : Tendsto (fun n => (k n : ℝ) * r n) atTop (𝓝 t)) :
    Tendsto (fun n => G n ^ k n) atTop (𝓝 (NormedSpace.exp (t • A))) := by
  let B (n : ℕ) : ConeOp E := NormedSpace.exp (r n • A)
  have hd : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A)) A 0 := by
    simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
      (hasDerivAt_exp_smul_const A (0 : ℝ))
  have hr' : Tendsto r atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hzero, Eventually.of_forall fun n => by
      simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using (hr n).ne'⟩
  have hB : Tendsto (fun n => (r n)⁻¹ • (B n - 1)) atTop (𝓝 A) := by
    simpa only [zero_add, zero_smul, NormedSpace.exp_zero, Function.comp_def, B] using
      hd.tendsto_slope_zero.comp hr'
  have herr : Tendsto (fun n => (r n)⁻¹ • (G n - B n)) atTop (𝓝 0) := by
    simpa only [← smul_sub, sub_sub_sub_cancel_right, sub_self] using hscaled.sub hB
  have hone : ‖(1 : ConeOp E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  -- Telescoping estimate, without assuming that the two operators commute.
  have htel (x y : ConeOp E) (q : ℝ) (hq : 1 ≤ q) (hx : ‖x‖ ≤ q) (hy : ‖y‖ ≤ q)
      (m : ℕ) : ‖x ^ m - y ^ m‖ ≤ (m : ℝ) * ‖x - y‖ * q ^ m := by
    have hq0 : 0 ≤ q := zero_le_one.trans hq
    have hpow (i : ℕ) : ‖x ^ i‖ ≤ q ^ i := by
      cases i with
      | zero => simpa only [pow_zero] using hone
      | succ i => exact (norm_pow_le' x i.succ_pos).trans (pow_le_pow_left₀ (norm_nonneg _) hx _)
    induction m with
    | zero => simp
    | succ m ih =>
      calc
        ‖x ^ (m + 1) - y ^ (m + 1)‖ = ‖(x ^ m - y ^ m) * y + x ^ m * (x - y)‖ := by
          rw [pow_succ, pow_succ, sub_mul, mul_sub]
          abel_nf
        _ ≤ ‖x ^ m - y ^ m‖ * ‖y‖ + ‖x ^ m‖ * ‖x - y‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ ≤ (m : ℝ) * ‖x - y‖ * q ^ m * q + q ^ m * ‖x - y‖ :=
          add_le_add (mul_le_mul ih hy (norm_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_right (hpow m) (norm_nonneg _))
        _ ≤ (m : ℝ) * ‖x - y‖ * q ^ m * q + q ^ m * ‖x - y‖ * q :=
          add_le_add le_rfl
            (le_mul_of_one_le_right (mul_nonneg (pow_nonneg hq0 _) (norm_nonneg _)) hq)
        _ = ((m + 1 : ℕ) : ℝ) * ‖x - y‖ * q ^ (m + 1) := by
          rw [Nat.cast_succ, pow_succ]
          ring
  let M := ‖A‖ + 1
  have hAM : ‖A‖ < M := lt_add_one _
  have hM : 0 ≤ M := (norm_nonneg A).trans hAM.le
  have hrescale (n : ℕ) (x : ConeOp E) : ‖x‖ = r n * ‖(r n)⁻¹ • x‖ := by
    calc
      ‖x‖ = ‖r n • ((r n)⁻¹ • x)‖ := by rw [smul_smul, mul_inv_cancel₀ (hr n).ne', one_smul]
      _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr n)]
  have hgrowth (n : ℕ) (x : ConeOp E) (hx : ‖(r n)⁻¹ • (x - 1)‖ ≤ M) :
      ‖x‖ ≤ Real.exp (r n * M) := calc
    ‖x‖ = ‖(x - 1) + 1‖ := by rw [sub_add_cancel]
    _ ≤ ‖x - 1‖ + ‖(1 : ConeOp E)‖ := norm_add_le _ _
    _ ≤ r n * M + 1 := by
      rw [hrescale n (x - 1)]
      exact add_le_add (mul_le_mul_of_nonneg_left hx (hr n).le) hone
    _ ≤ _ := Real.add_one_le_exp _
  have hlim : Tendsto (fun n => ((k n : ℝ) * r n) * ‖(r n)⁻¹ • (G n - B n)‖ *
      Real.exp (((k n : ℝ) * r n) * M)) atTop (𝓝 0) := by
    have hexp := (Real.continuous_exp.tendsto (t * M)).comp (hstep.mul_const M)
    simpa only [norm_zero, mul_zero, zero_mul, Function.comp_def] using
      (hstep.mul herr.norm).mul hexp
  have hdiff : Tendsto (fun n => G n ^ k n - B n ^ k n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [Filter.Tendsto.eventually_lt_const hAM hscaled.norm,
      Filter.Tendsto.eventually_lt_const hAM hB.norm] with n hg hb
    have hq : 1 ≤ Real.exp (r n * M) := Real.one_le_exp (mul_nonneg (hr n).le hM)
    calc
      ‖G n ^ k n - B n ^ k n‖ ≤ (k n : ℝ) * ‖G n - B n‖ * Real.exp (r n * M) ^ k n :=
        htel _ _ _ hq (hgrowth n _ hg.le) (hgrowth n _ hb.le) _
      _ = _ := by simp only [hrescale n (G n - B n), ← Real.exp_nat_mul, mul_assoc]
  let : NormedAlgebra ℚ (ConeOp E) := NormedAlgebra.restrictScalars ℚ ℝ (ConeOp E)
  have hBpow (n : ℕ) : B n ^ k n = NormedSpace.exp (((k n : ℝ) * r n) • A) := by
    change (NormedSpace.exp (r n • A)) ^ k n = _
    rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hBlim : Tendsto (fun n => B n ^ k n) atTop (𝓝 (NormedSpace.exp (t • A))) := by
    simpa only [hBpow] using (hstep.smul_const A).exp
  simpa only [zero_add, sub_add_cancel] using hdiff.add hBlim

/-- Use approximately t/rₙ forward steps for
positive t. For negative t apply the same limit to inverse maps, whose
scaled difference tends to −A. Closedness passes positivity to each
exponential, and opposite times are inverse. -/
theorem scaled_limits_generate
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} (hC : IsClosed C)
    (hpowers : ∀ (G : ℕ → ConeOp E) (r : ℕ → ℝ) (A : ConeOp E) (k : ℕ → ℕ) (t : ℝ),
      (∀ n, 0 < r n) → Tendsto r atTop (𝓝 0) →
      Tendsto (fun n => (r n)⁻¹ • (G n - 1)) atTop (𝓝 A) →
      Tendsto (fun n => (k n : ℝ) * r n) atTop (𝓝 t) →
      Tendsto (fun n => G n ^ k n) atTop (𝓝 (NormedSpace.exp (t • A))))
    (g : ℕ → E ≃ₗ[ℝ] E) (hg : ∀ n, ConeOn C (g n)) (r : ℕ → ℝ)
    (hr : ∀ n, 0 < r n) (hzero : Tendsto r atTop (𝓝 0)) (A : ConeOp E)
    (hscaled : Tendsto (fun n => (r n)⁻¹ • (asOperator (g n) - 1)) atTop (𝓝 A)) :
    coneGenerator C A := by
  let : NormedAlgebra ℚ (ConeOp E) := .restrictScalars ℚ ℝ (ConeOp E)
  have hpow (n m : ℕ) (x : E) : (asOperator (g n) ^ m) x ∈ C ↔ x ∈ C := by
    induction m with
    | zero => rw [pow_zero, one_apply_eq_self]
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact (hg n _).trans ih
  have hunit (n : ℕ) : IsUnit (asOperator (g n)) :=
    ⟨(g n).toContinuousLinearEquiv.toUnit, rfl⟩
  have hstep (s : ℝ) (hs : 0 ≤ s) :
      Tendsto (fun n => (⌊s / r n⌋₊ : ℝ) * r n) atTop (𝓝 s) := by
    have hl : Tendsto (fun n => s - r n) atTop (𝓝 s) := by
      simpa using tendsto_const_nhds.sub hzero
    refine hl.squeeze tendsto_const_nhds (fun n => ?_) (fun n => ?_)
    · have h := (div_lt_iff₀ (hr n)).mp (Nat.lt_floor_add_one (s / r n))
      rw [add_mul, one_mul] at h
      exact (sub_lt_iff_lt_add.mpr h).le
    · exact (le_div_iff₀ (hr n)).mp (Nat.floor_le (div_nonneg hs (hr n).le))
  have hmem_lim {F : ℕ → ConeOp E} {B : ConeOp E}
      (hF : Tendsto F atTop (𝓝 B)) (x : E) (hx : ∀ n, F n x ∈ C) : B x ∈ C :=
    hC.mem_of_tendsto (((ContinuousLinearMap.apply ℝ E x).continuous.tendsto B).comp hF)
      (Eventually.of_forall hx)
  have hboth (s : ℝ) (hs : 0 ≤ s) (x : E) (hx : x ∈ C) :
      NormedSpace.exp (s • A) x ∈ C ∧ NormedSpace.exp ((-s) • A) x ∈ C := by
    let k : ℕ → ℕ := fun n => ⌊s / r n⌋₊
    let F : ℕ → ConeOp E := fun n => asOperator (g n) ^ k n
    have hF : Tendsto F atTop (𝓝 (NormedSpace.exp (s • A))) :=
      hpowers _ r A k s hr hzero hscaled (hstep s hs)
    -- Invert the convergent powers to obtain the negative-time limit.
    obtain ⟨u, hu⟩ := NormedSpace.isUnit_exp (s • A)
    have hc : ContinuousAt (Ring.inverse : ConeOp E → ConeOp E) (NormedSpace.exp (s • A)) :=
      hu ▸ NormedRing.inverse_continuousAt u
    have hInv : Tendsto (fun n => Ring.inverse (F n)) atTop
        (𝓝 (NormedSpace.exp ((-s) • A))) := by
      simpa only [Function.comp_def, Ring.inverse_exp, neg_smul] using hc.tendsto.comp hF
    refine ⟨hmem_lim hF x (fun n => (hpow n (k n) x).2 hx), hmem_lim hInv x ?_⟩
    intro n
    apply (hpow n (k n) (Ring.inverse (F n) x)).1
    change F n (Ring.inverse (F n) x) ∈ C
    rwa [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ ((hunit n).pow (k n)), one_apply_eq_self]
  have hpres (s : ℝ) (x : E) (hx : x ∈ C) : NormedSpace.exp (s • A) x ∈ C := by
    by_cases hs : 0 ≤ s
    · exact (hboth s hs x hx).1
    · simpa only [neg_neg] using (hboth (-s) (neg_nonneg.mpr (le_of_not_ge hs)) x hx).2
  intro t x
  refine ⟨?_, hpres t x⟩
  intro hx
  have h := hpres (-t) _ hx
  rwa [← mul_apply_eq_comp, neg_smul, ← Ring.inverse_exp,
    Ring.inverse_mul_cancel _ (NormedSpace.isUnit_exp _), one_apply_eq_self] at h

/-- For target points u + rₙ x in a small ball,
minimize the distance to identity in each nonempty compact fiber. Every
cluster point is a stabilizer element. Composing by its inverse on the
right proves that the minimizing distances tend to zero. -/
theorem nearest_lifts_converge_to_identity
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} {u : E} (hC : ProperCone C u)
    (htrans : ∀ v ∈ interior C, ∃ g : E ≃ₗ[ℝ] E, ConeOn C g ∧ g u = v)
    (hcompact : ∃ K : Set (ConeOp E), IsCompact K ∧
      (∀ A ∈ K, ∃ g : E ≃ₗ[ℝ] E, ConeOn C g ∧ asOperator g = A) ∧
      ∀ᶠ v in 𝓝 u, IsCompact (coneLifts C u v) ∧ coneLifts C u v ⊆ K) (x : E) :
    ∃ (r : ℕ → ℝ) (g : ℕ → E ≃ₗ[ℝ] E),
      (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ n, ConeOn C (g n) ∧ g n u = u + r n • x) ∧
      (∀ n, ∀ A ∈ coneLifts C u (u + r n • x), ‖asOperator (g n) - 1‖ ≤ ‖A - 1‖) ∧
      Tendsto (fun n => asOperator (g n)) atTop (𝓝 1) := by
  classical
  obtain ⟨K, hK, hKrep, hKnear⟩ := hcompact
  let Good : Set E := {v | IsCompact (coneLifts C u v) ∧ coneLifts C u v ⊆ K}
  have hGood : Good ∈ 𝓝 u := by
    change ∀ᶠ v in 𝓝 u, IsCompact (coneLifts C u v) ∧ coneLifts C u v ⊆ K
    exact hKnear
  obtain ⟨ρK, hρK, hρKball⟩ := Metric.mem_nhds_iff.mp hGood
  obtain ⟨ρI, hρI, hρIball⟩ :=
    Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hC.unit_interior)
  have hlocal (ε : ℝ) (hε : 0 < ε) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ v, dist v u < δ → v ∈ Good → v ∈ interior C →
        ∀ A, A ∈ coneLifts C u v → IsMinOn (fun B : ConeOp E => ‖B - 1‖)
          (coneLifts C u v) A → ‖A - 1‖ < ε := by
    by_contra hnot
    push Not at hnot
    have hbad (δ : ℝ) (hδ : 0 < δ) :
        ∃ v, dist v u < δ ∧ v ∈ Good ∧ v ∈ interior C ∧
          ∃ A, A ∈ coneLifts C u v ∧
            IsMinOn (fun B : ConeOp E => ‖B - 1‖) (coneLifts C u v) A ∧ ε ≤ ‖A - 1‖ := by
      obtain ⟨v, hv, hvg, hvi, A, hA, hmin, hnotε⟩ := hnot δ hδ
      exact ⟨v, hv, hvg, hvi, A, hA, hmin, hnotε⟩
    have hb : ∀ n : ℕ, ∃ v, dist v u < (1 : ℝ) / (n + 1) ∧ v ∈ Good ∧
        v ∈ interior C ∧ ∃ A, A ∈ coneLifts C u v ∧
          IsMinOn (fun B : ConeOp E => ‖B - 1‖) (coneLifts C u v) A ∧ ε ≤ ‖A - 1‖ := by
      intro n
      exact hbad _ (by positivity)
    choose v hv using hb
    have hbA : ∀ n : ℕ, ∃ A, A ∈ coneLifts C u (v n) ∧
        IsMinOn (fun B : ConeOp E => ‖B - 1‖) (coneLifts C u (v n)) A ∧ ε ≤ ‖A - 1‖ :=
      fun n => (hv n).2.2.2
    choose A hA using hbA
    have hvlim : Tendsto v atTop (𝓝 u) := by
      apply (tendsto_iff_dist_tendsto_zero).2
      exact squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg)
        (Filter.Eventually.of_forall fun n => (hv n).1.le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hAinK : ∀ n, A n ∈ K := by
      intro n
      have hvGood : v n ∈ Good := (hv n).2.1
      change IsCompact (coneLifts C u (v n)) ∧ coneLifts C u (v n) ⊆ K at hvGood
      exact hvGood.2 (hA n).1
    obtain ⟨S, hSK, φ, hφ, hAφ⟩ := hK.tendsto_subseq (x := A) hAinK
    have hvφ : Tendsto (v ∘ φ) atTop (𝓝 u) := hvlim.comp hφ.tendsto_atTop
    have hEval : Continuous (fun T : ConeOp E => T u) := by fun_prop
    have heval : Tendsto (fun n => A (φ n) u) atTop (𝓝 (S u)) :=
      hEval.continuousAt.tendsto.comp hAφ
    have heval_eq : (fun n => A (φ n) u) = v ∘ φ := by
      funext n
      obtain ⟨gₙ, _, hₙA, hₙu⟩ := (hA (φ n)).1
      rw [← hₙA]
      simpa [asOperator] using hₙu
    rw [heval_eq] at heval
    have hSu : S u = u := tendsto_nhds_unique heval hvφ
    obtain ⟨g₀, hg₀C, hg₀S⟩ := hKrep S hSK
    have hg₀u : g₀ u = u := by
      have : asOperator g₀ u = u := by simpa [hg₀S, asOperator] using hSu
      simpa [asOperator] using this
    have hinvC : ConeOn C g₀.symm := by
      intro z
      simpa using (hg₀C (g₀.symm z)).symm
    have hBlim : Tendsto (fun n => A (φ n) * asOperator g₀.symm) atTop (𝓝 1) := by
      have ht := hAφ.mul (tendsto_const_nhds : Tendsto (fun _ : ℕ => asOperator g₀.symm)
        atTop (𝓝 (asOperator g₀.symm)))
      have hprod : S * asOperator g₀.symm = (1 : ConeOp E) := by
        rw [← hg₀S]
        ext z
        simp [asOperator]
      simpa [hprod] using ht
    have hnormB : Tendsto (fun n => ‖A (φ n) * asOperator g₀.symm - 1‖) atTop (𝓝 0) := by
      have ht := (continuous_norm.continuousAt.tendsto).comp
        (hBlim.sub_const (1 : ConeOp E))
      simpa [Function.comp_def] using ht
    have heps : ∀ᶠ n in atTop, ‖A (φ n) * asOperator g₀.symm - 1‖ < ε :=
      hnormB.eventually (Iio_mem_nhds hε)
    obtain ⟨n, hn⟩ := heps.exists
    have hcomp : (A (φ n) * asOperator g₀.symm) ∈ coneLifts C u (v (φ n)) := by
      obtain ⟨gₙ, hgₙC, hₙA, hₙu⟩ := (hA (φ n)).1
      refine ⟨g₀.symm.trans gₙ, ?_, ?_, ?_⟩
      · intro z
        change gₙ (g₀.symm z) ∈ C ↔ z ∈ C
        rw [hgₙC, hinvC]
      · rw [← hₙA]
        ext z
        simp [asOperator]
      · have hinvu : g₀.symm u = u := by
          calc
            g₀.symm u = g₀.symm (g₀ u) := by rw [hg₀u]
            _ = u := g₀.symm_apply_apply u
        simp only [LinearEquiv.trans_apply]
        rw [hinvu]
        exact hₙu
    have hmin := (isMinOn_iff.mp ((hA (φ n)).2.1)) _ hcomp
    exact (not_lt_of_ge (le_trans (hA (φ n)).2.2 hmin)) hn
  have hδs : ∀ n : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ v, dist v u < δ → v ∈ Good →
      v ∈ interior C → ∀ A, A ∈ coneLifts C u v →
        IsMinOn (fun B : ConeOp E => ‖B - 1‖) (coneLifts C u v) A →
        ‖A - 1‖ < (1 : ℝ) / (n + 1) := by
    intro n
    exact hlocal _ (by positivity)
  choose δ hδpos hδsmall using hδs
  let c : ℝ := 2 * (‖x‖ + 1)
  have hc : 0 < c := by dsimp [c]; positivity
  let r : ℕ → ℝ := fun n => min (δ n / c) (min (ρK / c) (min (ρI / c) (1 / ((n : ℝ) + 1))))
  have hr : ∀ n, 0 < r n := by
    intro n
    dsimp [r]
    exact lt_min (div_pos (hδpos n) hc)
      (lt_min (div_pos hρK hc) (lt_min (div_pos hρI hc) (by positivity)))
  have hrδ : ∀ n, r n ≤ δ n / c := fun n => (min_le_left _ _)
  have hrK : ∀ n, r n ≤ ρK / c := fun n => le_trans (min_le_right _ _) (min_le_left _ _)
  have hrI : ∀ n, r n ≤ ρI / c :=
    fun n => le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hrn : ∀ n, r n ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hdist_bound (n : ℕ) (R : ℝ) (hbound : r n ≤ R / c) :
      dist (u + r n • x) u < R := by
    rw [dist_eq_norm]
    have hnorm : ‖(u + r n • x) - u‖ = r n * ‖x‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hr n)]
    rw [hnorm]
    have hmul : r n * c ≤ R := (le_div_iff₀ hc).mp hbound
    have hlt : r n * ‖x‖ < r n * c :=
      mul_lt_mul_of_pos_left (by dsimp [c]; nlinarith [norm_nonneg x]) (hr n)
    exact lt_of_lt_of_le hlt hmul
  have htargetGood (n : ℕ) : u + r n • x ∈ Good :=
    hρKball (hdist_bound n ρK (hrK n))
  have htargetInt (n : ℕ) : u + r n • x ∈ interior C :=
    hρIball (hdist_bound n ρI (hrI n))
  have htargetδ (n : ℕ) : dist (u + r n • x) u < δ n :=
    hdist_bound n (δ n) (hrδ n)
  have hfiber_nonempty (n : ℕ) : (coneLifts C u (u + r n • x)).Nonempty := by
    obtain ⟨gₙ, hgₙC, hₙu⟩ := htrans _ (htargetInt n)
    exact ⟨asOperator gₙ, ⟨gₙ, hgₙC, rfl, hₙu⟩⟩
  have hfiber_compact (n : ℕ) : IsCompact (coneLifts C u (u + r n • x)) :=
    (htargetGood n).1
  have hnormcont : Continuous (fun A : ConeOp E => ‖A - 1‖) :=
    continuous_norm.comp (continuous_id.sub continuous_const)
  have hexmin (n : ℕ) : ∃ A, A ∈ coneLifts C u (u + r n • x) ∧
      IsMinOn (fun B : ConeOp E => ‖B - 1‖) (coneLifts C u (u + r n • x)) A :=
    (hfiber_compact n).exists_isMinOn (hfiber_nonempty n) hnormcont.continuousOn
  choose A hA using hexmin
  have hexg (n : ℕ) : ∃ g : E ≃ₗ[ℝ] E,
      ConeOn C g ∧ asOperator g = A n ∧ g u = u + r n • x := hA n |>.1
  choose g hgC hgA hgu using hexg
  have hminbound (n : ℕ) : ‖A n - 1‖ < 1 / ((n : ℝ) + 1) :=
    hδsmall n (u + r n • x) (htargetδ n) (htargetGood n) (htargetInt n)
      (A n) (hA n).1 (hA n).2
  have hconv : Tendsto (fun n => asOperator (g n)) atTop (𝓝 1) := by
    apply (tendsto_iff_dist_tendsto_zero).2
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ => dist_nonneg)
      (Filter.Eventually.of_forall fun n => by
        rw [dist_eq_norm]
        simpa [hgA n] using (hminbound n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨r, g, hr, ?_, ?_, ?_, hconv⟩
  · exact squeeze_zero' (Filter.Eventually.of_forall fun n => le_of_lt (hr n))
      (Filter.Eventually.of_forall fun n => hrn n) tendsto_one_div_add_atTop_nhds_zero_nat
  · intro n
    exact ⟨hgC n, hgu n⟩
  · intro n B hB
    have hm := (isMinOn_iff.mp (hA n).2) B hB
    simpa [hgA n] using hm

/-- Surjectivity of the derivative of the orbit
map. If the minimizing distances divided by rₙ are unbounded, normalize
the operator differences by their norms. A subsequential limit Y has norm
one and kills u. Its flow fixes u. Right-composition by the flow at the
negative normalization time cancels the first-order displacement and
contradicts minimality. Now take a cluster point after scaling by rₙ. -/
theorem nearest_lifts_give_generator
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} {u : E}
    (hlimit : ∀ (g : ℕ → E ≃ₗ[ℝ] E), (∀ n, ConeOn C (g n)) →
      ∀ (r : ℕ → ℝ), (∀ n, 0 < r n) → Tendsto r atTop (𝓝 0) → ∀ A : ConeOp E,
      Tendsto (fun n => (r n)⁻¹ • (asOperator (g n) - 1)) atTop (𝓝 A) → coneGenerator C A)
    (x : E) (r : ℕ → ℝ) (g : ℕ → E ≃ₗ[ℝ] E)
    (hr : ∀ n, 0 < r n) (hzero : Tendsto r atTop (𝓝 0))
    (hg : ∀ n, ConeOn C (g n) ∧ g n u = u + r n • x)
    (hmin : ∀ n, ∀ A ∈ coneLifts C u (u + r n • x), ‖asOperator (g n) - 1‖ ≤ ‖A - 1‖)
    (hid : Tendsto (fun n => asOperator (g n)) atTop (𝓝 1)) :
    ∃ A : ConeOp E, coneGenerator C A ∧ A u = x := by
  -- Normalize by a scale that controls both the displacement and the original step.
  let D (n : ℕ) : ConeOp E := asOperator (g n) - 1
  let s (n : ℕ) : ℝ := r n + ‖D n‖
  let B (n : ℕ) : ConeOp E := (s n)⁻¹ • D n
  let b (n : ℕ) : ℝ := (s n)⁻¹ * r n
  have hs (n : ℕ) : 0 < s n := add_pos_of_pos_of_nonneg (hr n) (norm_nonneg _)
  have hs0 : Tendsto s atTop (𝓝 0) := by
    have hD : Tendsto D atTop (𝓝 (0 : ConeOp E)) := by
      simpa only [D, sub_self] using hid.sub (tendsto_const_nhds (x := (1 : ConeOp E)))
    simpa only [s, norm_zero, add_zero] using hzero.add hD.norm
  have hbn (n : ℕ) : 0 ≤ b n := mul_nonneg (inv_nonneg.mpr (hs n).le) (hr n).le
  have hnormalize (n : ℕ) : ‖B n‖ + b n = 1 := by
    change ‖(s n)⁻¹ • D n‖ + (s n)⁻¹ * r n = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hs n)), ← mul_add,
      add_comm ‖D n‖ (r n)]
    exact inv_mul_cancel₀ (hs n).ne'
  have hK : IsCompact (Metric.closedBall (0 : ConeOp E) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨⟨Y, a⟩, _, σ, hσ, hp⟩ := hK.tendsto_subseq (x := fun n => (B n, b n)) (by
    intro n
    refine ⟨?_, hbn n, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      linarith [hnormalize n, hbn n]
    · linarith [hnormalize n, norm_nonneg (B n)])
  have hB : Tendsto (fun n => B (σ n)) atTop (𝓝 Y) :=
    (continuous_fst.tendsto (Y, a)).comp hp
  have hb : Tendsto (fun n => b (σ n)) atTop (𝓝 a) :=
    (continuous_snd.tendsto (Y, a)).comp hp
  have hBu (n : ℕ) : B n u = b n • x := by
    change (s n)⁻¹ • (g n u - u) = b n • x
    rw [(hg n).2, add_sub_cancel_left, smul_smul]
  have hYu : Y u = a • x := by
    apply tendsto_nhds_unique (((ContinuousLinearMap.apply ℝ E u).continuous.tendsto Y).comp hB)
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, hBu] using
      hb.smul (tendsto_const_nhds (x := x))
  have hsσ : Tendsto (s ∘ σ) atTop (𝓝 0) := hs0.comp hσ.tendsto_atTop
  have hgen : coneGenerator C Y :=
    hlimit (g ∘ σ) (fun n => (hg (σ n)).1) (s ∘ σ) (fun n => hs (σ n)) hsσ Y hB
  have ha : a ≠ 0 := by
    intro ha0
    have hnorm : ‖Y‖ + a = 1 :=
      tendsto_nhds_unique ((hB.norm.add hb).congr (fun n => hnormalize (σ n))) tendsto_const_nhds
    have hYu0 : Y u = 0 := by simpa [ha0] using hYu
    have hexpFix (Z : ConeOp E) (hZ : Z u = 0) : NormedSpace.exp Z u = u := by
      have hsum := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) Z).mapL
        (ContinuousLinearMap.apply ℝ E u)
      simp only [ContinuousLinearMap.apply_apply, smul_apply] at hsum
      rw [← hsum.tsum_eq, tsum_eq_single 0]
      · simp
      · intro n hn
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        rw [pow_succ]
        change _ • (Z ^ m) (Z u) = 0
        rw [hZ, map_zero, smul_zero]
    let F (n : ℕ) : ConeOp E := NormedSpace.exp (-(s (σ n)) • Y)
    let L (n : ℕ) : ConeOp E := asOperator (g (σ n)) * F n
    -- Composing on the right with the negative-time flow keeps the target fixed.
    have hL (n : ℕ) : L n ∈ coneLifts C u (u + r (σ n) • x) := by
      obtain ⟨e, he⟩ := NormedSpace.isUnit_exp_of_mem_ball (𝕂 := ℝ)
        (x := -(s (σ n)) • Y) (by
          rw [NormedSpace.expSeries_radius_eq_top, Metric.mem_eball]
          exact edist_lt_top _ _)
      let f : E ≃ₗ[ℝ] E := (ContinuousLinearEquiv.ofUnit e).toLinearEquiv
      have hf (v : E) : f v = F n v := DFunLike.congr_fun he v
      refine ⟨f.trans (g (σ n)), ?_, ?_, ?_⟩
      · intro v
        change g (σ n) (f v) ∈ C ↔ v ∈ C
        rw [hf]
        exact ((hg (σ n)).1 _).trans (hgen (-(s (σ n))) v)
      · apply ContinuousLinearMap.ext
        intro v
        change g (σ n) (f v) = g (σ n) (F n v)
        rw [hf]
      · change g (σ n) (f u) = _
        rw [hf, hexpFix _ (by simp [hYu0]), (hg (σ n)).2]
    have hsne : Tendsto (s ∘ σ) atTop (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hsσ, Eventually.of_forall (fun n => (hs (σ n)).ne')⟩
    have hderiv : HasDerivAt (fun t : ℝ => NormedSpace.exp ((-t) • Y)) (-Y) 0 := by
      simpa only [zero_smul, neg_zero, NormedSpace.exp_zero, one_mul, smul_neg, neg_smul] using
        (hasDerivAt_exp_smul_const (-Y) (0 : ℝ))
    have hF : Tendsto (fun n => (s (σ n))⁻¹ • (F n - 1)) atTop (𝓝 (-Y)) := by
      simpa only [Function.comp_def, F, zero_add, neg_zero, zero_smul, NormedSpace.exp_zero] using
        hderiv.tendsto_slope_zero.comp hsne
    have hcancel : Tendsto (fun n => (s (σ n))⁻¹ • (L n - 1)) atTop (𝓝 0) := by
      have hG : Tendsto (fun n => asOperator (g (σ n))) atTop (𝓝 1) :=
        hid.comp hσ.tendsto_atTop
      have hsum := (hG.mul hF).add hB
      simp only [one_mul, neg_add_cancel] at hsum
      refine hsum.congr (fun n => ?_)
      simp only [L, B, D, mul_smul_comm, ← smul_add, mul_sub, mul_one, sub_add_sub_cancel]
    have hle : ‖Y‖ ≤ (0 : ℝ) := by
      refine le_of_tendsto_of_tendsto' hB.norm (by simpa only [norm_zero] using hcancel.norm) ?_
      intro n
      change ‖(s (σ n))⁻¹ • D (σ n)‖ ≤ ‖(s (σ n))⁻¹ • (L n - 1)‖
      rw [norm_smul, norm_smul]
      exact mul_le_mul_of_nonneg_left (hmin (σ n) _ (hL n)) (norm_nonneg _)
    linarith
  refine ⟨a⁻¹ • Y, ?_, ?_⟩
  · intro t v
    rw [smul_smul]
    exact hgen (t * a⁻¹) v
  · rw [smul_apply, hYu, inv_smul_smul₀ ha]

end TwoCopies.Selectors.Reconstruction
