module

public import TwoCopies.Selectors.AtomCompression
public import TwoCopies.Selectors.OrderCorners
public import TwoCopies.Selectors.SpectralResolution
public import TwoCopies.Selectors.LorentzCorner
public import TwoCopies.Selectors.Extension

@[expose] public section

/-! Compare the atomic states in two-dimensional frames and deduce self-duality. -/

noncomputable section
open scoped BigOperators Polynomial Topology
open Filter EuclideanJordan

namespace TwoCopies.Selectors.Reconstruction

variable {V : Type} [OrderUnitSpace V] [FiniteDimensional ℝ V]

/-- Van de Wetering Propositions 28–29. The
left map of an atom takes effects into its ray. Compose with a linear
functional taking the value one on that atom. Orthogonal atoms are sent to zero. -/
theorem atomic_left_map_states (P : OrderProduct V) (L : LeftMaps P)
    (hunit : ∀ a, orderEffect a → L.map a (orderUnit V) = a)
    (hatom : ∀ p, atomicSharp P p ↔ extremeRay p ∧ ‖p‖ = 1) :
    ∃ ω : Atom P → V →ₗ[ℝ] ℝ, (∀ p, AState P p (ω p)) ∧
      ∀ p q : Atom P, P.sp p.val q.val = 0 → ω p q.val = 0 := by
  classical
  let B := Module.finBasis ℝ V
  have hcoord (p : Atom P) : ∃ i, B.coord i p.val ≠ 0 := by
    by_contra h
    have hz : ∀ i, B.coord i p.val = 0 := by
      intro i
      by_contra hne
      exact h ⟨i, hne⟩
    have hp0 : p.val = 0 := (B.forall_coord_eq_zero_iff).mp hz
    exact p.property.2.2.1 hp0
  let i (p : Atom P) := Classical.choose (hcoord p)
  have hi (p : Atom P) : B.coord (i p) p.val ≠ 0 :=
    Classical.choose_spec (hcoord p)
  let ψ : ∀ p : Atom P, V →ₗ[ℝ] ℝ := fun p =>
    (B.coord (i p) p.val)⁻¹ • B.coord (i p)
  have hψ (p : Atom P) : ψ p p.val = 1 := by
    simp only [ψ, LinearMap.smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ (hi p)
  let ω : Atom P → V →ₗ[ℝ] ℝ := fun p => (ψ p).comp (L.map p.val)
  have hpositive (p : Atom P) (x : V) (hx : 0 ≤ x) : 0 ≤ ω p x := by
    obtain ⟨r, _, hr⟩ := OrderUnitSpace.archimedean x
    let c : ℝ := r + 1
    have hc : 0 < c := by dsimp [c]; linarith
    have hxc : x ≤ c • orderUnit V := by
      calc
        x ≤ r • orderUnit V := hr
        _ ≤ c • orderUnit V :=
          OrderUnitSpace.smul_le_smul_of_le_of_nonneg (by dsimp [c]; linarith)
            OrderUnitSpace.ousUnit_nonneg
    let b : V := c⁻¹ • x
    have hb0 : 0 ≤ b :=
      OrderUnitSpace.smul_nonneg' (le_of_lt (inv_pos.mpr hc)) hx
    have hbunit : b ≤ orderUnit V := by
      have hh := OrderUnitSpace.smul_nonneg_mono c⁻¹
        (le_of_lt (inv_pos.mpr hc)) hxc
      simpa [b, smul_smul, inv_mul_cancel₀ (ne_of_gt hc), one_smul] using hh
    let f : V →ₗ[ℝ] V := L.map p.val
    have hfu : f (orderUnit V) = p.val := hunit p.val p.property.1
    have hy0 : 0 ≤ f b := L.positive p.val b p.property.1 hb0
    have hcomp0 : 0 ≤ f (orderUnit V - b) :=
      L.positive p.val (orderUnit V - b) p.property.1
        (OrderUnitSpace.sub_nonneg_of_le hbunit)
    have hycomp : 0 ≤ p.val - f b := by
      simpa only [map_sub, hfu] using hcomp0
    have hyp : f b ≤ p.val := OrderUnitSpace.le_of_sub_nonneg hycomp
    obtain ⟨_, _, hray⟩ := ((hatom p.val).mp p.property).1
    obtain ⟨t, ht, hfb⟩ := hray (f b) hy0 hyp
    have hx : x = c • b := by
      dsimp [b]
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hc), one_smul]
    change 0 ≤ (ψ p) ((L.map p.val) x)
    rw [hx, map_smul, hfb]
    simp only [map_smul, smul_smul, hψ, smul_eq_mul]
    positivity
  refine ⟨ω, ?_, ?_⟩
  · intro p
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      exact hpositive p x hx
    · change (ψ p) ((L.map p.val) (orderUnit V)) = 1
      rw [hunit p.val p.property.1]
      exact hψ p
    · change (ψ p) ((L.map p.val) p.val) = 1
      rw [L.on_effects p.val p.val p.property.1 p.property.1, p.property.2.1]
      exact hψ p
  · intro p q hpq
    change (ψ p) ((L.map p.val) q.val) = 0
    rw [L.on_effects p.val q.val p.property.1 q.property.1, hpq]
    simp

omit [FiniteDimensional ℝ V] in
/-- Transport an atom and its complementary extreme ray to the Lorentz corner, obtaining a
half-time boundary point. -/
theorem lorentz_corner_transition_1 (P : OrderProduct V)
    (hatom : ∀ p, atomicSharp P p ↔ extremeRay p ∧ ‖p‖ = 1)
    (u : SharpEffect P) (K : OrderedCorner V u.val) (M : LorentzModel (CornerCone K) K.unit)
    (p : Atom P) (hp : p.val ≤ u.val) (hp' : atomicSharp P (u.val - p.val)) :
    ∃ v : K.space, (v : V) = p.val ∧
      (M.equiv v).1 = 1 / 2 ∧ ‖(M.equiv v).2‖ = 1 / 2 := by
  have huEff : orderEffect u.val := u.property.1
  have hpEff : orderEffect p.val := p.property.1
  have hqEff : orderEffect (u.val - p.val) := hp'.1
  have huPos : 0 ≤ u.val := huEff.1
  have hpPos : 0 ≤ p.val := hpEff.1
  have hqPos : 0 ≤ u.val - p.val := hqEff.1
  have hpId : P.sp p.val p.val = p.val := p.property.2.1
  have hqId : P.sp (u.val - p.val) (u.val - p.val) = u.val - p.val := hp'.2.1
  have hpNe : p.val ≠ 0 := p.property.2.2.1
  have hqNe : u.val - p.val ≠ 0 := hp'.2.2.1
  have hneq : p.val ≠ u.val - p.val := by
    intro heq
    have huEq : u.val = p.val + p.val := by
      calc
        u.val = p.val + (u.val - p.val) := by abel
        _ = p.val + p.val := by rw [← heq]
    have hsumEff : orderEffect (p.val + p.val) := by
      rw [← huEq]
      exact huEff
    have hcomm := P.S6_sum p.val p.val p.val hpEff hpEff hpEff hsumEff rfl rfl
    have hlin := P.S1 p.val p.val p.val hpEff hpEff hpEff hsumEff
    have hspPu : P.sp p.val u.val = u.val := by
      calc
        P.sp p.val u.val = P.sp p.val (p.val + p.val) := by rw [huEq]
        _ = P.sp p.val p.val + P.sp p.val p.val := hlin
        _ = p.val + p.val := by rw [hpId]
        _ = u.val := huEq.symm
    have hcommU : P.sp p.val u.val = P.sp u.val p.val := by
      simpa only [← huEq] using hcomm
    have hspUp : P.sp u.val p.val = u.val := hcommU.symm.trans hspPu
    have hlinU := P.S1 u.val p.val p.val huEff hpEff hpEff hsumEff
    have hspUU : P.sp u.val u.val = u.val + u.val := by
      calc
        P.sp u.val u.val = P.sp u.val (p.val + p.val) := by rw [huEq]
        _ = P.sp u.val p.val + P.sp u.val p.val := hlinU
        _ = u.val + u.val := by rw [hspUp]
    have huAdd : u.val = u.val + u.val := u.property.2.symm.trans hspUU
    have huZero : u.val = 0 := by
      have h : u.val + 0 = u.val + u.val := by simpa using huAdd
      exact (add_left_cancel h).symm
    have hpZero : p.val = 0 := le_antisymm (by simpa [huZero] using hp) hpPos
    exact hpNe hpZero
  have hpLower : -((1 : ℝ) • u.val) ≤ p.val := by
    rw [one_smul]
    have hneg : -u.val ≤ 0 := by
      apply OrderUnitSpace.le_of_sub_nonneg
      simpa using huPos
    exact hneg.trans hpPos
  have hpSpace : p.val ∈ K.space := (K.membership p.val).2
    ⟨1, by norm_num, hpLower, by simpa [one_smul] using hp⟩
  have hqUpper : u.val - p.val ≤ u.val :=
    OrderUnitSpace.le_of_sub_nonneg (by
      have heq : u.val - (u.val - p.val) = p.val := by abel
      rw [heq]
      exact hpPos)
  have hqLower : -((1 : ℝ) • u.val) ≤ u.val - p.val := by
    rw [one_smul]
    have hneg : -u.val ≤ 0 := by
      apply OrderUnitSpace.le_of_sub_nonneg
      simpa using huPos
    exact hneg.trans hqPos
  have hqSpace : u.val - p.val ∈ K.space := (K.membership (u.val - p.val)).2
    ⟨1, by norm_num, hqLower, by simpa [one_smul] using hqUpper⟩
  let v : K.space := ⟨p.val, hpSpace⟩
  let w : K.space := ⟨u.val - p.val, hqSpace⟩
  have hvV : (v : V) = p.val := rfl
  have hvCone : v ∈ CornerCone K := by
    change 0 ≤ (v : V)
    exact hpPos
  have hwCone : w ∈ CornerCone K := by
    change 0 ≤ (w : V)
    exact hqPos
  have hsum : v + w = K.unit := by
    apply Subtype.ext
    change p.val + (u.val - p.val) = (K.unit : V)
    rw [K.unit_eq]
    abel
  have hcoords : M.equiv v + M.equiv w = (1, 0) := by
    calc
      M.equiv v + M.equiv w = M.equiv (v + w) := (M.equiv.map_add v w).symm
      _ = M.equiv K.unit := congrArg M.equiv hsum
      _ = (1, 0) := M.unit
  let a : ℝ := (M.equiv v).1
  let x : Vec M.d := (M.equiv v).2
  let b : ℝ := (M.equiv w).1
  let y : Vec M.d := (M.equiv w).2
  have htime : a + b = 1 := by
    have h := congrArg Prod.fst hcoords
    simpa [a, b] using h
  have hspace : x + y = 0 := by
    have h := congrArg Prod.snd hcoords
    simpa [x, y] using h
  have hconeP : ‖x‖ ≤ a := by
    simpa [CornerCone, a, x] using (M.cone v).mp hvCone
  have hconeQ : ‖y‖ ≤ b := by
    simpa [CornerCone, b, y] using (M.cone w).mp hwCone
  have hy : y = -x := by
    have h := congrArg (fun z : Vec M.d => z - x) hspace
    simpa [add_comm] using h
  have hcoordP : M.equiv v = (a, x) := by
    apply Prod.ext <;> rfl
  have hcoordQ : M.equiv w = (b, y) := by
    apply Prod.ext <;> rfl
  have hboundary {z : K.space} {s : ℝ} {ξ : Vec M.d}
      (hcoord : M.equiv z = (s, ξ)) (hcone : ‖ξ‖ ≤ s)
      (hext : extremeRay (z : V)) (hξ : ξ ≠ 0) : ‖ξ‖ = s := by
    rcases lt_or_eq_of_le hcone with hlt | heq
    · let z₁ : K.space := M.equiv.symm (s - ‖ξ‖, 0)
      let z₂ : K.space := M.equiv.symm (‖ξ‖, ξ)
      have hsr : 0 ≤ s - ‖ξ‖ := sub_nonneg.mpr hlt.le
      have hz₁Cone : z₁ ∈ CornerCone K := by
        apply (M.cone z₁).2
        simpa [z₁] using hsr
      have hz₂Cone : z₂ ∈ CornerCone K := by
        apply (M.cone z₂).2
        simp [z₂]
      have hsplit : z₁ + z₂ = z := by
        apply M.equiv.injective
        calc
          M.equiv (z₁ + z₂) = M.equiv z₁ + M.equiv z₂ := M.equiv.map_add _ _
          _ = (s - ‖ξ‖, 0) + (‖ξ‖, ξ) := by simp [z₁, z₂]
          _ = (s, ξ) := by simp [sub_add_cancel]
          _ = M.equiv z := hcoord.symm
      have hsplitV : (z₁ : V) + (z₂ : V) = (z : V) := by
        have h := congrArg (fun q : K.space => (q : V)) hsplit
        simpa using h
      have hdiff : (z : V) - (z₁ : V) = (z₂ : V) := by
        rw [← hsplitV]
        abel
      have hz₁le : (z₁ : V) ≤ (z : V) :=
        OrderUnitSpace.le_of_sub_nonneg (by rw [hdiff]; exact hz₂Cone)
      rcases hext.2.2 (z₁ : V) hz₁Cone hz₁le with ⟨t, _, hscale⟩
      have hscale' : z₁ = t • z := by
        apply Subtype.ext
        exact hscale
      have hscaleCoord : M.equiv z₁ = t • (s, ξ) := by
        have h := congrArg M.equiv hscale'
        simpa [hcoord] using h
      have hsecond := congrArg Prod.snd hscaleCoord
      have htξ : t • ξ = 0 := by simpa [z₁] using hsecond.symm
      have htZero : t = 0 := (smul_eq_zero.mp htξ).resolve_right hξ
      have hfirst := congrArg Prod.fst hscaleCoord
      have hfalse : s - ‖ξ‖ = 0 := by simpa [z₁, htZero] using hfirst
      linarith
    · exact heq
  have hxNe : x ≠ 0 := by
    intro hx0
    have hpScalar : p.val = a • u.val := by
      have hvPair : M.equiv v = (a, 0) := by
        apply Prod.ext
        · rfl
        · exact hx0
      have hvUnit : M.equiv (a • K.unit) = (a, 0) := by
        rw [M.equiv.map_smul, M.unit]
        simp
      have hvEq : v = a • K.unit := M.equiv.injective (hvPair.trans hvUnit.symm)
      have h := congrArg (fun z : K.space => (z : V)) hvEq
      simpa [K.unit_eq] using h
    have hqScalar : u.val - p.val = b • u.val := by
      have hy0 : y = 0 := by rw [hy, hx0]; simp
      have hwPair : M.equiv w = (b, 0) := by
        apply Prod.ext
        · rfl
        · exact hy0
      have hwUnit : M.equiv (b • K.unit) = (b, 0) := by
        rw [M.equiv.map_smul, M.unit]
        simp
      have hwEq : w = b • K.unit := M.equiv.injective (hwPair.trans hwUnit.symm)
      have h := congrArg (fun z : K.space => (z : V)) hwEq
      simpa [K.unit_eq] using h
    rcases le_total a b with hab | hba
    · have hpq : p.val ≤ u.val - p.val := by
        apply OrderUnitSpace.le_of_sub_nonneg
        rw [hqScalar, hpScalar, ← sub_smul]
        exact OrderUnitSpace.smul_nonneg' (sub_nonneg.mpr hab) huPos
      rcases hp'.2.2.2 p.val hpEff hpId hpq with hzero | heq
      · exact (hpNe hzero).elim
      · exact hneq heq
    · have hqp : u.val - p.val ≤ p.val := by
        apply OrderUnitSpace.le_of_sub_nonneg
        rw [hqScalar, hpScalar, ← sub_smul]
        exact OrderUnitSpace.smul_nonneg' (sub_nonneg.mpr hba) huPos
      rcases p.property.2.2.2 (u.val - p.val) hqEff hqId hqp with hzero | heq
      · exact (hqNe hzero).elim
      · exact hneq heq.symm
  have hboundaryP : ‖x‖ = a := hboundary hcoordP hconeP
    ((hatom p.val).mp p.property).1 hxNe
  have hyNe : y ≠ 0 := by
    intro hy0
    apply hxNe
    have : x = 0 := by
      have h := hspace
      rw [hy0] at h
      simpa using h
    exact this
  have hboundaryQ : ‖y‖ = b := hboundary hcoordQ hconeQ
    ((hatom (u.val - p.val)).mp hp').1 hyNe
  have hnorm : ‖x‖ = 1 / 2 := by
    have hnxy : ‖x‖ = ‖y‖ := by rw [hy]; simp
    have hab : a = b := hboundaryP.symm.trans (hnxy.trans hboundaryQ)
    have ha : a = 1 / 2 := by linarith [htime, hab]
    exact hboundaryP.trans ha
  refine ⟨v, hvV, ?_, ?_⟩
  · change a = 1 / 2
    rw [← hboundaryP]
    exact hnorm
  · exact hnorm

/-- A positive linear functional saturating a half-time boundary point has the corresponding
Euclidean inner-product formula. -/
theorem lorentz_corner_transition_2 {d : ℕ} (φ : (ℝ × Vec d) →ₗ[ℝ] ℝ)
    (hpos : ∀ z : ℝ × Vec d, ‖z.2‖ ≤ z.1 → 0 ≤ φ z)
    (hunit : φ (1, 0) = 1) (v : ℝ × Vec d)
    (ht : v.1 = 1 / 2) (hn : ‖v.2‖ = 1 / 2) (hv : φ v = 1) :
    ∀ z : ℝ × Vec d, φ z = z.1 + 2 * inner ℝ v.2 z.2 := by
  let ψ : Vec d → ℝ := fun x => φ (0, x)
  have hdecomp (a : ℝ) (x : Vec d) : φ (a, x) = a + ψ x := by
    have heq : (a, x) = (a, (0 : Vec d)) + (0, x) := by ext <;> simp
    rw [heq, map_add]
    have hfirst : φ (a, 0) = a := by
      have hs : (a, (0 : Vec d)) = a • (1, (0 : Vec d)) := by ext <;> simp
      rw [hs, map_smul, hunit]
      simp
    rw [hfirst]
  have hψadd (x y : Vec d) : ψ (x + y) = ψ x + ψ y := by
    dsimp [ψ]
    have heq : ((0 : ℝ), x + y) = (0, x) + (0, y) := by ext <;> simp
    rw [heq, map_add]
  have hψsmul (r : ℝ) (x : Vec d) : ψ (r • x) = r * ψ x := by
    dsimp [ψ]
    have heq : ((0 : ℝ), r • x) = r • (0, x) := by ext <;> simp
    rw [heq, map_smul]
    simp
  have hψneg (x : Vec d) : ψ (-x) = -ψ x := by
    have h := hψsmul (-1) x
    simpa using h
  have hψbound (x : Vec d) : -‖x‖ ≤ ψ x ∧ ψ x ≤ ‖x‖ := by
    have hp : 0 ≤ φ (‖x‖, x) := hpos _ (by simp)
    have hm : 0 ≤ φ (‖x‖, -x) := hpos _ (by simp)
    rw [hdecomp] at hp hm
    rw [hψneg] at hm
    constructor <;> linarith
  have hψsq (x : Vec d) : (ψ x) ^ 2 ≤ ‖x‖ ^ 2 := by
    rcases hψbound x with ⟨hl, hr⟩
    have h1 : 0 ≤ ‖x‖ - ψ x := sub_nonneg.mpr hr
    have h2 : 0 ≤ ‖x‖ + ψ x := by linarith
    have hh := mul_nonneg h1 h2
    nlinarith
  have hsat : ψ v.2 = 1 / 2 := by
    have hv' : 1 = v.1 + ψ v.2 := by
      calc
        1 = φ v := hv.symm
        _ = φ (v.1, v.2) := by cases v; rfl
        _ = v.1 + ψ v.2 := hdecomp v.1 v.2
    rw [ht] at hv'
    linarith
  let u : Vec d := (2 : ℝ) • v.2
  have huval : ψ u = 1 := by
    change ψ ((2 : ℝ) • v.2) = 1
    rw [hψsmul, hsat]
    norm_num
  have hunorm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul]
    simp [hn]
  have huu : inner ℝ u u = 1 := by
    rw [real_inner_self_eq_norm_sq, hunorm]
    norm_num
  have hperp (y : Vec d) (hy : inner ℝ u y = 0) : ψ y = 0 := by
    let p : ℝ := ψ y
    let N : ℝ := ‖y‖ ^ 2
    let D : ℝ := 1 + N
    let t : ℝ := p / D
    have hN : 0 ≤ N := by dsimp [N]; positivity
    have hD : 0 < D := by dsimp [D]; linarith
    have htD : D * t = p := by
      dsimp [t]
      field_simp
    have hnrm : ‖u + t • y‖ ^ 2 = 1 + t ^ 2 * ‖y‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right, hy, mul_zero, hunorm, norm_smul]
      rw [Real.norm_eq_abs, mul_pow, sq_abs]
      norm_num
    have hlin : ψ (u + t • y) = 1 + t * p := by
      rw [hψadd, huval, hψsmul]
    have hi := hψsq (u + t • y)
    rw [hlin, hnrm] at hi
    have hmul := mul_le_mul_of_nonneg_left hi (sq_nonneg D)
    have hleft : D * (1 + t * p) = D + p ^ 2 := by
      calc
        D * (1 + t * p) = D + (D * t) * p := by ring
        _ = D + p ^ 2 := by rw [htD]; ring
    have hright : D ^ 2 * (1 + t ^ 2 * N) = D ^ 2 + p ^ 2 * N := by
      calc
        D ^ 2 * (1 + t ^ 2 * N) = D ^ 2 + (D * t) ^ 2 * N := by ring
        _ = D ^ 2 + p ^ 2 * N := by rw [htD]
    have hfinal : (D + p ^ 2) ^ 2 ≤ D ^ 2 + p ^ 2 * N := by
      nlinarith [hmul, hleft, hright]
    have hprod : 0 ≤ N * p ^ 2 := mul_nonneg hN (sq_nonneg p)
    dsimp [p, N, D] at hfinal hN hprod ⊢
    nlinarith [sq_nonneg p, sq_nonneg (p ^ 2), hprod]
  have hψformula (x : Vec d) : ψ x = inner ℝ u x := by
    let c : ℝ := inner ℝ u x
    have hvv : inner ℝ u (c • u) = c := by
      rw [real_inner_smul_right, huu]
      simp
    have horth : inner ℝ u (x - c • u) = 0 := by
      rw [inner_sub_right, hvv]
      dsimp [c]
      ring
    have hzero := hperp (x - c • u) horth
    have hdiff : ψ (x - c • u) = ψ x - c := by
      rw [sub_eq_add_neg, hψadd, hψneg, hψsmul, huval]
      dsimp [c]
      ring
    rw [hdiff] at hzero
    linarith
  intro z
  rw [hdecomp, hψformula]
  change z.1 + inner ℝ ((2 : ℝ) • v.2) z.2 = z.1 + 2 * inner ℝ v.2 z.2
  rw [real_inner_smul_left]

/-- Van de Wetering Proposition 28. The atom and
its sharp complement in the corner are both nonzero extreme rays.
Under a unital Lorentz model they have time component 1/2 and opposite
spatial components. A normalized positive functional equal to one on
an atom is forced by equality in Cauchy–Schwarz. Use its explicit formula. -/
theorem lorentz_corner_transition (P : OrderProduct V)
    (hatom : ∀ p, atomicSharp P p ↔ extremeRay p ∧ ‖p‖ = 1)
    (u : SharpEffect P) (K : OrderedCorner V u.val) (M : LorentzModel (CornerCone K) K.unit)
    (p q : Atom P) (hp : p.val ≤ u.val) (hq : q.val ≤ u.val)
    (hp' : atomicSharp P (u.val - p.val)) (hq' : atomicSharp P (u.val - q.val))
    (ωp ωq : V →ₗ[ℝ] ℝ) (hωp : AState P p ωp) (hωq : AState P q ωq) :
    ωp q.val = ωq p.val := by
  obtain ⟨vp, hvp, hpt, hpn⟩ := lorentz_corner_transition_1 P hatom u K M p hp hp'
  obtain ⟨vq, hvq, hqt, hqn⟩ := lorentz_corner_transition_1 P hatom u K M q hq hq'
  have formula (r : Atom P) (hr : r.val ≤ u.val) (ω : V →ₗ[ℝ] ℝ)
      (hω : AState P r ω) (v : K.space) (hv : (v : V) = r.val)
      (hvt : (M.equiv v).1 = 1 / 2) (hvn : ‖(M.equiv v).2‖ = 1 / 2) (z : K.space) :
      ω (z : V) = (M.equiv z).1 + 2 * inner ℝ (M.equiv v).2 (M.equiv z).2 := by
    have hωu : ω (K.unit : V) = 1 := by
      rw [K.unit_eq]
      apply le_antisymm
      · have h := hω.1 _ (OrderUnitSpace.sub_nonneg_of_le u.property.1.2)
        rw [map_sub, hω.2.1] at h
        exact sub_nonneg.mp h
      · have h := hω.1 _ (OrderUnitSpace.sub_nonneg_of_le hr)
        rw [map_sub, hω.2.2] at h
        exact sub_nonneg.mp h
    let φ := (ω.comp K.space.subtype).comp M.equiv.symm.toLinearMap
    have hφ (z : K.space) : φ (M.equiv z) = ω (z : V) := by
      change ω (M.equiv.symm (M.equiv z) : K.space) = _
      rw [LinearEquiv.symm_apply_apply]
    have hpos (z : ℝ × Vec M.d) (hz : ‖z.2‖ ≤ z.1) : 0 ≤ φ z := by
      have hm : M.equiv.symm z ∈ CornerCone K :=
        (M.cone _).mpr (by simpa only [LinearEquiv.apply_symm_apply] using hz)
      exact hω.1 _ hm
    have hu : φ (1, 0) = 1 := by rw [← M.unit, hφ, hωu]
    have he : φ (M.equiv v) = 1 := by rw [hφ, hv, hω.2.2]
    rw [← hφ z]
    exact lorentz_corner_transition_2 φ hpos hu _ hvt hvn he _
  have h1 := formula p hp ωp hωp vp hvp hpt hpn vq
  have h2 := formula q hq ωq hωq vq hvq hqt hqn vp
  rw [hvq, hqt] at h1
  rw [hvp, hpt] at h2
  rw [h1, h2, real_inner_comm (M.equiv vp).2 (M.equiv vq).2]

/-- Van de Wetering Sections III.1–III.4 through
Proposition 29. Construct the states, then compare each distinct pair
inside its rank-two corner. -/
theorem symmetric_atomic_states (P : OrderProduct V)
    (harch : ArchimedeanCone V) (hnorm : OrderNorm V)
    (hresolution : ∀ x : V, atomicResolution P x) (_hhom : homogeneous V) :
    ∃ ω : {p : V // atomicSharp P p} → (V →ₗ[ℝ] ℝ),
      (∀ p x, 0 ≤ x → 0 ≤ ω p x) ∧
      (∀ p, ω p (orderUnit V) = 1 ∧ ω p p.val = 1) ∧
      (∀ p q, ω p q.val = ω q p.val) ∧
      (∀ (p q : {p : V // atomicSharp P p}), P.sp p.val q.val = 0 → ω p q.val = 0) := by
  -- The order norm makes the additive extension continuous, hence real linear.
  obtain ⟨L, hunit, hright, hscale⟩ :=
    left_maps_unit_and_scaling P (Selectors.positive_left_extensions_of_orderNorm hnorm P)
  obtain ⟨horder, hdiff, hadd⟩ := sharp_order_rules P L hright
  have hbelow p a hp ha := (horder p a hp ha).1
  have hzero p a hp ha := (horder p a hp ha).2
  obtain ⟨hceil, join, hjoin⟩ := sharp_ceiling_and_join P L hresolution hbelow hadd
  have hatom := atoms_are_normalized_rays P L hnorm hresolution hceil hright hbelow
  have hauto := strictly_positive_left_map_equiv P L hunit hscale hresolution
  have hcompress := compress_atom P L hnorm hatom hauto
  have hcompceil := sharp_complement_compression_ceiling P L hresolution hceil join hjoin hright
  have hcover := join_atom_covers P join hjoin hdiff hcompress hcompceil
  have hcard := atomic_frame_cardinality P join hjoin (fun p q h => (hcover p q h).1) hzero hadd
  obtain ⟨ω, hω, horth⟩ := atomic_left_map_states P L hright hatom
  refine ⟨ω, fun p => (hω p).1, fun p => (hω p).2, ?_, horth⟩
  intro p q
  by_cases hpq : p = q
  · subst q
    rfl
  let pp : SharpEffect P := ⟨p.val, p.property.1, p.property.2.1⟩
  let qq : SharpEffect P := ⟨q.val, q.property.1, q.property.2.1⟩
  let u := join pp qq
  have hp : p.val ≤ u.val := (hjoin pp qq).1
  have hq : q.val ≤ u.val := (hjoin pp qq).2.1
  have hle (r s : Atom P) (hne : r ≠ s) : ¬ r.val ≤ s.val := by
    intro h
    rcases s.property.2.2.2 r.val r.property.1 r.property.2.1 h with hz | heq
    · exact r.property.2.2.1 hz
    · exact hne (Subtype.ext heq)
  have hp' : atomicSharp P (u.val - p.val) := (hcover pp q (hle q p (Ne.symm hpq))).2
  have hu' : (join qq pp).val = u.val :=
    le_antisymm ((hjoin qq pp).2.2 u hq hp) ((hjoin pp qq).2.2 _ (hjoin qq pp).2.1 (hjoin qq pp).1)
  have hq' : atomicSharp P (u.val - q.val) := hu' ▸ (hcover qq p (hle p q hpq)).2
  have hframe : ∃ ps : Fin 2 → V, AtomFrame P u.val ps := by
    let ps : Fin 2 → V := ![p.val, u.val - p.val]
    have horth' : P.sp p.val (u.val - p.val) = 0 := by
      apply (hzero p.val _ pp.property hp'.1).2
      exact OrderUnitSpace.le_of_sub_nonneg (by
        simpa only [sub_sub_sub_cancel_right] using OrderUnitSpace.sub_nonneg_of_le u.property.1.2)
    refine ⟨ps, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro i
      fin_cases i
      · exact ⟨pp.property, p.property.2.2.1⟩
      · exact ⟨⟨hp'.1, hp'.2.1⟩, hp'.2.2.1⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact horth'
      · exact P.S4 _ _ p.property.1 hp'.1 horth'
      · exact (hij rfl).elim
    · simp [ps, Fin.sum_univ_two]
    · intro i
      fin_cases i
      · exact p.property
      · exact hp'
  obtain ⟨p₀, hp₀⟩ := hframe
  obtain ⟨K, hK⟩ := corner_positive_cone harch hnorm u.val u.property.1.1
  have hspec : RankTwoSpectra (CornerCone K) K.unit := by
    constructor
    intro x
    obtain ⟨r, s, a, b, hr, hs, hrs, hsum, hx, hc⟩ :=
      two_atom_corner_spectra P L hresolution hbelow hdiff hzero hadd
        (fun u {n m} {p q} => hcard u (n := n) (m := m) (p := p) (q := q)) u p₀ hp₀ K x
    refine ⟨r, s, a, b, hsum, hr.1.1, fun h => hr.2.2.1 (congrArg Subtype.val h),
      hs.1.1, fun h => hs.2.2.1 (congrArg Subtype.val h), hx, hc, ?_⟩
    exact corner_frame_rescalings P L hright hscale u K r s ⟨hr.1, hr.2.1⟩ ⟨hs.1, hs.2.1⟩ hrs hsum
  obtain ⟨M⟩ := rank_two_corner_lorentz hK hspec
  exact lorentz_corner_transition P hatom u K M p q hp hq hp' hq' _ _ (hω p) (hω q)

/-- Van de Wetering Proposition 30.
Extend the atomic transition pairing bilinearly using symmetry.
In an atomic resolution its squared norm is the sum of squares;
testing against each atom detects positivity of every coefficient. -/
theorem atomic_states_self_duality (P : OrderProduct V)
    (hresolution : ∀ x : V, atomicResolution P x)
    (ω : {p : V // atomicSharp P p} → (V →ₗ[ℝ] ℝ))
    (hpos : ∀ p x, 0 ≤ x → 0 ≤ ω p x)
    (hunit : ∀ p, ω p (orderUnit V) = 1 ∧ ω p p.val = 1)
    (hsymm : ∀ p q, ω p q.val = ω q p.val)
    (horth : ∀ (p q : {p : V // atomicSharp P p}), P.sp p.val q.val = 0 → ω p q.val = 0) :
    selfDual V := by
  classical
  choose n p c ha ho _htotal hx hc _hstrict using hresolution
  let a (x : V) (i : Fin (n x)) : Atom P := ⟨p x i, ha x i⟩
  have hdecomp (x : V) : x = ∑ i, c x i • (a x i).val := hx x
  let F (x : V) : V →ₗ[ℝ] ℝ := ∑ i, c x i • ω (a x i)
  have hFsum (x y : V) : F x y = ∑ i, c x i * ω (a x i) y := by
    simp only [F, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have hωsum (q : Atom P) (x : V) : ω q x = ∑ i, c x i * ω q (a x i).val := by
    simpa only [map_sum, map_smul, smul_eq_mul] using congrArg (fun y => ω q y) (hdecomp x)
  have hatom_eval (x : V) (q : Atom P) : F x q.val = ω q x := by
    rw [hFsum, hωsum q x]
    exact Finset.sum_congr rfl (fun i _ => by rw [hsymm (a x i) q])
  have hFsymm (x y : V) : F x y = F y x := by
    calc
      F x y = F x (∑ i, c y i • (a y i).val) := congrArg (fun z => F x z) (hdecomp y)
      _ = F y x := by simp only [map_sum, map_smul, smul_eq_mul, hatom_eval, hFsum y x]
  have hcoeff (x : V) (i : Fin (n x)) : ω (a x i) x = c x i := by
    rw [hωsum, Finset.sum_eq_single i, (hunit (a x i)).2, mul_one]
    · intro j _ hji
      rw [horth _ _ (ho x i j hji.symm), mul_zero]
    · simp
  -- Extend the pairing linearly from a finite basis.
  let b := Module.finBasis ℝ V
  let B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := b.constr ℝ (fun i => F (b i))
  have hB (x y : V) : B x y = F x y := by
    rw [hFsymm x y]
    calc
      B x y = ∑ i, b.equivFun x i • F y (b i) := by
        simp only [B, Module.Basis.constr_apply_fintype, LinearMap.sum_apply, LinearMap.smul_apply]
        exact Finset.sum_congr rfl (fun i _ => by rw [hFsymm (b i) y])
      _ = F y x := by
        simpa only [map_sum, map_smul] using congrArg (fun z => F y z) (b.sum_equivFun x)
  refine ⟨B, fun x y => by simpa only [hB] using hFsymm x y, ?_, ?_⟩
  · intro x hx0
    obtain ⟨i, hi⟩ : ∃ i, c x i ≠ 0 := by
      by_contra! h
      exact hx0 (by simpa [h] using hdecomp x)
    rw [hB, hFsum]
    simp only [hcoeff, ← pow_two]
    exact Finset.sum_pos' (fun j _ => sq_nonneg (c x j))
      ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  · intro x
    constructor
    · intro hx0 y hy
      rw [hB, hFsum]
      exact Finset.sum_nonneg (fun i _ => mul_nonneg ((hc x).1 hx0 i) (hpos _ y hy))
    · intro ht
      apply (hc x).2
      intro i
      simpa only [hB, hatom_eval, hcoeff] using ht (a x i).val (ha x i).1.1

end TwoCopies.Selectors.Reconstruction
