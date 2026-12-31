module

public import EuclideanJordan.Connection
public import TwoCopies.JordanClass.Classification
public import TwoCopies.Selectors.Reconstruction
public import TwoCopies.Master.Coordinates
public import TwoCopies.Master.Reduction
public import TwoCopies.Omnibus.Sharp
public import TwoCopies.Split.Foundation.FrameCalculus
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.Tactic.FinCases

@[expose] public section

/- The proof of John van de Wetering’s Theorem 3 (arXiv:1803.11139v3) by a dimension count. -/
noncomputable section
open EuclideanJordan
open scoped TensorProduct

namespace TwoCopies.Models

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

/-- In coordinates adapted to the given frame, evaluation at (i,j) is a real
linear isomorphism from the simultaneous half-eigenspace onto the coefficients.
The support calculation follows Master.frame_generator and needs no associativity. -/
theorem block_finrank {K : Type} [NonAssocRing K] [StarRing K] [Module ℝ K] [Nontrivial K]
    {m n : ℕ} (M : MatrixModel J K (· * ·) star 1 m)
    (hreal : ∀ x : K, star x = x → ∃ r : ℝ, x = r • (1 : K))
    (F : JordanFrame J n) (i j : Fin n) (hij : i ≠ j)
    (S : Submodule ℝ J) (hS : ∀ x, x ∈ S ↔ x ∈ Block F i j) :
    Module.finrank ℝ S = Module.finrank ℝ K := by
  obtain ⟨_, N, B_frame⟩ := Master.labelled_model M hreal F
  let B := N.map
  have B_inj : Function.Injective B := N.injective
  have B_mul (x y : J) : B (x * y) = (1/2 : ℝ) • (B x * B y + B y * B x) := N.product x y
  have B_herm (x : J) : (B x).IsHermitian := Matrix.IsHermitian.ext ((N.range _).mp ⟨x, rfl⟩)
  have B_range (A) (h : Matrix.IsHermitian A) : ∃ x, B x = A := (N.range _).mpr h.apply
  change ∀ i, B (F.p i) = coordDiag i at B_frame
  -- Identify each Peirce block with its single coordinate.
  have diag_eq (i : Fin n) : (coordDiag i : Matrix (Fin n) (Fin n) K) =
      Matrix.single i i 1 := by
    ext a b
    simp only [coordDiag, Matrix.single_apply,
      show (i = a ∧ i = b) ↔ (a = i ∧ b = i) from and_congr eq_comm eq_comm]
  have slot_eq (i j : Fin n) (hij : i ≠ j) (z : K) :
      coordSlot star i j z = Matrix.single i j z + Matrix.single j i (star z) := by
    ext a b
    simp only [coordSlot, Matrix.add_apply, Matrix.single_apply,
      show (i = a ∧ j = b) ↔ (a = i ∧ b = j) from and_congr eq_comm eq_comm,
      show (j = a ∧ i = b) ↔ (a = j ∧ b = i) from and_congr eq_comm eq_comm]
    by_cases h : a = i ∧ b = j
    · obtain ⟨rfl, rfl⟩ := h
      simp [hij]
    · simp [h]
  have B_peirce (i : Fin n) (x : J) :
      F.p i * x = (1/2 : ℝ) • x ↔ coordDiag i * B x + B x * coordDiag i = B x := by
    rw [← B_inj.eq_iff, B_mul, B_frame, map_smul]
    exact smul_right_inj (by norm_num : (1/2 : ℝ) ≠ 0)
  have block_of_slot (i j : Fin n) (hij : i ≠ j) (x : J) (z : K)
      (hx : B x = coordSlot star i j z) : x ∈ Block F i j := by
    change (F.p i * x = _) ∧ (F.p j * x = _)
    rw [B_peirce, B_peirce, hx, diag_eq, diag_eq, slot_eq _ _ hij]
    simp [mul_add, add_mul, hij, hij.symm, add_comm]
  have block_support (i j : Fin n) (hij : i ≠ j) (x : J) (hx : x ∈ Block F i j) :
      B x = coordSlot star i j (B x i j) := by
    have ⟨hi, hj⟩ : F.p i * x = (1/2 : ℝ) • x ∧ F.p j * x = (1/2 : ℝ) • x := hx
    ext a b
    by_cases hab : a = i ∧ b = j
    · obtain ⟨rfl, rfl⟩ := hab
      simp [coordSlot]
    by_cases hba : a = j ∧ b = i
    · obtain ⟨ha, hb⟩ := hba
      simpa [coordSlot, ha, hb, hij.symm] using ((B_herm x).apply j i).symm
    have entry_zero (k : Fin n) (hk : F.p k * x = (1/2 : ℝ) • x)
        (ha : a ≠ k) (hb : b ≠ k) : B x a b = 0 := by
      have h := congrArg (fun C : Matrix (Fin n) (Fin n) K => C a b) ((B_peirce k x).mp hk)
      simpa [Matrix.add_apply, diag_eq, ha, hb] using h.symm
    simp only [coordSlot, if_neg hab, if_neg hba]
    by_cases hai : a = i
    · exact entry_zero j hj (fun h => hij (hai.symm.trans h)) (fun h => hab ⟨hai, h⟩)
    by_cases hbi : b = i
    · exact entry_zero j hj (fun h => hba ⟨h, hbi⟩) (fun h => hij (hbi.symm.trans h))
    · exact entry_zero i hi hai hbi
  have slot_range (i j : Fin n) (hij : i ≠ j) (z : K) : ∃ x, B x = coordSlot star i j z := by
    apply B_range
    rw [Matrix.IsHermitian, slot_eq i j hij]
    simp [Matrix.conjTranspose_single, add_comm]
  let read : S →ₗ[ℝ] K :=
    { toFun := fun x => B x.val i j
      map_add' := by intro x y; simp
      map_smul' := by intro c x; simp }
  apply LinearEquiv.finrank_eq (LinearEquiv.ofBijective read _)
  constructor
  · intro x y h
    change B x.val i j = B y.val i j at h
    apply Subtype.ext
    apply B_inj
    rw [block_support i j hij _ ((hS _).mp x.property),
        block_support i j hij _ ((hS _).mp y.property), h]
  · intro z
    obtain ⟨x, hx⟩ := slot_range i j hij z
    refine ⟨⟨x, (hS _).mpr (block_of_slot i j hij x z hx)⟩, ?_⟩
    change B x i j = z
    rw [hx]
    simp [coordSlot]

end TwoCopies.Models

namespace TwoCopies.Models

/-- The Cayley–Dickson structure used in Master.albert_differential_zero.
Pass these operations explicitly so they never override the product instances. -/
abbrev octRing : NonAssocRing Oct :=
    { toAddCommGroup := inferInstance
      one := octOne
      mul := octMul
      natCast := fun n => ((n : Quaternion ℝ), 0)
      natCast_zero := by
        change ((↑(0 : ℕ), 0) : Oct) = 0
        simp
      natCast_succ := fun n => by
        change ((↑(n + 1), 0) : Oct) = ((↑n, 0) : Oct) + octOne
        simp [octOne]
      intCast := fun n => ((n : Quaternion ℝ), 0)
      intCast_ofNat := fun n => by
        change ((↑(Int.ofNat n), 0) : Oct) = (↑n, 0)
        simp
      intCast_negSucc := fun n => by
        change ((↑(Int.negSucc n), 0) : Oct) = -((↑(n + 1), 0) : Oct)
        simp
      zero_mul := fun x => by
        change octMul 0 x = 0
        apply Prod.ext <;> simp [octMul]
      mul_zero := fun x => by
        change octMul x 0 = 0
        apply Prod.ext <;> simp [octMul]
      one_mul := fun x => by
        change octMul octOne x = x
        simp [octOne, octMul]
      mul_one := fun x => by
        change octMul x octOne = x
        simp [octOne, octMul]
      left_distrib := fun x y z => by
        change octMul x (y + z) = octMul x y + octMul x z
        apply Prod.ext <;> simp [octMul, mul_add, add_mul] <;> abel
      right_distrib := fun x y z => by
        change octMul (x + y) z = octMul x z + octMul y z
        apply Prod.ext <;> simp [octMul, mul_add, add_mul] <;> abel }

abbrev octStar : @StarRing Oct octRing.toNonUnitalNonAssocRing.toNonUnitalNonAssocSemiring := by
  have hinv : Function.Involutive octConj := by
    intro x
    simp [octConj]
  have hmul (x y : Oct) : octConj (octMul x y) = octMul (octConj y) (octConj x) := by
    apply Prod.ext <;> simp [octConj, octMul, add_comm]
  have hadd (x y : Oct) : octConj (x + y) = octConj x + octConj y := by
    simp [octConj, add_comm]
  exact @StarRing.mk Oct octRing.toNonUnitalNonAssocRing.toNonUnitalNonAssocSemiring
    (@StarMul.mk Oct ⟨octMul⟩ (@InvolutiveStar.mk Oct ⟨octConj⟩ hinv) hmul) hadd

theorem octRealPart (x : Oct) (hx : octConj x = x) : ∃ r : ℝ, x = r • octOne := by
    have h1 : star x.1 = x.1 := congrArg Prod.fst hx
    have h2 : -x.2 = x.2 := congrArg Prod.snd hx
    have hz : x.2 = 0 := by
      have hs : (2 : ℝ) • x.2 = 0 := by
        rw [two_smul]
        exact neg_eq_iff_add_eq_zero.mp h2
      exact (smul_eq_zero.mp hs).resolve_left (by norm_num)
    refine ⟨x.1.re, ?_⟩
    apply Prod.ext
    · change x.1 = x.1.re • (1 : Quaternion ℝ)
      simpa only [← Quaternion.coe_one, ← Quaternion.coe_smul, smul_eq_mul, mul_one] using
        Quaternion.star_eq_self.mp h1
    · change x.2 = x.1.re • (0 : Quaternion ℝ)
      rw [hz, smul_zero]

end TwoCopies.Models

namespace TwoCopies.Spec.ModelsLie

variable (J : Type) [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

def blockSpace {n : ℕ} (F : JordanFrame J n) (i j : Fin n) : Submodule ℝ J where
  carrier := Block F i j
  zero_mem' := by constructor <;> simp
  add_mem' := by
    rintro x y ⟨hi, hj⟩ ⟨ki, kj⟩
    constructor <;> simp_all [mul_add, smul_add]
  smul_mem' := by
    rintro r x ⟨hi, hj⟩
    constructor
    · change F.p i * (r • x) = (1/2 : ℝ) • (r • x)
      rw [mul_smul_comm, hi, smul_comm r (1/2 : ℝ)]
    · change F.p j * (r • x) = (1/2 : ℝ) • (r • x)
      rw [mul_smul_comm, hj, smul_comm r (1/2 : ℝ)]

theorem quaternion_peirce_dimension {n r : ℕ} (hn : 3 ≤ n) (M : QuaternionModel J n)
    (F : JordanFrame J r) (i j : Fin r) (hij : i ≠ j) :
    Module.finrank ℝ (blockSpace J F i j) = 4 := by
  have realPart (x : Quaternion ℝ) (hx : star x = x) : ∃ r : ℝ, x = r • (1 : Quaternion ℝ) := by
    refine ⟨x.re, ?_⟩
    simpa only [← Quaternion.coe_one, ← Quaternion.coe_smul, smul_eq_mul, mul_one] using
      Quaternion.star_eq_self.mp hx
  exact (Models.block_finrank (K := Quaternion ℝ) M realPart F i j hij
    (blockSpace J F i j) (fun _ => Iff.rfl)).trans Quaternion.finrank_eq_four

theorem albert_peirce_dimension {r : ℕ} (M : AlbertModel J)
    (F : JordanFrame J r) (i j : Fin r) (hij : i ≠ j) :
    Module.finrank ℝ (blockSpace J F i j) = 8 := by
  refine (@Models.block_finrank J _ _ _ _ Oct Models.octRing Models.octStar
    (inferInstance : Module ℝ Oct) (inferInstance : Nontrivial Oct) 3 r
    M Models.octRealPart F i j hij (blockSpace J F i j) (fun _ => Iff.rfl)).trans ?_
  unfold Oct
  rw [Module.finrank_prod,
    Quaternion.finrank_eq_four]

def labelRank : Label → ℕ
  | .scalar => 1
  | .real n _ => n
  | .complex n _ => n
  | .quaternion n _ => n
  | .albert => 3
  | .spin _ _ => 2

theorem model_rank (ℓ : Label) (W : ModelWitness J ℓ) :
    EuclideanJordan.rank J = labelRank ℓ := by
  have realRank {n : ℕ} (M : RealModel J n) : EuclideanJordan.rank J = n := by
    obtain ⟨F, _⟩ := Master.diagonal_frame (K := ℝ) M (fun x _ => ⟨x, by simp⟩)
    exact (Split.frame_rank F).symm
  cases ℓ with
  | scalar => exact realRank W
  | real n _ => exact realRank W
  | complex n _ =>
    obtain ⟨F, _⟩ := Master.diagonal_frame (K := ℂ) (m := n) (J := J) W (by
      intro x hx
      obtain ⟨r, rfl⟩ := Complex.conj_eq_iff_real.mp hx
      exact ⟨r, by simp⟩)
    exact (Split.frame_rank F).symm
  | quaternion n _ =>
    obtain ⟨F, _⟩ := Master.diagonal_frame (K := Quaternion ℝ) (m := n) (J := J) W (by
      intro x hx
      refine ⟨x.re, ?_⟩
      simpa only [← Quaternion.coe_one, ← Quaternion.coe_smul, smul_eq_mul, mul_one] using
        Quaternion.star_eq_self.mp hx)
    exact (Split.frame_rank F).symm
  | albert =>
    obtain ⟨F, _⟩ := @Master.diagonal_frame J _ _ _ Oct Models.octRing Models.octStar
      (inferInstance : Module ℝ Oct) (inferInstance : Nontrivial Oct) 3 W Models.octRealPart
    exact (Split.frame_rank F).symm
  | spin d hd =>
    change SpinModel J d at W
    refine le_antisymm (spin_rank_le_two W) (le_rank ?_)
    -- A spin atom and its complement witness the lower bound.
    let v : Vec d := EuclideanSpace.single ⟨0, by omega⟩ 1
    have hv : ‖v‖ = 1 := by simp [v]
    let p := W.equiv.symm (spinAtom v)
    have hp : W.equiv p = spinAtom v := W.equiv.apply_symm_apply _
    have hi : p * p = p := by
      apply W.equiv.injective
      rw [W.mul, hp]
      apply Prod.ext
      · norm_num [spinMul, spinAtom, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq, norm_smul, hv]
      · simp only [spinMul, spinAtom, ← add_smul]
        norm_num
    have hp0 : p ≠ 0 := by
      intro h
      rw [h, map_zero] at hp
      have hfst := congrArg Prod.fst hp
      norm_num [spinAtom] at hfst
    have hq0 : 1 - p ≠ 0 := by
      intro h
      rw [← sub_eq_zero.mp h, W.unit] at hp
      norm_num [spinUnit, spinAtom] at hp
    have hpq : (1 - p) * p = 0 := by rw [sub_mul, EuclideanJordanAlgebra.one_mul, hi, sub_self]
    have hqp : p * (1 - p) = 0 := (EuclideanJordanAlgebra.mul_comm _ _).trans hpq
    have hq : (1 - p) * (1 - p) = 1 - p := by
      rw [sub_mul, EuclideanJordanAlgebra.one_mul, hqp, sub_zero]
    refine ⟨![p, 1 - p], ⟨?_, ?_⟩, ?_⟩
    · intro i
      fin_cases i <;> first | exact hi | exact hq
    · intro i j h
      fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | exact hpq | exact hqp
    · intro i
      fin_cases i <;> first | exact hp0 | exact hq0

end TwoCopies.Spec.ModelsLie

open TwoCopies
namespace TwoCopies.Composite

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

/-- H-T uses the real algebraic tensor product and the sequential-product library's order-space
sequential-product axioms. Order and norm are existential on that tensor space. -/
def HT (P : TwoCopies.SequentialProduct J) : Prop :=
  ∃ (T : Type) (W : OrderUnitSpace T),
    letI : OrderUnitSpace T := W
    ∃ e : (J ⊗[ℝ] J) ≃ₗ[ℝ] T,
      (∀ x : T, (∀ ε : ℝ, 0 < ε → -(ε • TwoCopies.orderUnit T) ≤ x) → 0 ≤ x) ∧
      (∀ (x : T) (r : ℝ), 0 ≤ r →
        (‖x‖ ≤ r ↔ -(r • TwoCopies.orderUnit T) ≤ x ∧ x ≤ r • TwoCopies.orderUnit T)) ∧
      TwoCopies.orderUnit T = e ((1 : J) ⊗ₜ[ℝ] (1 : J)) ∧
      (∀ a b : TwoCopies.Effects J, TwoCopies.orderEffect (e (a.val ⊗ₜ[ℝ] b.val))) ∧
      ∃ Q : TwoCopies.OrderProduct T,
        ∀ a b c d : TwoCopies.Effects J,
          Q.sp (e (a.val ⊗ₜ[ℝ] b.val)) (e (c.val ⊗ₜ[ℝ] d.val)) =
            e ((P.sp a.val c.val) ⊗ₜ[ℝ] (P.sp b.val d.val))

/-- Effect bounds hold on each primitive coefficient of a spectral resolution. -/
theorem resolution_effect_coeff {a : J} (R : Resolution a) (ha : IsEffect a) (i : Fin R.n) :
    R.eigenvalue i ∈ Set.Icc (0 : ℝ) 1 := by
  have nonneg (b : J) (hb : Positive b) (l : Fin R.n → ℝ)
      (he : b = ∑ i, l i • R.frame.p i) : 0 ≤ l i :=
    nonneg_coeff_of_isSoS jmulₗ_comm jmulₗ_jordan jmulₗ_inner_assoc
      R.frame.orthIdem.idem R.frame.orthIdem.orth he ((positive_iff_isSoS _).mp hb)
      (R.frame.primitive i).ne_zero
  have heq : (1 : J) - a = ∑ j, (1 - R.eigenvalue j) • R.frame.p j := by
    simpa only [one_smul] using smul_unit_sub_eq R.frame.complete R.equation (1 : ℝ)
  exact ⟨nonneg _ ha.1 _ R.equation, sub_nonneg.mp (nonneg _ ha.2 _ heq)⟩

/-- On a sharp left effect, every product acts by quadratic compression. -/
theorem sharp_left (P : SequentialProduct J) (p : J) (hp : Idempotent p)
    (b : Effects J) : P.sp p b.val = Q p b.val :=
  TwoCopies.Omnibus.compression P p b.val hp b.property

/-- Every sequential product agrees with the Jordan square on equal effects. -/
theorem square_left (P : SequentialProduct J) (a : Effects J) :
    P.sp a.val a.val = a.val * a.val := by
  let R := resolve a.val
  let F : COS J R.n := ⟨R.frame.p, fun i => (R.frame.primitive i).ne_zero,
    R.frame.orthIdem.idem, R.frame.orthIdem.orth, R.frame.complete⟩
  have hmem := resolution_effect_coeff R a.property
  have h := (TwoCopies.Split.frame_calculus P F _ _ hmem hmem).2.1
  change P.sp (∑ i, R.eigenvalue i • F.p i) (∑ i, R.eigenvalue i • F.p i) = _ at h
  have he : (∑ i, R.eigenvalue i • F.p i) = a.val := R.equation.symm
  rw [he] at h
  exact h.trans (sq_of_orthIdem R.frame.orthIdem R.equation).symm

end TwoCopies.Composite

namespace TwoCopies.Composite.Qubit

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]
  {T : Type} [OrderUnitSpace T]

omit [FiniteDimensional ℝ J] in
/-- A unital order isomorphism identifies the effect intervals and, when the
target has the specified order balls, the two distances used in S2. -/
theorem order_chart (g : J ≃ₗ[ℝ] T) (hu : g 1 = orderUnit T)
    (hp : ∀ x, Positive x ↔ 0 ≤ g x)
    (hn : ∀ (x : T) (r : ℝ), 0 ≤ r →
      (‖x‖ ≤ r ↔ -(r • orderUnit T) ≤ x ∧ x ≤ r • orderUnit T)) :
    (∀ x, IsEffect x ↔ orderEffect (g x)) ∧
    ∀ x y, ouNorm (x - y) = dist (g x) (g y) := by
  have hb (x y : J) : Below x y ↔ g x ≤ g y := by
    rw [Below, hp, map_sub]
    exact ⟨OrderUnitSpace.le_of_sub_nonneg, OrderUnitSpace.sub_nonneg_of_le⟩
  constructor
  · intro x
    rw [IsEffect, hp, hb, hu]
    rfl
  · intro x y
    rw [dist_eq_norm, ← map_sub]
    generalize x - y = z
    have he (r : ℝ) (hr : 0 ≤ r) :
        ‖g z‖ ≤ r ↔ Below (-r • (1 : J)) z ∧ Below z (r • 1) := by
      rw [hb, hb, map_smul, map_smul, hu, neg_smul, hn _ _ hr]
    exact IsLeast.csInf_eq ⟨⟨norm_nonneg _, (he _ (norm_nonneg _)).mp le_rfl⟩,
      fun r hr => (he r hr.1).mpr hr.2⟩

/-- Pull the operational axioms back along an effect-preserving isometry. -/
theorem from_order (g : J ≃ₗ[ℝ] T) (hu : g 1 = orderUnit T)
    (he : ∀ x, IsEffect x ↔ orderEffect (g x))
    (hd : ∀ x y, ouNorm (x - y) = dist (g x) (g y)) (Q : OrderProduct T) :
    ∃ R : SequentialProduct J, ∀ x y, g (R.sp x y) = Q.sp (g x) (g y) := by
  let m (x y : J) := g.symm (Q.sp (g x) (g y))
  have hm (x y : J) : g (m x y) = Q.sp (g x) (g y) := g.apply_symm_apply _
  have e {x} (h : IsEffect x) := (he x).mp h
  have c {x y} (h : Compatible m x y) : Q.sp (g x) (g y) = Q.sp (g y) (g x) := by
    rw [← hm, ← hm, show m x y = m y x from h]
  refine ⟨⟨m, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hm⟩
  · intro a b ha hb
    rw [he, hm]
    exact Q.closed _ _ (e ha) (e hb)
  · intro a b d ha hb hd' hbd
    apply g.injective
    simp only [hm, map_add]
    exact Q.S1 _ _ _ (e ha) (e hb) (e hd') (by simpa only [map_add] using e hbd)
  · intro b hb a ha ε hε
    obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.mp (Q.S2 _ (e hb) (g a) (e ha)) ε hε
    refine ⟨δ, hδ, fun a' ha' hdist => ?_⟩
    rw [hd] at hdist
    rw [hd, hm, hm]
    exact h (e ha') hdist
  · intro a ha
    apply g.injective
    rw [hm, hu, Q.S3 _ (e ha)]
  · intro a b ha hb hab
    apply g.injective
    rw [hm, map_zero]
    exact Q.S4 _ _ (e ha) (e hb) (by rw [← hm, hab, map_zero])
  · intro a b d ha hb hd' hab
    apply g.injective
    simp only [hm]
    exact Q.S5 _ _ _ (e ha) (e hb) (e hd') (c hab)
  · intro a b ha hb hab
    apply g.injective
    simp only [hm, map_sub, hu]
    exact Q.S6_compl _ _ (e ha) (e hb) (c hab)
  · intro a b d ha hb hd' hbd hab had
    apply g.injective
    simp only [hm, map_add]
    exact Q.S6_sum _ _ _ (e ha) (e hb) (e hd') (by simpa only [map_add] using e hbd)
      (c hab) (c had)
  · intro a b d ha hb hd' hab had
    apply g.injective
    simp only [hm]
    exact Q.S7 _ _ _ (e ha) (e hb) (e hd') (c hab) (c had)

/-- Every vector is an affine combination of an effect and the unit. -/
theorem affine_effect (x : J) :
    ∃ (a : Effects J) (r s : ℝ), x = r • a.val - s • (1 : J) := by
  let := orderUnitSpaceOfBilinear (jmulₗ J) jmulₗ_comm jmulₗ_jordan
    jmulₗ_formallyReal (1 : J) jmulₗ_one_mul
  obtain ⟨r, hr, h⟩ := OrderUnitSpace.archimedean x
  obtain ⟨s, hs, h'⟩ := OrderUnitSpace.archimedean (-x)
  let t := r + s + 1
  have ht : 0 < t := by unfold t; positivity
  have lo : (0 : J) ≤ x + s • orderUnit J := by
    simpa using OrderUnitSpace.add_le_add_left _ _ h' x
  have hi : x + s • orderUnit J ≤ t • orderUnit J := by
    apply le_trans (OrderUnitSpace.add_le_add_right' h _)
    rw [← add_smul]
    exact OrderUnitSpace.smul_le_smul_of_le_of_nonneg (by unfold t; linarith)
      OrderUnitSpace.ousUnit_nonneg
  have he : OrderUnitSpace.IsEffect (t⁻¹ • (x + s • orderUnit J)) := by
    refine ⟨OrderUnitSpace.smul_nonneg' (inv_pos.mpr ht).le lo, ?_⟩
    have hle := OrderUnitSpace.smul_nonneg_mono t⁻¹ (inv_pos.mpr ht).le hi
    rwa [inv_smul_smul₀ ht.ne'] at hle
  rw [isEffect_ofBilinear, ← positive_iff_isSoS, ← positive_iff_isSoS] at he
  refine ⟨⟨_, he⟩, t, s, ?_⟩
  change x = t • (t⁻¹ • (x + s • (1 : J))) - s • (1 : J)
  rw [smul_inv_smul₀ ht.ne', add_sub_cancel_right]

/-- Reconstruct an EJA without specifying a cone on the tensor product.
The given order product, including its pure-tensor law, travels with it. -/
theorem reconstruct_HT (P : SequentialProduct J) (ht : HT P) :
    ∃ (O : TwoCopies.Object) (R : SequentialProduct O.V) (e : (J ⊗[ℝ] J) ≃ₗ[ℝ] O.V),
      e ((1 : J) ⊗ₜ[ℝ] (1 : J)) = 1 ∧
      (∀ a b : Effects J, IsEffect (e (a.val ⊗ₜ[ℝ] b.val))) ∧
      ∀ a b c d : Effects J, R.sp (e (a.val ⊗ₜ[ℝ] b.val)) (e (c.val ⊗ₜ[ℝ] d.val)) =
        e ((P.sp a.val c.val) ⊗ₜ[ℝ] (P.sp b.val d.val)) := by
  obtain ⟨T, W, k, harch, hn, hu, he, Q, hq⟩ := ht
  have : FiniteDimensional ℝ T := FiniteDimensional.of_injective k.symm.toLinearMap k.symm.injective
  obtain ⟨O, g, hg, hp⟩ := TwoCopies.Selectors.Reconstruction.vdw_reconstruction harch hn Q
  have unit : g.symm 1 = orderUnit T := g.symm_apply_eq.mpr hg.symm
  have pos (x : O.V) : Positive x ↔ 0 ≤ g.symm x := by rw [hp, g.apply_symm_apply]
  obtain ⟨eff, dist⟩ := order_chart g.symm unit pos hn
  obtain ⟨R, hr⟩ := from_order g.symm unit eff dist Q
  refine ⟨O, R, k.trans g, ?_, ?_, ?_⟩
  · rw [LinearEquiv.trans_apply, ← hu, hg]
  · intro a b
    rw [eff, LinearEquiv.trans_apply, g.symm_apply_apply]
    exact he a b
  · intro a b c d
    apply g.symm.injective
    simp only [hr, LinearEquiv.trans_apply, g.symm_apply_apply, hq]

end TwoCopies.Composite.Qubit

open TwoCopies.Composite
namespace TwoCopies.Typing
variable {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [EuclideanJordanAlgebra M] [FiniteDimensional ℝ M]

def ComplexMatrixType (M : Type) [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [EuclideanJordanAlgebra M] : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧ Nonempty (ComplexModel M n)

/-- Finite-dimensional complex C*-type in the Jordan presentation of the sequential-product library. -/
def ComplexCStarType (M : Type) [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [EuclideanJordanAlgebra M] [FiniteDimensional ℝ M] : Prop :=
  ∃ D : Decomposition M, ∀ i, HasComplexModel (D.blocks i).V

/-- Van de Wetering’s Theorem 3 and its special case of one simple block. -/
def CompositeTyping (P : SequentialProduct M) : Prop :=
  HT P → ComplexCStarType M ∧
    (Simple M → 1 < Module.finrank ℝ M → ComplexMatrixType M)

end TwoCopies.Typing

set_option autoImplicit false

noncomputable section

open EuclideanJordan TwoCopies
open scoped TensorProduct

namespace TwoCopies.CompositeProof

/-! ## Dimensions of corners as traces -/

section Trace

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordanAlgebra J]

/-- The quadratic map `x ↦ Q a x` as a linear map. -/
def qd (a : J) : J →ₗ[ℝ] J :=
  (2 : ℝ) • (jmulₗ J a ∘ₗ jmulₗ J a) - jmulₗ J (a * a)

lemma qd_apply (a x : J) : qd a x = Q a x := rfl

/-- The trace of the quadratic map. For an idempotent it is the dimension of its corner. -/
def tq (a : J) : ℝ := LinearMap.trace ℝ J (qd a)

lemma qd_four (a b c d : J) : qd (a + b + c + d) = qd (a + b) + qd (a + c) + qd (a + d) +
    qd (b + c) + qd (b + d) + qd (c + d) - (2 : ℝ) • (qd a + qd b + qd c + qd d) := by
  ext x
  simp only [qd_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, Q, mul_add,
    add_mul]
  module

lemma tq_four (a b c d : J) : tq (a + b + c + d) = tq (a + b) + tq (a + c) + tq (a + d) +
    tq (b + c) + tq (b + d) + tq (c + d) - 2 * (tq a + tq b + tq c + tq d) := by
  simp only [tq, qd_four, map_sub, map_add, map_smul, smul_eq_mul]

variable [FiniteDimensional ℝ J] {n : ℕ} (F : JordanFrame J n)

/-- The eigenvalue of a frame element on a block. -/
lemma eig {a b : Fin n} (hab : a ≠ b) {x : J} (hx : x ∈ Block F a b) (i : Fin n) :
    F.p i * x = (if i = a ∨ i = b then (1 / 2 : ℝ) else 0) • x := by
  split_ifs with h
  · rcases h with rfl | rfl
    · exact hx.1
    · exact hx.2
  · push Not at h
    rw [zero_smul]
    exact frameBlockRaw_mul_eq_zero F h.1 h.2
      ((mem_frameBlockRaw_off hab).2 (by simpa [Block, one_div] using hx))

lemma frame_mul (i k : Fin n) : F.p i * F.p k = if i = k then F.p i else 0 := by
  split_ifs with h
  · subst h; exact F.orthIdem.idem i
  · exact F.orthIdem.orth i k h

/-- Anything that holds on frame elements and blocks and is linear holds everywhere. -/
lemma frame_induction {p : J → Prop} (atom : ∀ i, p (F.p i))
    (block : ∀ a b, a ≠ b → ∀ x ∈ Block F a b, p x) (zero : p 0)
    (add : ∀ x y, p x → p y → p (x + y)) (smul : ∀ (r : ℝ) x, p x → p (r • x)) (x : J) : p x := by
  have hx : x ∈ Submodule.span ℝ ({x | ∃ i, x = F.p i} ∪
      {x | ∃ i j, i ≠ j ∧ x ∈ Block F i j}) := by rw [TwoCopies.frame_peirce_span]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩ | ⟨a, b, hab, hx⟩
    · exact atom i
    · exact block a b hab x hx
  | zero => exact zero
  | add x y _ _ h k => exact add x y h k
  | smul r x _ h => exact smul r x h

lemma proj_atom (i : Fin n) : LinearMap.IsProj (frameBlockRaw F i i) (qd (F.p i)) := by
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · refine frame_induction F (p := fun x => qd (F.p i) x ∈ frameBlockRaw F i i) (fun k => ?_)
      (fun a b hab x hx => ?_) (by simp) (fun x y hx hy => ?_) (fun r x hx => ?_) x
    · rw [qd_apply, Q, F.orthIdem.idem, frame_mul]
      split_ifs with h
      · rw [F.orthIdem.idem, mem_frameBlockRaw_diag, mul_sub, mul_smul_comm, F.orthIdem.idem]
      · simp
    · have h := eig F hab hx i
      rw [qd_apply, Q, F.orthIdem.idem, h, mul_smul_comm, h]
      have : (2 : ℝ) • (if i = a ∨ i = b then (1 / 2 : ℝ) else 0) •
          (if i = a ∨ i = b then (1 / 2 : ℝ) else 0) • x -
          (if i = a ∨ i = b then (1 / 2 : ℝ) else 0) • x = 0 := by
        split_ifs
        · module
        · simp
      rw [this]
      exact Submodule.zero_mem _
    · rw [map_add]; exact Submodule.add_mem _ hx hy
    · rw [map_smul]; exact Submodule.smul_mem _ r hx
  · rw [mem_frameBlockRaw_diag] at hx
    rw [qd_apply, Q, F.orthIdem.idem, hx, hx]
    module

lemma tq_atom (i : Fin n) : tq (F.p i) = 1 := by
  rw [tq, (proj_atom F i).trace, finrank_frameBlockRaw_self, Nat.cast_one]

/-- The projection onto a block. -/
def blockMap (i j : Fin n) : J →ₗ[ℝ] J :=
  (2 : ℝ) • (jmulₗ J (F.p i) ∘ₗ jmulₗ J (F.p j) + jmulₗ J (F.p j) ∘ₗ jmulₗ J (F.p i))

lemma blockMap_apply (i j : Fin n) (x : J) :
    blockMap F i j x = (2 : ℝ) • (F.p i * (F.p j * x) + F.p j * (F.p i * x)) := rfl

lemma qd_pair {i j : Fin n} (hij : i ≠ j) :
    qd (F.p i + F.p j) = qd (F.p i) + qd (F.p j) + blockMap F i j := by
  ext x
  have h1 := F.orthIdem.orth i j hij
  have h2 := F.orthIdem.orth j i hij.symm
  simp only [qd_apply, LinearMap.add_apply, blockMap_apply, Q, mul_add, add_mul, h1, h2, zero_mul]
  module

lemma proj_block {i j : Fin n} (hij : i ≠ j) :
    LinearMap.IsProj (frameBlockRaw F i j) (blockMap F i j) := by
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · refine frame_induction F (p := fun x => blockMap F i j x ∈ frameBlockRaw F i j) (fun k => ?_)
      (fun a b hab x hx => ?_) (by simp) (fun x y hx hy => ?_) (fun r x hx => ?_) x
    · have : blockMap F i j (F.p k) = 0 := by
        rw [blockMap_apply, frame_mul, frame_mul]
        split_ifs <;> simp [F.orthIdem.orth i j hij, F.orthIdem.orth j i hij.symm]
      rw [this]
      exact Submodule.zero_mem _
    · have hi := eig F hab hx i
      have hj := eig F hab hx j
      by_cases h : (i = a ∨ i = b) ∧ (j = a ∨ j = b)
      · rw [if_pos h.1] at hi
        rw [if_pos h.2] at hj
        have hm : x ∈ frameBlockRaw F i j :=
          (mem_frameBlockRaw_off hij).2 ⟨by rw [hi, one_div], by rw [hj, one_div]⟩
        rw [blockMap_apply, hj, mul_smul_comm, hi, mul_smul_comm, hj]
        exact Submodule.smul_mem _ _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hm))
          (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hm)))
      · have : blockMap F i j x = 0 := by
          rw [blockMap_apply, hj, mul_smul_comm, hi, mul_smul_comm, hj]
          rcases not_and_or.1 h with h | h <;> simp [h]
        rw [this]
        exact Submodule.zero_mem _
    · rw [map_add]; exact Submodule.add_mem _ hx hy
    · rw [map_smul]; exact Submodule.smul_mem _ r hx
  · obtain ⟨hi, hj⟩ := (mem_frameBlockRaw_off hij).1 hx
    rw [blockMap_apply, hj, mul_smul_comm, hi, mul_smul_comm, hj]
    module

/-- The corner of two frame elements has dimension `2 + dim(block)`. -/
lemma tq_pair {i j : Fin n} (hij : i ≠ j) :
    tq (F.p i + F.p j) = 2 + Module.finrank ℝ (frameBlockRaw F i j) := by
  have h1 := tq_atom F i
  have h2 := tq_atom F j
  rw [tq] at h1 h2 ⊢
  rw [qd_pair F hij, map_add, map_add, h1, h2, (proj_block F hij).trace]
  ring

lemma tq_one : tq (1 : J) = Module.finrank ℝ J := by
  have : qd (1 : J) = LinearMap.id := by
    ext x
    simp only [qd_apply, Q, EuclideanJordanAlgebra.one_mul, LinearMap.id_apply]
    module
  rw [tq, this, LinearMap.trace_id]

end Trace

/-! ## The grid of products in the composite -/

section Grid

variable {J A : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordanAlgebra J]
  [FiniteDimensional ℝ J] [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [EuclideanJordanAlgebra A] [FiniteDimensional ℝ A]

/-- What `TwoCopies.Composite.Qubit.reconstruct_HT` gives: the composite as a Euclidean Jordan algebra. -/
structure Grid (P : SequentialProduct J) (R : SequentialProduct A) where
  e : (J ⊗[ℝ] J) ≃ₗ[ℝ] A
  unit : e ((1 : J) ⊗ₜ[ℝ] (1 : J)) = 1
  eff : ∀ a b : Effects J, IsEffect (e (a.val ⊗ₜ[ℝ] b.val))
  prod : ∀ a b c d : Effects J, R.sp (e (a.val ⊗ₜ[ℝ] b.val)) (e (c.val ⊗ₜ[ℝ] d.val)) =
    e ((P.sp a.val c.val) ⊗ₜ[ℝ] (P.sp b.val d.val))

/-- An idempotent as an effect. -/
def ie {s : J} (hs : Idempotent s) : Effects J := ⟨s, Omnibus.idem_effect hs⟩

lemma one_idem : Idempotent (1 : J) := EuclideanJordanAlgebra.one_mul 1

namespace Grid

variable {P : SequentialProduct J} {R : SequentialProduct A} (G : Grid P R)
include G

/-- Products of idempotents are idempotent. -/
lemma idem {s t : J} (hs : Idempotent s) (ht : Idempotent t) :
    Idempotent (G.e (s ⊗ₜ[ℝ] t)) := by
  have h : R.sp (G.e (s ⊗ₜ[ℝ] t)) (G.e (s ⊗ₜ[ℝ] t)) = G.e ((P.sp s s) ⊗ₜ[ℝ] (P.sp t t)) :=
    G.prod (ie hs) (ie ht) (ie hs) (ie ht)
  have h1 : R.sp (G.e (s ⊗ₜ[ℝ] t)) (G.e (s ⊗ₜ[ℝ] t)) = G.e (s ⊗ₜ[ℝ] t) * G.e (s ⊗ₜ[ℝ] t) :=
    TwoCopies.Composite.square_left R ⟨_, G.eff (ie hs) (ie ht)⟩
  have h2 : P.sp s s = s * s := TwoCopies.Composite.square_left P (ie hs)
  have h3 : P.sp t t = t * t := TwoCopies.Composite.square_left P (ie ht)
  rw [h1, h2, h3, hs, ht] at h
  exact h

/-- Compression by a product of idempotents is the product of the compressions. -/
lemma qd_eq {s t : J} (hs : Idempotent s) (ht : Idempotent t) (w : J ⊗[ℝ] J) :
    qd (G.e (s ⊗ₜ[ℝ] t)) (G.e w) = G.e (TensorProduct.map (qd s) (qd t) w) := by
  have eff (x y : Effects J) : qd (G.e (s ⊗ₜ[ℝ] t)) (G.e (x.val ⊗ₜ[ℝ] y.val)) =
      G.e (qd s x.val ⊗ₜ[ℝ] qd t y.val) := by
    have h : R.sp (G.e (s ⊗ₜ[ℝ] t)) (G.e (x.val ⊗ₜ[ℝ] y.val)) =
        G.e ((P.sp s x.val) ⊗ₜ[ℝ] (P.sp t y.val)) := G.prod (ie hs) (ie ht) x y
    have h1 : R.sp (G.e (s ⊗ₜ[ℝ] t)) (G.e (x.val ⊗ₜ[ℝ] y.val)) =
        Q (G.e (s ⊗ₜ[ℝ] t)) (G.e (x.val ⊗ₜ[ℝ] y.val)) :=
      TwoCopies.Composite.sharp_left R _ (G.idem hs ht) ⟨_, G.eff x y⟩
    rw [qd_apply, qd_apply, qd_apply, ← h1, h, TwoCopies.Composite.sharp_left P s hs x,
      TwoCopies.Composite.sharp_left P t ht y]
  have key : (qd (G.e (s ⊗ₜ[ℝ] t))) ∘ₗ G.e.toLinearMap =
      G.e.toLinearMap ∘ₗ TensorProduct.map (qd s) (qd t) := by
    refine TensorProduct.ext' fun x y => ?_
    obtain ⟨a, r, r', rfl⟩ := TwoCopies.Composite.Qubit.affine_effect x
    obtain ⟨b, q, q', rfl⟩ := TwoCopies.Composite.Qubit.affine_effect y
    have e1 := eff a b
    have e2 : _ = G.e (qd s a.val ⊗ₜ[ℝ] qd t (1 : J)) := eff a (ie one_idem)
    have e3 : _ = G.e (qd s (1 : J) ⊗ₜ[ℝ] qd t b.val) := eff (ie one_idem) b
    have e4 : _ = G.e (qd s (1 : J) ⊗ₜ[ℝ] qd t (1 : J)) := eff (ie one_idem) (ie one_idem)
    simp only [ie] at e2 e3 e4
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
      TensorProduct.sub_tmul, TensorProduct.tmul_sub, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, map_sub, map_smul, e1, e2, e3, e4]
  exact LinearMap.congr_fun key w

/-- Corner dimensions multiply. -/
lemma tq_eq {s t : J} (hs : Idempotent s) (ht : Idempotent t) :
    tq (G.e (s ⊗ₜ[ℝ] t)) = tq s * tq t := by
  have h : qd (G.e (s ⊗ₜ[ℝ] t)) = G.e.conj (TensorProduct.map (qd s) (qd t)) := by
    ext z
    obtain ⟨w, rfl⟩ := G.e.surjective z
    rw [G.qd_eq hs ht, LinearEquiv.conj_apply]
    simp
  rw [tq, h, LinearMap.trace_conj', LinearMap.trace_tensorProduct']
  rfl

lemma orth_left {s s' t : J} (hs : Idempotent s) (hs' : Idempotent s') (h : s * s' = 0)
    (ht : Idempotent t) : G.e (s ⊗ₜ[ℝ] t) * G.e (s' ⊗ₜ[ℝ] t) = 0 := by
  have h1 := G.idem (add_idem_of_orthogonal hs hs' h) ht
  have a := G.idem hs ht
  have b := G.idem hs' ht
  rw [TensorProduct.add_tmul, map_add] at h1
  unfold Idempotent at h1 a b
  rw [add_mul, mul_add, mul_add, a, b, mul_comm (G.e (s' ⊗ₜ[ℝ] t)) (G.e (s ⊗ₜ[ℝ] t))] at h1
  have h2 : (2 : ℝ) • (G.e (s ⊗ₜ[ℝ] t) * G.e (s' ⊗ₜ[ℝ] t)) = 0 := by
    linear_combination (norm := module) h1
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

lemma orth_right {s t t' : J} (hs : Idempotent s) (ht : Idempotent t) (ht' : Idempotent t')
    (h : t * t' = 0) : G.e (s ⊗ₜ[ℝ] t) * G.e (s ⊗ₜ[ℝ] t') = 0 := by
  have h1 := G.idem hs (add_idem_of_orthogonal ht ht' h)
  have a := G.idem hs ht
  have b := G.idem hs ht'
  rw [TensorProduct.tmul_add, map_add] at h1
  unfold Idempotent at h1 a b
  rw [add_mul, mul_add, mul_add, a, b, mul_comm (G.e (s ⊗ₜ[ℝ] t')) (G.e (s ⊗ₜ[ℝ] t))] at h1
  have h2 : (2 : ℝ) • (G.e (s ⊗ₜ[ℝ] t) * G.e (s ⊗ₜ[ℝ] t')) = 0 := by
    linear_combination (norm := module) h1
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

lemma compl {t : J} (ht : Idempotent t) : Idempotent (1 - t) ∧ (1 - t) * t = 0 := by
  unfold Idempotent at ht ⊢
  have h : (1 - t) * t = 0 := by rw [sub_mul, EuclideanJordanAlgebra.one_mul, ht, sub_self]
  refine ⟨?_, h⟩
  rw [mul_sub, h, sub_zero, mul_comm, EuclideanJordanAlgebra.one_mul]

lemma absorb_left {s t : J} (hs : Idempotent s) (ht : Idempotent t) :
    G.e (s ⊗ₜ[ℝ] (1 : J)) * G.e (s ⊗ₜ[ℝ] t) = G.e (s ⊗ₜ[ℝ] t) := by
  obtain ⟨h, h0⟩ := G.compl ht
  have : G.e (s ⊗ₜ[ℝ] (1 : J)) = G.e (s ⊗ₜ[ℝ] (1 - t)) + G.e (s ⊗ₜ[ℝ] t) := by
    rw [← map_add, ← TensorProduct.tmul_add, sub_add_cancel]
  rw [this, add_mul, G.orth_right hs h ht h0, zero_add]
  exact G.idem hs ht

lemma absorb_right {s t : J} (hs : Idempotent s) (ht : Idempotent t) :
    G.e ((1 : J) ⊗ₜ[ℝ] t) * G.e (s ⊗ₜ[ℝ] t) = G.e (s ⊗ₜ[ℝ] t) := by
  obtain ⟨h, h0⟩ := G.compl hs
  have : G.e ((1 : J) ⊗ₜ[ℝ] t) = G.e ((1 - s) ⊗ₜ[ℝ] t) + G.e (s ⊗ₜ[ℝ] t) := by
    rw [← map_add, ← TensorProduct.add_tmul, sub_add_cancel]
  rw [this, add_mul, G.orth_left h hs h0 ht, zero_add]
  exact G.idem hs ht

/-- Products are orthogonal as soon as the left factors are. -/
lemma orth_of_left {s s' t t' : J} (hs : Idempotent s) (hs' : Idempotent s') (h : s * s' = 0)
    (ht : Idempotent t) (ht' : Idempotent t') :
    G.e (s ⊗ₜ[ℝ] t) * G.e (s' ⊗ₜ[ℝ] t') = 0 := by
  refine eigen_one_mul_zero (G.idem hs one_idem) (G.absorb_left hs ht) ?_
  rw [mul_comm]
  refine eigen_one_mul_zero (G.idem hs' one_idem) (G.absorb_left hs' ht') ?_
  rw [mul_comm]
  exact G.orth_left hs hs' h one_idem

lemma orth_of_right {s s' t t' : J} (hs : Idempotent s) (hs' : Idempotent s')
    (ht : Idempotent t) (ht' : Idempotent t') (h : t * t' = 0) :
    G.e (s ⊗ₜ[ℝ] t) * G.e (s' ⊗ₜ[ℝ] t') = 0 := by
  refine eigen_one_mul_zero (G.idem one_idem ht) (G.absorb_right hs ht) ?_
  rw [mul_comm]
  refine eigen_one_mul_zero (G.idem one_idem ht') (G.absorb_right hs' ht') ?_
  rw [mul_comm]
  exact G.orth_right one_idem ht ht' h

variable {n : ℕ} (F : JordanFrame J n)

/-- Products of minimal idempotents are minimal. -/
lemma prim (i j : Fin n) : IsPrimitive (G.e (F.p i ⊗ₜ[ℝ] F.p j)) := by
  have hi : Idempotent (F.p i) := F.orthIdem.idem i
  have hj : Idempotent (F.p j) := F.orthIdem.idem j
  have hc := G.idem hi hj
  have hne : G.e (F.p i ⊗ₜ[ℝ] F.p j) ≠ 0 := by
    intro h
    have h1 := G.tq_eq hi hj
    rw [h, tq_atom, tq_atom] at h1
    have h0 : qd (0 : A) = 0 := by ext x; simp [qd_apply, Q]
    rw [tq, h0, map_zero] at h1
    norm_num at h1
  refine ⟨hc, hne, fun d hd hcd => ?_⟩
  have hdq : qd (G.e (F.p i ⊗ₜ[ℝ] F.p j)) d = d := by
    rw [qd_apply, Q, hc, hcd, hcd]
    module
  have line (w : J ⊗[ℝ] J) : ∃ r : ℝ, TensorProduct.map (qd (F.p i)) (qd (F.p j)) w =
      r • (F.p i ⊗ₜ[ℝ] F.p j) := by
    induction w using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul x y =>
      obtain ⟨a, ha⟩ := exists_smul_of_mem_frameBlockRaw_self F ((proj_atom F i).map_mem x)
      obtain ⟨b, hb⟩ := exists_smul_of_mem_frameBlockRaw_self F ((proj_atom F j).map_mem y)
      exact ⟨a * b, by rw [TensorProduct.map_tmul, ha, hb, TensorProduct.smul_tmul_smul]⟩
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, ha, hb, add_smul]⟩
  obtain ⟨w, rfl⟩ := G.e.surjective d
  obtain ⟨r, hr⟩ := line w
  rw [G.qd_eq hi hj, hr, map_smul] at hdq
  rw [← hdq] at hd ⊢
  rw [smul_mul_assoc, mul_smul_comm, hc] at hd
  have h0 : (r * r - r) • G.e (F.p i ⊗ₜ[ℝ] F.p j) = 0 := by
    linear_combination (norm := module) hd
  have h1 : r * (r - 1) = 0 := by
    linear_combination (smul_eq_zero.1 h0).resolve_right hne
  rcases mul_eq_zero.1 h1 with h | h
  · left; rw [h, zero_smul]
  · right; rw [sub_eq_zero.1 h, one_smul]

/-- A Jordan frame gives a Jordan frame of the composite. -/
lemma frame : ∃ H : JordanFrame A (n * n),
    ∀ i j, H.p (finProdFinEquiv (i, j)) = G.e (F.p i ⊗ₜ[ℝ] F.p j) := by
  refine ⟨⟨fun k => G.e (F.p (finProdFinEquiv.symm k).1 ⊗ₜ[ℝ] F.p (finProdFinEquiv.symm k).2),
    ⟨fun k => G.idem (F.orthIdem.idem _) (F.orthIdem.idem _), fun k l h => ?_⟩,
    fun k => G.prim F _ _, ?_⟩, fun i j => by simp⟩
  · by_cases h1 : (finProdFinEquiv.symm k).1 = (finProdFinEquiv.symm l).1
    · have h2 : (finProdFinEquiv.symm k).2 ≠ (finProdFinEquiv.symm l).2 := fun h2 =>
        h (finProdFinEquiv.symm.injective (Prod.ext h1 h2))
      exact G.orth_of_right (F.orthIdem.idem _) (F.orthIdem.idem _) (F.orthIdem.idem _)
        (F.orthIdem.idem _) (F.orthIdem.orth _ _ h2)
    · exact G.orth_of_left (F.orthIdem.idem _) (F.orthIdem.idem _) (F.orthIdem.orth _ _ h1)
        (F.orthIdem.idem _) (F.orthIdem.idem _)
  · rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type]
    simp only [← map_sum, ← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul, F.complete, G.unit]

/-- The count: a block between two minimal idempotents has dimension zero or two. -/
theorem block_dim {i j : Fin n} (hij : i ≠ j) :
    Module.finrank ℝ (frameBlockRaw F i j) = 0 ∨ Module.finrank ℝ (frameBlockRaw F i j) = 2 := by
  obtain ⟨H, hH⟩ := G.frame F
  have ii := hH i i
  have ij := hH i j
  have ji := hH j i
  have jj := hH j j
  have ne {x y : Fin n × Fin n} (h : x ≠ y) : finProdFinEquiv x ≠ finProdFinEquiv y :=
    fun k => h (finProdFinEquiv.injective k)
  have ab := ne (x := (i, i)) (y := (i, j)) (by simp [hij])
  have ac := ne (x := (i, i)) (y := (j, i)) (by simp [hij])
  have ad := ne (x := (i, i)) (y := (j, j)) (by simp [hij])
  have bc := ne (x := (i, j)) (y := (j, i)) (by simp [hij])
  have bd := ne (x := (i, j)) (y := (j, j)) (by simp [hij])
  have cd := ne (x := (j, i)) (y := (j, j)) (by simp [hij])
  generalize finProdFinEquiv (i, i) = a at *
  generalize finProdFinEquiv (i, j) = b at *
  generalize finProdFinEquiv (j, i) = c at *
  generalize finProdFinEquiv (j, j) = d at *
  have hi : Idempotent (F.p i) := F.orthIdem.idem i
  have hj : Idempotent (F.p j) := F.orthIdem.idem j
  have hs : Idempotent (F.p i + F.p j) := add_idem_of_orthogonal hi hj (F.orthIdem.orth i j hij)
  have tab : tq (H.p a + H.p b) = 2 + Module.finrank ℝ (frameBlockRaw F i j) := by
    rw [ii, ij, ← map_add, ← TensorProduct.tmul_add, G.tq_eq hi hs, tq_atom, tq_pair F hij, one_mul]
  have tcd : tq (H.p c + H.p d) = 2 + Module.finrank ℝ (frameBlockRaw F i j) := by
    rw [ji, jj, ← map_add, ← TensorProduct.tmul_add, G.tq_eq hj hs, tq_atom, tq_pair F hij, one_mul]
  have tac : tq (H.p a + H.p c) = 2 + Module.finrank ℝ (frameBlockRaw F i j) := by
    rw [ii, ji, ← map_add, ← TensorProduct.add_tmul, G.tq_eq hs hi, tq_atom, tq_pair F hij, mul_one]
  have tbd : tq (H.p b + H.p d) = 2 + Module.finrank ℝ (frameBlockRaw F i j) := by
    rw [ij, jj, ← map_add, ← TensorProduct.add_tmul, G.tq_eq hs hj, tq_atom, tq_pair F hij, mul_one]
  have all : tq (H.p a + H.p b + H.p c + H.p d) =
      (2 + Module.finrank ℝ (frameBlockRaw F i j)) ^ 2 := by
    have : H.p a + H.p b + H.p c + H.p d =
        G.e ((F.p i + F.p j) ⊗ₜ[ℝ] (F.p i + F.p j)) := by
      rw [ii, ij, ji, jj]
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add]
      abel
    rw [this, G.tq_eq hs hs, tq_pair F hij]
    ring
  rw [tq_four, tq_atom, tq_atom, tq_atom, tq_atom, tab, tcd, tac, tbd, tq_pair H ad,
    tq_pair H bc] at all
  rw [tq_pair H ab] at tab
  rw [tq_pair H ac] at tac
  rw [tq_pair H bd] at tbd
  generalize Module.finrank ℝ (frameBlockRaw F i j) = δ at *
  by_cases h0 : δ = 0
  · exact Or.inl h0
  right
  have nab : Module.finrank ℝ (frameBlockRaw H a b) = δ := by exact_mod_cast add_left_cancel tab
  have nac : Module.finrank ℝ (frameBlockRaw H a c) = δ := by exact_mod_cast add_left_cancel tac
  have nbd : Module.finrank ℝ (frameBlockRaw H b d) = δ := by exact_mod_cast add_left_cancel tbd
  have hbot : frameBlockRaw H a b ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at nab
    exact h0 nab.symm
  obtain ⟨c', hc'⟩ := (exists_isConnector_iff H ab).2 hbot
  have x1 := finrank_frameBlockRaw_eq ab bd ad hc'
  have x2 := finrank_frameBlockRaw_eq ab bc ac hc'
  rw [← x1, x2, nac, nbd] at all
  have h2 : (δ : ℝ) * ((δ : ℝ) - 2) = 0 := by linear_combination -all
  have h3 : (δ : ℝ) = 2 := by
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd (by exact_mod_cast h) h0
    · linear_combination h
  exact_mod_cast h3

end Grid

end Grid

/-! ## A frame of the whole algebra from frames of its simple blocks -/

section Blocks

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordanAlgebra J]
  [FiniteDimensional ℝ J] (D : Decomposition J)

/-- The inclusion of a simple block. -/
def inc (k : Fin D.n) : (D.blocks k).V →ₗ[ℝ] J :=
  D.equiv.symm.toLinearMap.comp (LinearMap.single ℝ (fun j => (D.blocks j).V) k)

lemma inc_here (k : Fin D.n) (x : (D.blocks k).V) : D.equiv (inc D k x) k = x := by
  simp [inc]

lemma inc_away {k j : Fin D.n} (h : j ≠ k) (x : (D.blocks k).V) : D.equiv (inc D k x) j = 0 := by
  simp [inc, h]

lemma inc_ext {x y : J} (h : ∀ j, D.equiv x j = D.equiv y j) : x = y :=
  D.equiv.injective (funext h)

lemma inc_injective (k : Fin D.n) : Function.Injective (inc D k) := fun x y h => by
  rw [← inc_here D k x, h, inc_here]

lemma inc_mul (k : Fin D.n) (x y : (D.blocks k).V) : inc D k (x * y) = inc D k x * inc D k y := by
  refine inc_ext D fun j => ?_
  rw [D.mul]
  by_cases h : j = k
  · subst h; rw [inc_here, inc_here, inc_here]
  · rw [inc_away D h, inc_away D h, zero_mul]

lemma inc_orth {k l : Fin D.n} (h : k ≠ l) (x : (D.blocks k).V) (y : (D.blocks l).V) :
    inc D k x * inc D l y = 0 := by
  refine inc_ext D fun j => ?_
  rw [D.mul, map_zero, Pi.zero_apply]
  by_cases hk : j = k
  · subst hk; rw [inc_away D h, mul_zero]
  · rw [inc_away D hk, zero_mul]

lemma inc_primitive {k : Fin D.n} {p : (D.blocks k).V} (hp : IsPrimitive p) :
    IsPrimitive (inc D k p) := by
  refine ⟨by rw [← inc_mul, hp.idem], fun h => hp.ne_zero (inc_injective D k (by rw [h, map_zero])),
    fun d hd hpd => ?_⟩
  have away {j : Fin D.n} (h : j ≠ k) : D.equiv d j = 0 := by
    rw [← hpd, D.mul, inc_away D h, zero_mul]
  have here := hp.eq_zero_or_eq (d := D.equiv d k) (by rw [← D.mul, hd])
    (by rw [← inc_here D k p, ← D.mul, hpd])
  rcases here with h | h
  · left
    refine inc_ext D fun j => ?_
    rw [map_zero, Pi.zero_apply]
    by_cases hj : j = k
    · subst hj; exact h
    · exact away hj
  · right
    refine inc_ext D fun j => ?_
    by_cases hj : j = k
    · subst hj; rw [h, inc_here]
    · rw [away hj, inc_away D hj]

/-- Frames of the blocks together form a frame. -/
lemma block_frame {r : Fin D.n → ℕ} (F : ∀ k, JordanFrame (D.blocks k).V (r k)) :
    ∃ H : JordanFrame J (∑ k, r k),
      ∀ k i, H.p (finSigmaFinEquiv ⟨k, i⟩) = inc D k ((F k).p i) := by
  let q : (Σ k, Fin (r k)) → J := fun s => inc D s.1 ((F s.1).p s.2)
  have orth : ∀ s t, s ≠ t → q s * q t = 0 := by
    rintro ⟨k, i⟩ ⟨l, j⟩ h
    by_cases hk : k = l
    · subst hk
      have hij : i ≠ j := fun h' => h (by rw [h'])
      change inc D k _ * inc D k _ = 0
      rw [← inc_mul, (F k).orthIdem.orth i j hij, map_zero]
    · exact inc_orth D hk _ _
  refine ⟨⟨fun m => q (finSigmaFinEquiv.symm m), ⟨fun m => ?_, fun m m' h => ?_⟩, fun m => ?_, ?_⟩,
    fun k i => by simp [q]⟩
  · change inc D _ _ * inc D _ _ = inc D _ _
    rw [← inc_mul, (F _).orthIdem.idem]
  · exact orth _ _ fun h' => h (finSigmaFinEquiv.symm.injective h')
  · exact inc_primitive D ((F _).primitive _)
  · rw [← Equiv.sum_comp finSigmaFinEquiv]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_sigma]
    simp only [q]
    refine inc_ext D fun j => ?_
    have hk (k : Fin D.n) : ∑ i, inc D k ((F k).p i) = inc D k 1 := by
      rw [← map_sum, (F k).complete]
    simp only [hk]
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single j (fun k _ h => inc_away D h.symm _)
      (fun h => absurd (Finset.mem_univ j) h), inc_here, D.unit]

lemma block_finrank_eq {r : Fin D.n → ℕ} (F : ∀ k, JordanFrame (D.blocks k).V (r k))
    {N : ℕ} (H : JordanFrame J N) (f : (Σ k, Fin (r k)) ≃ Fin N)
    (hH : ∀ k i, H.p (f ⟨k, i⟩) = inc D k ((F k).p i)) (k : Fin D.n) {i j : Fin (r k)}
    (hij : i ≠ j) :
    Module.finrank ℝ (frameBlockRaw (F k) i j) =
      Module.finrank ℝ (frameBlockRaw H (f ⟨k, i⟩) (f ⟨k, j⟩)) := by
  have hne : f ⟨k, i⟩ ≠ f ⟨k, j⟩ := fun h => hij (by simpa using f.injective h)
  have : frameBlockRaw H (f ⟨k, i⟩) (f ⟨k, j⟩) = (frameBlockRaw (F k) i j).map (inc D k) := by
    ext x
    rw [mem_frameBlockRaw_off hne, hH, hH, Submodule.mem_map]
    constructor
    · rintro ⟨h1, h2⟩
      have comp (p : (D.blocks k).V) (h : inc D k p * x = (2 : ℝ)⁻¹ • x) :
          p * D.equiv x k = (2 : ℝ)⁻¹ • D.equiv x k := by
        have := congrArg (fun z => D.equiv z k) h
        simpa only [D.mul, inc_here, map_smul, Pi.smul_apply] using this
      refine ⟨D.equiv x k, (mem_frameBlockRaw_off hij).2 ⟨comp _ h1, comp _ h2⟩, ?_⟩
      refine inc_ext D fun l => ?_
      by_cases hl : l = k
      · subst hl; rw [inc_here]
      · have := congrArg (fun z => D.equiv z l) h1
        simp only [D.mul, inc_away D hl, zero_mul, map_smul, Pi.smul_apply] at this
        rw [inc_away D hl]
        exact ((smul_eq_zero.1 this.symm).resolve_left (by norm_num)).symm
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨h1, h2⟩ := (mem_frameBlockRaw_off hij).1 hy
      exact ⟨by rw [← inc_mul, h1, map_smul], by rw [← inc_mul, h2, map_smul]⟩
  rw [this]
  exact (Submodule.equivMapOfInjective (inc D k) (inc_injective D k) _).finrank_eq

end Blocks

/-! ## The list of simple algebras -/

section List

variable {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [EuclideanJordanAlgebra B]
  [FiniteDimensional ℝ B]

/-- The real numbers as one-by-one complex matrices. -/
lemma complex_one (M : RealModel B 1) : Nonempty (ComplexModel B 1) := by
  let f : B →ₗ[ℝ] Matrix (Fin 1) (Fin 1) ℂ := {
    toFun := fun x _ _ => ((M.map x 0 0 : ℝ) : ℂ)
    map_add' := fun x y => by
      ext i j
      change ((M.map (x + y) 0 0 : ℝ) : ℂ) = ((M.map x 0 0 : ℝ) : ℂ) + ((M.map y 0 0 : ℝ) : ℂ)
      simp
    map_smul' := fun r x => by
      ext i j
      change ((M.map (r • x) 0 0 : ℝ) : ℂ) = r • ((M.map x 0 0 : ℝ) : ℂ)
      simp }
  have hf (x : B) (i j : Fin 1) : f x i j = ((M.map x 0 0 : ℝ) : ℂ) := rfl
  refine ⟨{ map := f, injective := ?_, range := ?_, unit := ?_, product := ?_ }⟩
  · intro x y h
    apply M.injective
    ext i j
    have h' := congrFun (congrFun h 0) 0
    rw [hf, hf] at h'
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    exact_mod_cast h'
  · intro a
    constructor
    · rintro ⟨x, rfl⟩ i j
      rw [hf, hf]
      exact Complex.conj_ofReal _
    · intro h
      obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1 (h 0 0)
      obtain ⟨x, hx⟩ := (M.range (fun _ _ => r)).2 (fun _ _ => rfl)
      refine ⟨x, ?_⟩
      ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0, hf, hx, hr]
  · intro i j
    have := M.unit 0 0
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, hf, this]
    simp
  · intro x y
    ext i j
    have := congrFun (congrFun (M.product x y) 0) 0
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, hf, this]
    simp [rawMatMul, hf]
    ring

/-- A simple algebra whose blocks have dimension zero or two is a complex matrix algebra. -/
theorem complex_of_blocks (hB : Simple B) {r : ℕ} (F : JordanFrame B r)
    (h : ∀ i j, i ≠ j → Module.finrank ℝ (frameBlockRaw F i j) = 0 ∨
      Module.finrank ℝ (frameBlockRaw F i j) = 2) :
    TwoCopies.HasComplexModel B ∧
      (1 < Module.finrank ℝ B → TwoCopies.Typing.ComplexMatrixType B) := by
  have hS {i j : Fin r} (hij : i ≠ j) (x : B) : x ∈ frameBlockRaw F i j ↔ x ∈ Block F i j :=
    (mem_frameBlockRaw_off hij).trans (by simp [Block, one_div])
  have two (hr : 2 ≤ r) : (⟨0, by omega⟩ : Fin r) ≠ ⟨1, by omega⟩ := by simp
  obtain ⟨ℓ, hℓ⟩ := TwoCopies.ProofReady.jvnw_from_frame hB
  have hrank (W : ModelWitness B ℓ) : r = Spec.ModelsLie.labelRank ℓ :=
    (Split.frame_rank F).trans (Spec.ModelsLie.model_rank B ℓ W)
  cases ℓ with
  | scalar =>
    obtain ⟨W⟩ := hℓ
    refine ⟨⟨1, one_pos, complex_one W⟩, fun h1 => ?_⟩
    have : Module.finrank ℝ B ≤ 1 := by
      have := LinearMap.finrank_le_finrank_of_injective W.injective
      simpa [Module.finrank_matrix] using this
    omega
  | real n hn =>
    obtain ⟨W⟩ := hℓ
    have hr : r = n := hrank W
    have d := Models.block_finrank (K := ℝ) W (fun x _ => ⟨x, by simp⟩) F _ _
      (two (by omega)) _ (hS (two (by omega)))
    have := h _ _ (two (by omega))
    rw [d, Module.finrank_self] at this
    omega
  | complex n hn =>
    obtain ⟨W⟩ := hℓ
    exact ⟨⟨n, by omega, ⟨W⟩⟩, fun _ => ⟨n, by omega, ⟨W⟩⟩⟩
  | quaternion n hn =>
    obtain ⟨W⟩ := hℓ
    have hr : r = n := hrank W
    have d := Spec.ModelsLie.quaternion_peirce_dimension B hn W F _ _ (two (by omega))
    have e : frameBlockRaw F _ _ = Spec.ModelsLie.blockSpace B F _ _ :=
      Submodule.ext (hS (two (by omega)))
    have := h _ _ (two (by omega))
    rw [e, d] at this
    omega
  | albert =>
    obtain ⟨W⟩ := hℓ
    have hr : r = 3 := hrank W
    have d := Spec.ModelsLie.albert_peirce_dimension B W F _ _ (two (by omega))
    have e : frameBlockRaw F _ _ = Spec.ModelsLie.blockSpace B F _ _ :=
      Submodule.ext (hS (two (by omega)))
    have := h _ _ (two (by omega))
    rw [e, d] at this
    omega
  | spin d hd =>
    obtain ⟨W⟩ := hℓ
    have hr : r = 2 := hrank W
    subst hr
    have h01 : (0 : Fin 2) ≠ 1 := by simp
    have h1 := tq_pair F h01
    have h2 : F.p 0 + F.p 1 = 1 := by rw [← F.complete, Fin.sum_univ_two]
    have h3 : Module.finrank ℝ B = d + 1 := by
      rw [W.equiv.finrank_eq]
      simp [Spin, Vec, Module.finrank_prod, add_comm]
    rw [h2, tq_one, h3] at h1
    have h4 : d + 1 = 2 + Module.finrank ℝ (frameBlockRaw F 0 1) := by exact_mod_cast h1
    have h5 := h 0 1 h01
    have h6 : d = 3 := by omega
    subst h6
    have W' := TwoCopies.spin_complex_rank_two.mp ⟨W⟩
    exact ⟨⟨2, by omega, W'⟩, fun _ => ⟨2, le_rfl, W'⟩⟩

end List

/-- The composite theorem in the form used by `Solution.lean`. -/
theorem compositeTyping {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [EuclideanJordanAlgebra M] [FiniteDimensional ℝ M] (P : SequentialProduct M) :
    TwoCopies.Typing.CompositeTyping P := by
  intro ht
  obtain ⟨O, R, e, hu, he, hp⟩ := TwoCopies.Composite.Qubit.reconstruct_HT P ht
  let G : Grid P R := ⟨e, hu, he, hp⟩
  obtain ⟨D⟩ := TwoCopies.simple_decomposition (J := M)
  have ex (k : Fin D.n) : ∃ n, Nonempty (JordanFrame (D.blocks k).V n) := by
    have := (D.simple k).1
    exact exists_jordanFrame' _
  choose r hF using ex
  let F (k : Fin D.n) : JordanFrame (D.blocks k).V (r k) := (hF k).some
  obtain ⟨H, hH⟩ := block_frame D F
  constructor
  · refine ⟨D, fun k => (complex_of_blocks (D.simple k) (F k) fun i j hij => ?_).1⟩
    rw [block_finrank_eq D F H finSigmaFinEquiv hH k hij]
    refine G.block_dim H fun h => hij ?_
    simpa using finSigmaFinEquiv.injective h
  · intro hs h1
    have := hs.1
    obtain ⟨n, ⟨K⟩⟩ := exists_jordanFrame' M
    exact (complex_of_blocks hs K fun i j hij => G.block_dim K hij).2 h1

end TwoCopies.CompositeProof

namespace TwoCopies.CompositeProof
variable {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [EuclideanJordanAlgebra M] [FiniteDimensional ℝ M]

/-- `HT` without the clause that the unit of the composite is the product of the units. -/
def HTBare (P : SequentialProduct M) : Prop :=
  ∃ (T : Type) (W : OrderUnitSpace T),
    letI : OrderUnitSpace T := W
    ∃ e : (M ⊗[ℝ] M) ≃ₗ[ℝ] T,
      (∀ x : T, (∀ ε : ℝ, 0 < ε → -(ε • TwoCopies.orderUnit T) ≤ x) → 0 ≤ x) ∧
      (∀ (x : T) (r : ℝ), 0 ≤ r →
        (‖x‖ ≤ r ↔ -(r • TwoCopies.orderUnit T) ≤ x ∧ x ≤ r • TwoCopies.orderUnit T)) ∧
      (∀ a b : TwoCopies.Effects M, TwoCopies.orderEffect (e (a.val ⊗ₜ[ℝ] b.val))) ∧
      ∃ Q : TwoCopies.OrderProduct T,
        ∀ a b c d : TwoCopies.Effects M,
          Q.sp (e (a.val ⊗ₜ[ℝ] b.val)) (e (c.val ⊗ₜ[ℝ] d.val)) =
            e ((P.sp a.val c.val) ⊗ₜ[ℝ] (P.sp b.val d.val))

/-- The unit clause of `HT` follows from the other clauses, so it adds nothing. -/
theorem HT_iff_bare (P : SequentialProduct M) : HT P ↔ HTBare P := by
  constructor
  · rintro ⟨T, W, k, harch, hn, -, he, Q, hq⟩
    exact ⟨T, W, k, harch, hn, he, Q, hq⟩
  rintro ⟨T, W, k, harch, hn, he, Q, hq⟩
  refine ⟨T, W, k, harch, hn, ?_, he, Q, hq⟩
  have : FiniteDimensional ℝ T := FiniteDimensional.of_injective k.symm.toLinearMap k.symm.injective
  obtain ⟨O, g, hg, hp⟩ := TwoCopies.Selectors.Reconstruction.vdw_reconstruction harch hn Q
  have unit : g.symm 1 = orderUnit T := g.symm_apply_eq.mpr hg.symm
  have pos (x : O.V) : Positive x ↔ 0 ≤ g.symm x := by rw [hp, g.apply_symm_apply]
  obtain ⟨eff, dist⟩ := TwoCopies.Composite.Qubit.order_chart g.symm unit pos hn
  obtain ⟨R, hr⟩ := TwoCopies.Composite.Qubit.from_order g.symm unit eff dist Q
  let E : (M ⊗[ℝ] M) ≃ₗ[ℝ] O.V := k.trans g
  have hE (a b : Effects M) : IsEffect (E (a.val ⊗ₜ[ℝ] b.val)) := by
    rw [eff, LinearEquiv.trans_apply, g.symm_apply_apply]
    exact he a b
  have hR (a b c d : Effects M) : R.sp (E (a.val ⊗ₜ[ℝ] b.val)) (E (c.val ⊗ₜ[ℝ] d.val)) =
      E ((P.sp a.val c.val) ⊗ₜ[ℝ] (P.sp b.val d.val)) := by
    apply g.symm.injective
    simp only [E, hr, LinearEquiv.trans_apply, g.symm_apply_apply, hq]
  let o : Effects M := ie one_idem
  have left (c d : Effects M) : R.sp (E ((1 : M) ⊗ₜ[ℝ] (1 : M))) (E (c.val ⊗ₜ[ℝ] d.val)) =
      E (c.val ⊗ₜ[ℝ] d.val) := by
    have h := hR o o c d
    have h1 : P.sp o.val c.val = c.val := P.S3 _ c.property
    have h2 : P.sp o.val d.val = d.val := P.S3 _ d.property
    rw [h1, h2] at h
    exact h
  have hidem : Idempotent (E ((1 : M) ⊗ₜ[ℝ] (1 : M))) :=
    (TwoCopies.Composite.square_left R ⟨_, hE o o⟩).symm.trans (left o o)
  have fix (c d : Effects M) : qd (E ((1 : M) ⊗ₜ[ℝ] (1 : M))) (E (c.val ⊗ₜ[ℝ] d.val)) =
      E (c.val ⊗ₜ[ℝ] d.val) :=
    (TwoCopies.Composite.sharp_left R _ hidem ⟨_, hE c d⟩).symm.trans (left c d)
  have all : qd (E ((1 : M) ⊗ₜ[ℝ] (1 : M))) ∘ₗ E.toLinearMap = E.toLinearMap := by
    refine TensorProduct.ext' fun x y => ?_
    obtain ⟨a, r, r', rfl⟩ := TwoCopies.Composite.Qubit.affine_effect x
    obtain ⟨b, q, q', rfl⟩ := TwoCopies.Composite.Qubit.affine_effect y
    have e1 := fix a b
    have e2 : _ = E (a.val ⊗ₜ[ℝ] (1 : M)) := fix a o
    have e3 : _ = E ((1 : M) ⊗ₜ[ℝ] b.val) := fix o b
    have e4 : _ = E ((1 : M) ⊗ₜ[ℝ] (1 : M)) := fix o o
    simp only [o, ie] at e2 e3 e4
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.sub_tmul,
      TensorProduct.tmul_sub, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_sub,
      map_smul, e1, e2, e3, e4]
  have one : E ((1 : M) ⊗ₜ[ℝ] (1 : M)) = 1 := by
    obtain ⟨w, hw⟩ := E.surjective 1
    have h := LinearMap.congr_fun all w
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hw] at h
    rw [qd_apply, TwoCopies.Q, hidem, mul_comm _ (1 : O.V), EuclideanJordanAlgebra.one_mul, hidem] at h
    rw [← h]
    module
  apply g.injective
  rw [hg]
  exact one.symm

/-- Complex type in the Jordan presentation is the self-adjoint part of a matrix C*-algebra. -/
theorem selfAdjoint_of_type {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [EuclideanJordanAlgebra M] [FiniteDimensional ℝ M] (h : TwoCopies.Typing.ComplexCStarType M) :
    ∃ (k : ℕ) (n : Fin k → ℕ)
      (f : M ≃ₗ[ℝ] selfAdjoint (∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ)),
      (∀ i, 0 < n i) ∧ (f 1 : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ) = 1 ∧
      ∀ x, (f (x * x) : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ) = f x * f x := by
  obtain ⟨D, hD⟩ := h
  choose n hn W' using hD
  let W (i : Fin D.n) : ComplexModel (D.blocks i).V (n i) := (W' i).some
  let φ : M →ₗ[ℝ] selfAdjoint (∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ) := {
    toFun := fun x => ⟨fun i => (W i).map (D.equiv x i), by
      rw [selfAdjoint.mem_iff]
      funext i
      ext a b
      exact ((W i).range _).1 ⟨_, rfl⟩ a b⟩
    map_add' := fun x y => by
      apply Subtype.ext
      funext i
      change (W i).map (D.equiv (x + y) i) = (W i).map (D.equiv x i) + (W i).map (D.equiv y i)
      rw [map_add, Pi.add_apply, map_add]
    map_smul' := fun r x => by
      apply Subtype.ext
      funext i
      change (W i).map (D.equiv (r • x) i) = r • (W i).map (D.equiv x i)
      rw [map_smul, Pi.smul_apply, map_smul] }
  have hφ (x : M) (i : Fin D.n) :
      (φ x : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ) i = (W i).map (D.equiv x i) := rfl
  have inj : Function.Injective φ := fun x y h => by
    apply D.equiv.injective
    funext i
    apply (W i).injective
    rw [← hφ, ← hφ, h]
  have surj : Function.Surjective φ := fun y => by
    have hy (i : Fin D.n) : ∃ x, (W i).map x = (y : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ) i := by
      refine ((W i).range _).2 fun a b => ?_
      have h := congrFun (selfAdjoint.mem_iff.1 y.property) i
      exact congrFun (congrFun h a) b
    choose x hx using hy
    refine ⟨D.equiv.symm x, Subtype.ext (funext fun i => ?_)⟩
    rw [hφ, D.equiv.apply_symm_apply, hx]
  refine ⟨D.n, n, LinearEquiv.ofBijective φ ⟨inj, surj⟩, hn, ?_, fun x => ?_⟩
  · funext i
    change (W i).map (D.equiv 1 i) = 1
    ext a b
    rw [D.unit, (W i).unit, Matrix.one_apply]
  · funext i
    change (W i).map (D.equiv (x * x) i) = (W i).map (D.equiv x i) * (W i).map (D.equiv x i)
    rw [D.mul, (W i).product]
    ext a b
    simp only [Matrix.smul_apply, Matrix.add_apply, rawMatMul, Matrix.mul_apply]
    module

/-- Theorem 3 of the paper, for any finite-dimensional sequential product space. -/
theorem with_squares (V T : Type) [OrderUnitSpace V] [FiniteDimensional ℝ V]
    [OrderUnitSpace T]
    (archV : ∀ x : V, (∀ ε : ℝ, 0 < ε → -(ε • orderUnit V) ≤ x) → 0 ≤ x)
    (normV : ∀ (x : V) (r : ℝ), 0 ≤ r →
      (‖x‖ ≤ r ↔ -(r • orderUnit V) ≤ x ∧ x ≤ r • orderUnit V))
    (P : OrderProduct V)
    (archT : ∀ x : T, (∀ ε : ℝ, 0 < ε → -(ε • orderUnit T) ≤ x) → 0 ≤ x)
    (normT : ∀ (x : T) (r : ℝ), 0 ≤ r →
      (‖x‖ ≤ r ↔ -(r • orderUnit T) ≤ x ∧ x ≤ r • orderUnit T))
    (Q : OrderProduct T) (e : (V ⊗[ℝ] V) ≃ₗ[ℝ] T)
    (effects : ∀ a b : V, orderEffect a → orderEffect b → orderEffect (e (a ⊗ₜ[ℝ] b)))
    (law : ∀ a b c d : V, orderEffect a → orderEffect b → orderEffect c → orderEffect d →
      Q.sp (e (a ⊗ₜ[ℝ] b)) (e (c ⊗ₜ[ℝ] d)) = e ((P.sp a c) ⊗ₜ[ℝ] (P.sp b d))) :
    ∃ (k : ℕ) (n : Fin k → ℕ)
      (f : V ≃ₗ[ℝ] selfAdjoint (∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ)),
      (∀ i, 0 < n i) ∧ (f (orderUnit V) : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ) = 1 ∧
      (∀ x, orderEffect x → (f (P.sp x x) : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ) = f x * f x) ∧
      ∀ x, 0 ≤ x ↔ ∃ y, (f x : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ) = f y * f y := by
  obtain ⟨A, g, hg, hp⟩ := TwoCopies.Selectors.Reconstruction.vdw_reconstruction archV normV P
  have unit : g.symm 1 = orderUnit V := g.symm_apply_eq.mpr hg.symm
  have pos (x : A.V) : Positive x ↔ 0 ≤ g.symm x := by rw [hp, g.apply_symm_apply]
  obtain ⟨eff, dist⟩ := TwoCopies.Composite.Qubit.order_chart g.symm unit pos normV
  obtain ⟨R, hr⟩ := TwoCopies.Composite.Qubit.from_order g.symm unit eff dist P
  have ht : HT R := by
    refine (HT_iff_bare R).2 ⟨T, inferInstance, (TensorProduct.congr g.symm g.symm).trans e,
      archT, normT, fun a b => ?_, Q, fun a b c d => ?_⟩
    · rw [LinearEquiv.trans_apply, TensorProduct.congr_tmul]
      exact effects _ _ ((eff _).1 a.property) ((eff _).1 b.property)
    · simp only [LinearEquiv.trans_apply, TensorProduct.congr_tmul, hr]
      exact law _ _ _ _ ((eff _).1 a.property) ((eff _).1 b.property) ((eff _).1 c.property)
        ((eff _).1 d.property)
  obtain ⟨k, n, f, hn, f1, fsq⟩ := selfAdjoint_of_type (compositeTyping R ht).1
  refine ⟨k, n, g.trans f, hn, ?_, ?_, fun x => ?_⟩
  · rw [LinearEquiv.trans_apply, hg, f1]
  · intro x hx
    have h : IsEffect (g x) := (eff _).2 (by rwa [g.symm_apply_apply])
    have hxx : g (P.sp x x) = g x * g x := by
      rw [← show R.sp (g x) (g x) = g x * g x from TwoCopies.Composite.square_left R ⟨_, h⟩]
      apply g.symm.injective
      rw [hr, g.symm_apply_apply, g.symm_apply_apply]
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hxx, fsq]
  · rw [hp]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨g.symm y, ?_⟩
      rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, g.apply_symm_apply, ← hy, fsq]
    · rintro ⟨y, hy⟩
      refine ⟨g y, f.injective (Subtype.ext ?_)⟩
      rw [fsq]
      exact hy.symm

end TwoCopies.CompositeProof

