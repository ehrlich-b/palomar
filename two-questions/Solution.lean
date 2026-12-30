module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.Real.Sqrt
import JointEqualityXor.Constructions

/-!
# Joint equality and XOR decoding frontier on Euclidean Bloch balls

Proves `JointEqualityXor.joint_equality_xor_frontier` matching `Challenge.lean` without
importing `Challenge`.
-/

@[expose] public section

namespace JointEqualityXor

open scoped BigOperators RealInnerProductSpace

noncomputable section

/-- Four labels represented as pairs of bits `(g, x)`. -/
abbrev Label := Bool × Bool

/-- Vectors in `ℝ^d` carrying the closed Euclidean unit ball `∑ t, r t ^ 2 ≤ 1`. -/
abbrev Space (d : ℕ) := Fin d → ℝ

/-- An affine yes-or-no measurement effect `x ↦ bias + ∑ t, vec t * x t` on `ℝ^d`. -/
structure Effect (d : ℕ) where
  bias : ℝ
  vec : Space d

/-- Born evaluation of an affine effect on a Bloch vector `x`. -/
def Effect.eval {d : ℕ} (E : Effect d) (x : Space d) : ℝ :=
  E.bias + ∑ t : Fin d, E.vec t * x t

/-- Validity of an affine effect: probabilities lie in `[0, 1]` on the closed unit ball. -/
def IsEffect {d : ℕ} (E : Effect d) : Prop :=
  ∀ x : Space d, ∑ t : Fin d, x t ^ 2 ≤ 1 → 0 ≤ E.eval x ∧ E.eval x ≤ 1

/-- A one-way prepare-and-measure protocol over the closed unit ball of `ℝ^d` using `m`
positive-probability shared random seeds, supporting both equality tests and XOR-triad
decoding on the same encoding. -/
structure Protocol (d : ℕ) where
  m : ℕ
  w : Fin m → ℝ
  enc : Fin m → Label → Space d
  eqTest : Fin m → Label → Effect d
  xorTest : Fin m → Fin 3 → Effect d
  hw_pos : ∀ k, 0 < w k
  hw_sum : ∑ k, w k = 1
  henc : ∀ k i, ∑ t : Fin d, enc k i t ^ 2 ≤ 1
  heq : ∀ k j, IsEffect (eqTest k j)
  hxor : ∀ k q, IsEffect (xorTest k q)

/-- Averaged probability of answering "same" on label pair `(i, j)`. -/
def eqAccept {d : ℕ} (P : Protocol d) (i j : Label) : ℝ :=
  ∑ k, P.w k * (P.eqTest k j).eval (P.enc k i)

/-- Worst-case two-sided equality error over all 16 pairs is at most `ε`. -/
def EqErrorLe {d : ℕ} (P : Protocol d) (ε : ℝ) : Prop :=
  (∀ i, 1 - eqAccept P i i ≤ ε) ∧ (∀ i j, i ≠ j → eqAccept P i j ≤ ε)

/-- The three balanced XOR-triad functions on `(g, x)`: `0 ↦ g`, `1 ↦ x`, `2 ↦ g ⊕ x`. -/
def xorTarget (q : Fin 3) (i : Label) : Bool :=
  match q.val with
  | 0 => i.1
  | 1 => i.2
  | _ => xor i.1 i.2

/-- Averaged probability of correctly decoding `xorTarget q i` on input `i`. -/
def xorCorrect {d : ℕ} (P : Protocol d) (q : Fin 3) (i : Label) : ℝ :=
  ∑ k, P.w k *
    (if xorTarget q i then (P.xorTest k q).eval (P.enc k i)
     else 1 - (P.xorTest k q).eval (P.enc k i))

/-- Worst-case XOR-triad recovery probability over all 12 `(q, i)` pairs is at least `R`. -/
def XorRecoveryGe {d : ℕ} (P : Protocol d) (R : ℝ) : Prop :=
  ∀ q i, R ≤ xorCorrect P q i

private def toEuc {d : ℕ} (x : Space d) : Internal.Space d :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm x

private lemma toEuc_inner {d : ℕ} (u v : Space d) :
    ⟪toEuc u, toEuc v⟫ = ∑ t : Fin d, u t * v t := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [toEuc, WithLp.equiv_symm_apply, star_trivial, dotProduct]
  exact Finset.sum_congr rfl fun t _ => mul_comm _ _

private lemma toEuc_norm_le_one_iff {d : ℕ} (x : Space d) :
    ‖toEuc x‖ ≤ 1 ↔ ∑ t : Fin d, x t ^ 2 ≤ 1 := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), one_pow, ← real_inner_self_eq_norm_sq, toEuc_inner]
  simp_rw [sq]

private lemma xorTarget_eq_internal (q : Fin 3) (i : Label) :
    xorTarget q i = Internal.xorTarget q i := by
  fin_cases q <;> rfl

/-- Sharp joint equality-and-XOR frontier and minimum shared-seed support counts on `ℝ^d`
for all `d ≥ 2`. -/
theorem joint_equality_xor_frontier (d : ℕ) (hd : 2 ≤ d)
    (b : ℝ) (hb0 : 0 < b) (hb1 : b < 1) (hbeq : b ^ 3 + 2 * b ^ 2 + 9 * b = 8) :
    let s := Real.sqrt (1 + b)
    let t := Real.sqrt (3 - b)
    let e := b / (1 + 3 * b)
    let α := 4 * e / (3 - s * (1 - b / 2))
    let h := (3 - b + 2 * s * t) / 12
    let rMax := (1 + α * h + (1 - α) * Real.sqrt (min d 3 : ℕ) / 3) / 2
    (∀ P : Protocol d, ∀ δ, EqErrorLe P δ → e ≤ δ) ∧
    (d = 2 →
      (∀ P : Protocol 2, EqErrorLe P e → 4 ≤ P.m) ∧
      ∃ P : Protocol 2, P.m = 4 ∧ EqErrorLe P e) ∧
    (3 ≤ d →
      (∀ P : Protocol d, EqErrorLe P e → 3 ≤ P.m) ∧
      ∃ P : Protocol d, P.m = 3 ∧ EqErrorLe P e) ∧
    (∀ P : Protocol d, EqErrorLe P e → ∀ R, XorRecoveryGe P R → R ≤ rMax) ∧
    (d = 2 →
      (∀ P : Protocol 2, EqErrorLe P e → XorRecoveryGe P rMax → 9 ≤ P.m) ∧
      ∃ P : Protocol 2, P.m = 9 ∧ EqErrorLe P e ∧ XorRecoveryGe P rMax) ∧
    (3 ≤ d →
      (∀ P : Protocol d, EqErrorLe P e → XorRecoveryGe P rMax → 7 ≤ P.m) ∧
      ∃ P : Protocol d, P.m = 7 ∧ EqErrorLe P e ∧ XorRecoveryGe P rMax) := by
  have hb : Internal.RootSpec b := ⟨hb0, hb1, hbeq⟩
  have hnorm_of_eff {k : ℕ} {E : Effect k} (hE : IsEffect E) :
      ‖toEuc E.vec‖ ≤ E.bias ∧ ‖toEuc E.vec‖ ≤ 1 - E.bias := by
    rw [← Internal.isEffect_iff_norm_le]
    intro x hx
    have hx' : ∑ t : Fin k, x.ofLp t ^ 2 ≤ 1 := by
      rw [← toEuc_norm_le_one_iff]; exact hx
    have hval := hE x.ofLp hx'
    have hev : E.eval x.ofLp = E.bias + ⟪toEuc E.vec, x⟫ := by
      unfold Effect.eval
      congr 1
      simpa [toEuc] using (toEuc_inner E.vec x.ofLp).symm
    rwa [← hev]
  have heff_of_norm {k : ℕ} {a : ℝ} {v : Internal.Space k}
      (h : ‖v‖ ≤ a ∧ ‖v‖ ≤ 1 - a) : IsEffect ⟨a, v.ofLp⟩ := by
    have hE := (Internal.isEffect_iff_norm_le a v).mpr h
    intro x hx
    have hx' : ‖toEuc x‖ ≤ 1 := (toEuc_norm_le_one_iff x).mpr hx
    have hval := hE (toEuc x) hx'
    have hev : (⟨a, v.ofLp⟩ : Effect k).eval x = a + ⟪v, toEuc x⟫ := by
      unfold Effect.eval
      congr 1
      simpa [toEuc] using (toEuc_inner v.ofLp x).symm
    rwa [hev]
  have heq_accept_eq {k : ℕ} (P : Protocol k) (i j : Label) :
      eqAccept P i j = Internal.mixEq P.w (fun c l => toEuc (P.enc c l))
        (fun c l => (P.eqTest c l).bias) (fun c l => toEuc (P.eqTest c l).vec) i j := by
    unfold eqAccept Internal.mixEq Internal.seedTable Effect.eval
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [toEuc_inner]
  have hxor_correct_eq {k : ℕ} (P : Protocol k) (q : Fin 3) (i : Label) :
      xorCorrect P q i = Internal.mixXor P.w (fun c l => toEuc (P.enc c l))
        (fun c r => (P.xorTest c r).bias) (fun c r => toEuc (P.xorTest c r).vec) q i := by
    unfold xorCorrect Internal.mixXor Internal.singleXorCorrect Effect.eval
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [xorTarget_eq_internal, toEuc_inner]
  let hmkProto {k m : ℕ} (w : Fin m → ℝ) (enc : Fin m → Label → Internal.Space k)
      (eqA : Fin m → Label → ℝ) (eqV : Fin m → Label → Internal.Space k)
      (xorA : Fin m → Fin 3 → ℝ) (xorV : Fin m → Fin 3 → Internal.Space k)
      (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (henc : ∀ i l, ‖enc i l‖ ≤ 1)
      (heq : ∀ i j, ‖eqV i j‖ ≤ eqA i j ∧ ‖eqV i j‖ ≤ 1 - eqA i j)
      (hxor : ∀ i q, ‖xorV i q‖ ≤ xorA i q ∧ ‖xorV i q‖ ≤ 1 - xorA i q) :
      Protocol k :=
    { m := m
      w := w
      enc := fun i l => (enc i l).ofLp
      eqTest := fun i j => ⟨eqA i j, (eqV i j).ofLp⟩
      xorTest := fun i q => ⟨xorA i q, (xorV i q).ofLp⟩
      hw_pos := hw_pos
      hw_sum := hw_sum
      henc := fun i l => (toEuc_norm_le_one_iff (enc i l).ofLp).mp (henc i l)
      heq := fun i j => heff_of_norm (heq i j)
      hxor := fun i q => heff_of_norm (hxor i q) }
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P δ hδ
    exact Internal.equality_lower_bound hb P.w P.hw_pos P.hw_sum
      (fun k l => toEuc (P.enc k l)) (fun k l => (toEuc_norm_le_one_iff _).mpr (P.henc k l))
      (fun k j => (P.eqTest k j).bias) (fun k j => toEuc (P.eqTest k j).vec)
      (fun k j => hnorm_of_eff (P.heq k j)) δ
      (fun i => by rw [← heq_accept_eq]; exact hδ.1 i)
      (fun i j hij => by rw [← heq_accept_eq]; exact hδ.2 i j hij)
  · intro hd2
    refine ⟨fun P hP => ?_, ?_⟩
    · exact (Internal.equality_and_xor_rigidity (le_refl 2) hb P.w P.hw_pos P.hw_sum
        (fun k l => toEuc (P.enc k l)) (fun k l => (toEuc_norm_le_one_iff _).mpr (P.henc k l))
        (fun k j => (P.eqTest k j).bias) (fun k j => toEuc (P.eqTest k j).vec)
        (fun k j => hnorm_of_eff (P.heq k j))
        (fun k q => (P.xorTest k q).bias) (fun k q => toEuc (P.xorTest k q).vec)
        (fun k q => hnorm_of_eff (P.hxor k q))
        (fun i => by rw [← heq_accept_eq]; exact hP.1 i)
        (fun i j hij => by rw [← heq_accept_eq]; exact hP.2 i j hij)).1 rfl
    · obtain ⟨w, enc, eqA, eqV, xorA, xorV, hw_pos, hw_sum, henc, heq, hxor, hdiag, hoff⟩ :=
        Internal.exists_four_seed_eq hb
      refine ⟨hmkProto w enc eqA eqV xorA xorV hw_pos hw_sum henc heq hxor, rfl, ?_, ?_⟩
      · intro i; rw [heq_accept_eq]; exact hdiag i
      · intro i j hij; rw [heq_accept_eq]; exact hoff i j hij
  · intro hd3
    refine ⟨fun P hP => ?_, ?_⟩
    · exact (Internal.equality_and_xor_rigidity hd hb P.w P.hw_pos P.hw_sum
        (fun k l => toEuc (P.enc k l)) (fun k l => (toEuc_norm_le_one_iff _).mpr (P.henc k l))
        (fun k j => (P.eqTest k j).bias) (fun k j => toEuc (P.eqTest k j).vec)
        (fun k j => hnorm_of_eff (P.heq k j))
        (fun k q => (P.xorTest k q).bias) (fun k q => toEuc (P.xorTest k q).vec)
        (fun k q => hnorm_of_eff (P.hxor k q))
        (fun i => by rw [← heq_accept_eq]; exact hP.1 i)
        (fun i j hij => by rw [← heq_accept_eq]; exact hP.2 i j hij)).2.1 hd3
    · obtain ⟨w, enc, eqA, eqV, xorA, xorV, hw_pos, hw_sum, henc, heq, hxor, hdiag, hoff⟩ :=
        Internal.exists_three_seed_eq hd3 hb
      refine ⟨hmkProto w enc eqA eqV xorA xorV hw_pos hw_sum henc heq hxor, rfl, ?_, ?_⟩
      · intro i; rw [heq_accept_eq]; exact hdiag i
      · intro i j hij; rw [heq_accept_eq]; exact hoff i j hij
  · intro P hP R hR
    exact (Internal.equality_and_xor_rigidity hd hb P.w P.hw_pos P.hw_sum
      (fun k l => toEuc (P.enc k l)) (fun k l => (toEuc_norm_le_one_iff _).mpr (P.henc k l))
      (fun k j => (P.eqTest k j).bias) (fun k j => toEuc (P.eqTest k j).vec)
      (fun k j => hnorm_of_eff (P.heq k j))
      (fun k q => (P.xorTest k q).bias) (fun k q => toEuc (P.xorTest k q).vec)
      (fun k q => hnorm_of_eff (P.hxor k q))
      (fun i => by rw [← heq_accept_eq]; exact hP.1 i)
      (fun i j hij => by rw [← heq_accept_eq]; exact hP.2 i j hij)).2.2.1 R
      (fun q i => by rw [← hxor_correct_eq]; exact hR q i)
  · intro hd2
    subst hd2
    refine ⟨fun P hP hR => ?_, ?_⟩
    · exact ((Internal.equality_and_xor_rigidity (le_refl 2) hb P.w P.hw_pos P.hw_sum
        (fun k l => toEuc (P.enc k l)) (fun k l => (toEuc_norm_le_one_iff _).mpr (P.henc k l))
        (fun k j => (P.eqTest k j).bias) (fun k j => toEuc (P.eqTest k j).vec)
        (fun k j => hnorm_of_eff (P.heq k j))
        (fun k q => (P.xorTest k q).bias) (fun k q => toEuc (P.xorTest k q).vec)
        (fun k q => hnorm_of_eff (P.hxor k q))
        (fun i => by rw [← heq_accept_eq]; exact hP.1 i)
        (fun i j hij => by rw [← heq_accept_eq]; exact hP.2 i j hij)).2.2.2
        (fun q i => by rw [← hxor_correct_eq]; exact hR q i)).1 rfl
    · obtain ⟨w, enc, eqA, eqV, xorA, xorV, hw_pos, hw_sum, henc, heq, hxor, hdiag, hoff, hrx⟩ :=
        Internal.exists_nine_seed_joint hb
      refine ⟨hmkProto w enc eqA eqV xorA xorV hw_pos hw_sum henc heq hxor, rfl, ⟨?_, ?_⟩, ?_⟩
      · intro i; rw [heq_accept_eq]; exact hdiag i
      · intro i j hij; rw [heq_accept_eq]; exact hoff i j hij
      · intro q i; rw [hxor_correct_eq]; exact hrx q i
  · intro hd3
    refine ⟨fun P hP hR => ?_, ?_⟩
    · exact ((Internal.equality_and_xor_rigidity hd hb P.w P.hw_pos P.hw_sum
        (fun k l => toEuc (P.enc k l)) (fun k l => (toEuc_norm_le_one_iff _).mpr (P.henc k l))
        (fun k j => (P.eqTest k j).bias) (fun k j => toEuc (P.eqTest k j).vec)
        (fun k j => hnorm_of_eff (P.heq k j))
        (fun k q => (P.xorTest k q).bias) (fun k q => toEuc (P.xorTest k q).vec)
        (fun k q => hnorm_of_eff (P.hxor k q))
        (fun i => by rw [← heq_accept_eq]; exact hP.1 i)
        (fun i j hij => by rw [← heq_accept_eq]; exact hP.2 i j hij)).2.2.2
        (fun q i => by rw [← hxor_correct_eq]; exact hR q i)).2 hd3
    · obtain ⟨w, enc, eqA, eqV, xorA, xorV, hw_pos, hw_sum, henc, heq, hxor, hdiag, hoff, hrx⟩ :=
        Internal.exists_seven_seed_joint hd3 hb
      refine ⟨hmkProto w enc eqA eqV xorA xorV hw_pos hw_sum henc heq hxor, rfl, ⟨?_, ?_⟩, ?_⟩
      · intro i; rw [heq_accept_eq]; exact hdiag i
      · intro i j hij; rw [heq_accept_eq]; exact hoff i j hij
      · intro q i; rw [hxor_correct_eq]; exact hrx q i

end
end JointEqualityXor
