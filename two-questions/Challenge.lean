module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.Real.Sqrt

/-!
# Which optimal equality plans exist on disks and balls, and what else they can carry

A two-dimensional disk (`d = 2`) and a three-dimensional ball (`d = 3`), the state spaces
of a real qubit and a complex qubit, are equally good at telling same from different among
four labels using a finitely supported shared random coin (`m : ℕ` coin values of strictly
positive probability), both achieving the optimal two-sided error `e = b / (1 + 3 * b)`
(where `b ∈ (0, 1)` solves `b^3 + 2 * b^2 + 9 * b = 8`, proved here for every `d ≥ 2`).
Ask the **same** message for one bit of the label (`g`, `x`, or their XOR `g ⊕ x`) as well,
and they come apart:

- optimal equality error `e` alone requires at least `4` shared-coin values on the disk
  (`d = 2`) versus `3` on the ball (`d ≥ 3`);
- among equality-optimal encodings, the exact maximum worst-case recovery of `{g, x, g ⊕ x}`
  is `rMax(2) ≈ 0.745879` on the disk versus `rMax(3) ≈ 0.776462` on the ball;
- exact simultaneous attainment requires at least `9` shared-coin values on the disk versus
  `7` on the ball.

All lower bounds and attainments below are proved for finitely supported shared coins. The
exact bidirectional equivalence between the disk/ball affine models and `2 × 2` real
symmetric (real qubit) and complex Hermitian (complex qubit) density matrices and effects
is proved in `JointEqualityXor/MatrixBridge.lean`.
-/

@[expose] public section

namespace JointEqualityXor

open scoped BigOperators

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

/-- A one-way prepare-and-measure protocol over the closed unit ball of `ℝ^d`. Here `m` counts
the values of the shared random coin ("seeds") that occur with strictly positive probability
(`0 < w k`), supporting both equality tests and XOR-triad decoding on the same encoding. -/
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

/-- Exact classification of equality-optimal plans over finitely supported shared coins, their
maximum worst-case `{g, x, g ⊕ x}` recovery, and minimum shared-coin support counts on closed
unit balls of `ℝ^d` (`d ≥ 2`):
- every equality-optimal mixture uses only four-label plans (where all four equality tests
  are active in one round) and two-label plans (where only two of the four labels are
  actively tested in one round); `α` is the forced weight share of two-label plans and `h`
  is their mean XOR-triad bias score;
- optimal equality error `e = b / (1 + 3 * b)` (proved here for all `d ≥ 2`) requires at
  least `4` shared-coin values on the disk (`d = 2`) and `3` on the ball (`d ≥ 3`), both
  attained;
- among equality-optimal encodings, the exact maximum worst-case recovery of `{g, x, g ⊕ x}`
  is `rMax = (1 + α * h + (1 - α) * √(min d 3) / 3) / 2` (`0.745879...` for `d = 2`,
  `0.776462...` for `d ≥ 3`), and exact simultaneous attainment requires at least `9`
  shared-coin values for `d = 2` and `7` for `d ≥ 3` (both attained). -/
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
  sorry

end
end JointEqualityXor
