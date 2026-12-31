/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import SequentialJordan.Product.Setting

/-!
# What the product needs

The Jordan product is built in one file and its laws are checked in another. The statements `B1` to `B5` and
`C7` about binary digits and sums of orthogonal sharp effects are what passes between them.
-/

@[expose] public section

universe uOct

open Filter Topology Sequential Sequential.Reconstruction
noncomputable section
namespace RedC
attribute [local instance] ordered scaled
variable {V : Type uOct} [OrderUnitSpace V]
local notation "U" => orderUnit V
local notation "E" => orderEffect
namespace JP

/-- Multiplication by a sharp `p`: `½(1 + L p − L (1−p))`. -/
def Ts (S : Base V) (p : V) : V →ₗ[ℝ] V :=
  (2:ℝ)⁻¹ • (LinearMap.id + S.L p - S.L (U-p))

/-! A simple element is a list of pairs (coefficient, piece). -/
def tot : List (ℝ × V) → V
  | [] => 0
  | c :: l => c.2 + tot l
def val : List (ℝ × V) → V
  | [] => 0
  | c :: l => c.1 • c.2 + val l
def sq : List (ℝ × V) → V
  | [] => 0
  | c :: l => (c.1*c.1) • c.2 + sq l
/-- The same pieces with squared coefficients; `val (sqr l) = sq l`. -/
def sqr (l : List (ℝ × V)) : List (ℝ × V) := l.map fun c => (c.1*c.1, c.2)
def Top (S : Base V) : List (ℝ × V) → (V →ₗ[ℝ] V)
  | [] => 0
  | c :: l => c.1 • Ts S c.2 + Top S l
/-- Pieces are sharp and each lies under the complement of the sum of the later ones. -/
def Orth (S : Base V) : List (ℝ × V) → Prop
  | [] => True
  | c :: l => S.Sharp c.2 ∧ c.2 + tot l ≤ U ∧ Orth S l
/-- An orthogonal partition of the unit. -/
def Part (S : Base V) (l : List (ℝ × V)) : Prop := Orth S l ∧ tot l = U

/-! ## Binary digits as a tree of nested halvings -/
/-- Level `n` of the tree for the effect `a`. -/
def Level (S : Base V) (a : V) (n : ℕ) (l : List (ℝ × V)) : Prop :=
  Part S l ∧ ∀ c ∈ l, 0 ≤ c.1 ∧ c.1 + (2:ℝ)⁻¹^n ≤ 1 ∧ S.Comm a c.2 ∧
    c.1 • c.2 ≤ S.L c.2 a ∧ S.L c.2 a ≤ (c.1 + (2:ℝ)⁻¹^n) • c.2
/-- Level `n+1` splits every piece of level `n` in two. -/
def Refine (S : Base V) (n : ℕ) (l l' : List (ℝ × V)) : Prop :=
  ∃ d : ℝ × V → V, (∀ c ∈ l, S.Sharp (d c) ∧ d c ≤ c.2) ∧
    l' = l.flatMap fun c => [(c.1 + (2:ℝ)⁻¹^(n+1), d c), (c.1, c.2 - d c)]
/-- B1. Every effect has such a tree. -/
def B1 (S : Base V) : Prop :=
  ∀ a, E a → ∃ t : ℕ → List (ℝ × V), (∀ n, Level S a n (t n)) ∧ ∀ n, Refine S n (t n) (t (n+1))

/-! ## What the construction and the laws need -/
/-- B2. Orthogonal simple elements are norm dense. -/
def B2 (S : Base V) : Prop :=
  ∀ (x : V) (ε : ℝ), 0 < ε → ∃ l, Part S l ∧ ‖x - val l‖ ≤ ε
/-- B3. Orthogonal sharps multiply to zero and their multiplications commute. -/
def B3 (S : Base V) : Prop :=
  ∀ p q, S.Sharp p → S.Sharp q → p + q ≤ U →
    Ts S p q = 0 ∧ ∀ x, Ts S p (Ts S q x) = Ts S q (Ts S p x)
/-- B4. Squares of orthogonal simple elements, and the Jordan law on them. -/
def B4 (S : Base V) : Prop :=
  ∀ l, Orth S l → Top S l (val l) = sq l ∧
    ∀ x, Top S l (Top S (sqr l) x) = Top S (sqr l) (Top S l x)
/-- B5. The square of an orthogonal simple element is positive, with the squared norm. -/
def B5 (S : Base V) : Prop :=
  ∀ l, Part S l → 0 ≤ sq l ∧ ‖sq l‖ = ‖val l‖^2
/-- C7. Square roots of effects, as limits of orthogonal simple elements. -/
def C7 (S : Base V) : Prop :=
  ∀ a, E a → ∃ (r : ℕ → List (ℝ × V)) (y : V), (∀ n, Part S (r n)) ∧
    Tendsto (fun n => val (r n)) atTop (𝓝 y) ∧ Tendsto (fun n => sq (r n)) atTop (𝓝 a)

end JP
end RedC
end
