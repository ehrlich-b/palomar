/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import SequentialJordan.Geometry.Glue
public import SequentialJordan.Jordan.Laws
public import SequentialJordan.Jordan.Spectral
public import SequentialJordan.Product.Setting
public import SequentialJordan.Product.StrictWitness

/-!
# The Jordan product and the given product on sharp effects

For sharp `p`, the map `L p` is `x ↦ 2p(px) - px`.
-/

@[expose] public section

universe uOct
/-!
A second form of the end theorem: the Jordan product is tied to the given product on sharps.
For sharp p: p is a Jordan idempotent, multiplication by p is ½(1 + L p − L (1−p)),
and L p is the quadratic map 2 (p·)² − (p·).
-/
open Filter Topology Sequential Sequential.Reconstruction
noncomputable section
namespace RedC
attribute [local instance] ordered scaled
variable {V : Type uOct} [OrderUnitSpace V]
local notation "U" => orderUnit V
local notation "E" => orderEffect
namespace JP
open Base
variable {S : Base V} {p x : V}

lemma kill (hp : S.Sharp p) (x : V) : S.L p (S.L (U-p) x) = 0 :=
  extE (A := (S.L p).comp (S.L (U-p))) (B := 0)
    (fun y hy => S.orth hp (S.EL (S.co hp).1 hy) (S.left (S.co hp).1 hy)) x

lemma kill' (hp : S.Sharp p) (x : V) : S.L (U-p) (S.L p x) = 0 :=
  extE (A := (S.L (U-p)).comp (S.L p)) (B := 0)
    (fun y hy => S.orth (S.co hp) (S.EL hp.1 hy) (by rw [sub_sub_cancel]; exact S.left hp.1 hy)) x

lemma quad (hp : S.Sharp p) (x : V) :
    S.L p x = (2:ℝ) • Ts S p (Ts S p x) - Ts S p x := by
  simp only [Ts,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.id_apply,map_smul,map_add,map_sub,S.nest hp hp le_rfl,
    S.nest (S.co hp) (S.co hp) le_rfl,kill hp,kill' hp]
  module

theorem tied (S : Setting V) (I : Identity S.Sharp S.L) (X : Simple S.toBase) :
    ∃ m : V →ₗ[ℝ] V →ₗ[ℝ] V,
    ((∀ a b, m a b = m b a) ∧ (∀ a, m U a = a) ∧
      (∀ a b, m a (m (m a a) b) = m (m a a) (m a b)) ∧
      (∀ a b, ‖m a b‖ ≤ ‖a‖ * ‖b‖) ∧ (∀ a, ‖m a a‖ = ‖a‖^2) ∧
      (∀ a b, ‖m a a‖ ≤ ‖m a a + m b b‖) ∧ (∀ x, 0 ≤ x ↔ ∃ y, m y y = x)) ∧
    (∀ p, S.Sharp p → m p p = p) ∧
    (∀ p, S.Sharp p → ∀ x, m p x = (2:ℝ)⁻¹ • (x + S.L p x - S.L (U-p) x)) ∧
    (∀ p, S.Sharp p → ∀ x, S.L p x = (2:ℝ) • m p (m p x) - m p x) := by
  obtain ⟨m,c,u,bd,sh⟩ := productA (hyp_of_setting S I)
  have P : Prod S.toBase m := ⟨c,u,bd,sh⟩
  refine ⟨m,⟨c,u,jordan P X,mulBound P X,normSq P X,
    fun a b => S.nmono (sqPos P X a) (le_add_of_nonneg_right (sqPos P X b)),
    fun x => ⟨fun hx => root P X hx,fun ⟨y,hy⟩ => hy ▸ sqPos P X y⟩⟩,?_,?_,?_⟩
  · intro p hp
    rw [sh p hp]; exact TsSelf hp
  · intro p hp x
    rw [sh p hp]; rfl
  · intro p hp x
    rw [sh p hp,sh p hp]; exact quad hp x

end JP
end RedC
end

namespace Whole2
variable {V : Type uOct} [OrderUnitSpace V]

def gOfA (T : StepA.Setting V) : InfiniteReduction.Setting V :=
  { toFiveProduct := T.toFiveProduct, complete := T.complete, cone_closed := T.cone_closed,
    order_norm := T.order_norm, SC := T.SC, CC := T.CC }

def aOfC (S : RedC.Setting V) : StepA.Setting V :=
  { toFiveProduct := S.toFiveProduct, complete := S.complete, cone_closed := S.cone_closed,
    order_norm := S.order_norm, SC := S.SC, CC := S.CC }

theorem sharp_norm_symmetry : ∀ (V : Type uOct) [OrderUnitSpace V] (S : RedC.Setting V), S.N := by
  intro V _ S
  exact StepA.Down.halfA (fun W _ T nz => InfiniteReduction.halfB W (gOfA T) nz) V (aOfC S)

/-- Every Setting carries a JB product that is tied to the given product on sharps. -/
theorem jb_tied (S : RedC.Setting V) :
    ∃ m : V →ₗ[ℝ] V →ₗ[ℝ] V,
    ((∀ a b, m a b = m b a) ∧ (∀ a, m (orderUnit V) a = a) ∧
      (∀ a b, m a (m (m a a) b) = m (m a a) (m a b)) ∧
      (∀ a b, ‖m a b‖ ≤ ‖a‖ * ‖b‖) ∧ (∀ a, ‖m a a‖ = ‖a‖^2) ∧
      (∀ a b, ‖m a a‖ ≤ ‖m a a + m b b‖) ∧ (∀ x, 0 ≤ x ↔ ∃ y, m y y = x)) ∧
    (∀ p, S.Sharp p → m p p = p) ∧
    (∀ p, S.Sharp p → ∀ x,
      m p x = (2:ℝ)⁻¹ • (x + S.L p x - S.L (orderUnit V - p) x)) ∧
    (∀ p, S.Sharp p → ∀ x, S.L p x = (2:ℝ) • m p (m p x) - m p x) :=
  RedC.JP.tied S
    (RedC.Facts.identity (S := S.toBase) ⟨S.SC,S.CC,sharp_norm_symmetry V S⟩)
    ⟨RedC.JP.b2 S.toBase S.SC S.CC,RedC.JP.b4 S.toBase,RedC.JP.b5 S.toBase,
      RedC.JP.c7 S.toBase S.SC S.CC⟩

end Whole2
