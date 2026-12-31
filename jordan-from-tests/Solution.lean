/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import SequentialJordan.Compression
public import SequentialJordan.Quadratic

/-!
# Convex normal sequential effect algebras are unit intervals of JB-algebras

The three theorems of `Challenge.lean`, proved. The definitions are those of the Challenge; they are
in `SequentialJordan/Statement.lean`.
-/

@[expose] public section

namespace NormalSEA

universe u
variable {E : Type u}

open Sequential in
attribute [local instance] RedC.ordered RedC.scaled in
/-- **The full form.** The bijection also keeps zero, unit, sums and scalars. The product `x ◦ x` is
the Jordan square, and a sharp first factor acts as the quadratic map `x ↦ 2p(px) - px`. -/
theorem representation (F : SEA E) :
    ∃ (A : Type u) (_ : NormedAddCommGroup A) (_ : NormedSpace ℝ A) (_ : CompleteSpace A)
      (J : JB A) (f : E ≃ J.interval), IsConvexIso F J f ∧
      (∀ x, (f (F.seq x x)).val = J.star (f x).val (f x).val) ∧
      ∀ p, Sharp F p → ∀ x, (f (F.seq p x)).val =
        (2 : ℝ) • J.star (f p).val (J.star (f p).val (f x).val) - J.star (f p).val (f x).val := by
  obtain ⟨W,o,⟨D⟩⟩ := display F
  obtain ⟨m,⟨c,l,j,b,s,n,pos⟩,-,-,quad,sq,-⟩ := Whole3.common_product D.S
  let J : JB W := {
    star := m, comm := c, unit := orderUnit W, left := l
    jordan := fun a y => (c _ a).trans ((j a y).trans (congrArg (m (m a a)) (c a y)))
    bound := b, square := s, monotone := n }
  have ord (a b : W) : J.le a b ↔ a ≤ b := by
    rw [← sub_nonneg, pos]
    exact exists_congr fun _ => eq_comm
  let f : E → J.interval := fun x => ⟨D.e x, (ord _ _).mpr (D.mem x).1, (ord _ _).mpr (D.mem x).2⟩
  have sur : Function.Surjective f := by
    intro y
    obtain ⟨x,h⟩ := (D.full y.val).mp ⟨(ord _ _).mp y.property.1, (ord _ _).mp y.property.2⟩
    exact ⟨x, Subtype.ext h⟩
  refine ⟨W, inferInstance, inferInstance, D.jb.1, J,
    Equiv.ofBijective f ⟨fun _ _ h => D.inj (congrArg Subtype.val h), sur⟩, ⟨D.zero, D.unit,
      fun x y => (D.order x y).symm.trans (ord _ _).symm, fun x y z => (D.sum x y z).symm, D.act⟩,
    fun x => (D.prod x x).trans (sq _ (D.mem x)).symm, fun p hp x => ?_⟩
  exact (D.left p x).symm.trans (quad _ (D.sharp hp) _)

/-- This is the statement asked for in Higuchi's Open Problem 1.1. Every convex normal sequential
effect algebra is order isomorphic to the unit interval of a real unital JB-algebra. -/
theorem order_representation (F : SEA E) :
    ∃ (A : Type u) (_ : NormedAddCommGroup A) (_ : NormedSpace ℝ A) (_ : CompleteSpace A)
      (J : JB A) (f : E ≃ J.interval), ∀ x y, F.le x y ↔ J.le (f x).val (f y).val := by
  obtain ⟨A,i,j,c,J,f,h,-⟩ := representation F
  exact ⟨A,i,j,c,J,f,h.order⟩

/-- Compressibility and quadraticity follow from the axioms. Higuchi's Open Problem 2.1 asks for this. -/
theorem compressible_and_quadratic (F : SEA E) : Compressible F ∧ Quadratic F :=
  ⟨compression F, quadraticity F⟩

end NormalSEA
