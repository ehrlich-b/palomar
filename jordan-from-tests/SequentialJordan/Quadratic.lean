/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import SequentialJordan.Display
public import SequentialJordan.JordanAlgebra

/-!
# The identity for two sharp effects

Quadraticity follows from the fundamental formula of Jordan algebras, taken at the unit.
-/

@[expose] public section

noncomputable section
open TauCeti TauCeti.Jordan Sequential
namespace NormalSEA
universe u
variable {W X : Type u} [o : OrderUnitSpace W] {F : SEA X}

-- In a Jordan algebra apply the fundamental formula at the unit.
lemma sandwichedSquare {A : Type u} [NonAssocCommRing A] [IsCommJordan A]
    [Module ℝ A] [SMulCommClass ℝ A A] (p q : A) (hq : q * q = q) :
    quadratic ℝ q (quadratic ℝ p q) = quadratic ℝ q p * quadratic ℝ q p := by
  rw [← quadratic_apply_one ℝ (quadratic ℝ q p),
    fundamentalFormula ℝ (isSMulRegular_two ℝ A)]
  simp only [LinearMap.comp_apply,quadratic_apply_one,hq]

/-- Only the two outer sharp filters and the square on an effect need identification. -/
theorem sharpQuadratic (S : RedC.Setting W) {p q : W} (hp : S.Sharp p) (hq : S.Sharp q) :
    S.L q (S.L p q) = S.sp (S.L q p) (S.L q p) := by
  obtain ⟨m,⟨comm,unit,jord,_,_,_,_⟩,idem,_,Q,sq,_⟩ := Whole3.common_product S
  let : NonAssocCommRing W := {
    o.toNormedAddCommGroup.toAddCommGroup with
    mul := fun x y => m x y
    one := orderUnit W
    mul_comm := comm
    one_mul := unit
    mul_one := fun x => (comm x _).trans (unit x)
    left_distrib := fun x y z => map_add (m x) y z
    right_distrib := fun x y z => by change m (x+y) z = _; rw [map_add]; rfl
    mul_zero := fun x => map_zero (m x)
    zero_mul := fun x => by change m 0 x = _; rw [map_zero]; rfl }
  let : IsCommJordan W := {
    lmul_comm_rmul_rmul := by
      intro a b
      rw [mul_comm (a*b), mul_comm b (a*a)]
      exact (jord a b).symm }
  let : SMulCommClass ℝ W W := ⟨fun r x y => (map_smul (m x) r y).symm⟩
  have eq (a : W) (ha : S.Sharp a) (b : W) : S.L a b = quadratic ℝ a b := by
    rw [quadratic_apply,show a*a = a from (idem a).mp ha]
    exact Q a ha b
  rw [← sq _ (S.EL hq.1 hp.1),eq q hq,eq p hp,eq q hq]
  exact sandwichedSquare p q ((idem q).mp hq)

theorem Display.quadraticity (D : Display F W) : Quadratic F := by
  intro p q hp hq
  have h := sharpQuadratic D.S (D.sharp hp) (D.sharp hq)
  rw [D.left p q,D.left q _,D.left q p,← D.prod] at h
  exact D.inj h

theorem quadraticity (F : SEA X) : Quadratic F := by
  obtain ⟨Y,oy,⟨D⟩⟩ := display F
  exact D.quadraticity

end NormalSEA

end
