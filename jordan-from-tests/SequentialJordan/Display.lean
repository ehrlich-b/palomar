/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import SequentialJordan.Adapter
public import SequentialJordan.Jordan.Square

/-!
# The ordered space around the algebra

`display` puts a `SEA` onto the whole interval of an order unit space, together with everything the
main theorem says about that space.
-/

@[expose] public section

noncomputable section
open Sequential
namespace NormalSEA
universe u
attribute [local instance] RedC.ordered RedC.scaled

/-- The algebra `F` as the interval `[0,1]` of the ordered space `W`, with its product and the JB-algebra. -/
structure Display {X : Type u} (F : SEA X) (W : Type u) [OrderUnitSpace W] where
  S : RedC.Setting W
  e : X → W
  inj : Function.Injective e
  zero : e F.zero = 0
  unit : e F.one = orderUnit W
  full : ∀ v, orderEffect v ↔ ∃ x, e x = v
  order : ∀ x y, e x ≤ e y ↔ F.le x y
  sum : ∀ x y z, e x + e y = e z ↔ F.sum x y = some z
  act : ∀ r x, e (F.act r x) = r.val • e x
  prod : ∀ x y, e (F.seq x y) = S.sp (e x) (e y)
  jb : RedC.JB W

variable {X W : Type u} {F : SEA X}

theorem display (F : SEA X) :
    ∃ (Y : Type u) (_o : OrderUnitSpace Y), Nonempty (Display F Y) := by
  let := F.sea
  let := F.action
  obtain ⟨Y,o,i,S,h,g,k,_⟩ := Bridge.jordan X F.sigma
  exact ⟨Y,o,⟨⟨S,fun x => (i x).val,h.inj,h.zero,h.unit,h.full,
    fun _ _ => h.order.trans F.order_eq,fun _ _ _ => h.sum.trans F.sum_eq,
    h.scale,g,k⟩⟩⟩

namespace Display
variable [OrderUnitSpace W] (D : Display F W)

lemma mem (x : X) : orderEffect (D.e x) := (D.full _).mpr ⟨x,rfl⟩

lemma sharp {p : X} (hp : Sharp F p) : D.S.Sharp (D.e p) :=
  ⟨D.mem p,(D.S.onE (D.mem p) (D.mem p)).trans
    ((D.prod p p).symm.trans (congrArg D.e hp))⟩

lemma left (p a : X) : D.S.L (D.e p) (D.e a) = D.e (F.seq p a) :=
  (D.S.onE (D.mem p) (D.mem a)).trans (D.prod p a).symm

end Display

end NormalSEA
end
