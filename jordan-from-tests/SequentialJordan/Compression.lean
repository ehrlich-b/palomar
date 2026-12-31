/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import SequentialJordan.Display

/-!
# States that are certain of a sharp effect

Compressibility: such a state gives `p ◦ a` and `a` the same value.
-/

@[expose] public section

noncomputable section
open Sequential
namespace NormalSEA
universe u
attribute [local instance] RedC.ordered RedC.scaled
variable {X W : Type u} {F : SEA X} [OrderUnitSpace W]
local notation "U" => orderUnit W

/-- Square (u-p)-ta in the common product. The two other positive terms are
t L_(u-p) a and t² (u-a²). Thus only four effects are needed in the comparison. -/
theorem comparison (S : RedC.Setting W) {p a : W} (hp : S.Sharp p)
    (ha : orderEffect a) {t : ℝ} (ht : 0 ≤ t) :
    p + t • a ≤ (1+t^2) • U + t • S.L p a := by
  obtain ⟨m,⟨c,_,_,_,_,_,pos⟩,idem,formula,_,sq,_⟩ := Whole3.common_product S
  let q := U-p
  have iq : m q q = q := (idem q).mp (S.co hp)
  have cross : m q a = (2:ℝ)⁻¹ • (a + S.L q a - S.L p a) := by
    rw [formula q (S.co hp), show U - q = p from sub_sub_cancel _ _]
  have hsq : 0 ≤ m (q - t • a) (q - t • a) := (pos _).mpr ⟨_,rfl⟩
  have hlast : 0 ≤ U - m a a := sub_nonneg.mpr (by rw [sq a ha]; exact (S.closed a a ha ha).2)
  have hmid : 0 ≤ S.L q a := S.pos (S.co hp).1 ha.1
  have e : (1+t^2) • U + t • S.L p a - (p + t • a) =
      m (q - t • a) (q - t • a) + t • S.L q a + t^2 • (U - m a a) := by
    simp only [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,iq,c a q,cross]
    unfold q
    module
  exact sub_nonneg.mp (e.symm ▸ add_nonneg (add_nonneg hsq (smul_nonneg ht hmid))
    (smul_nonneg (sq_nonneg t) hlast))

lemma State.mono (ω : State F) {x y : X} (h : F.le x y) :
    (ω.value x).val ≤ (ω.value y).val := by
  obtain ⟨z,g⟩ := h
  rw [ω.additive _ _ _ g]
  exact le_add_of_nonneg_right (ω.value z).property.1

namespace Display
variable (D : Display F W)

/-- Pull a subconvex combination back to the effect algebra, retaining its state value. -/
lemma mix (ω : State F) (x y : X) (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (k : r+s ≤ 1) :
    ∃ z, D.e z = r • D.e x + s • D.e y ∧
      (ω.value z).val = r * (ω.value x).val + s * (ω.value y).val := by
  let i : unitInterval := ⟨r,hr,by linarith⟩
  let j : unitInterval := ⟨s,hs,by linarith⟩
  have up : r • D.e x + s • D.e y ≤ U := by
    apply (add_le_add (smul_le_smul_of_nonneg_left (D.mem x).2 hr)
      (smul_le_smul_of_nonneg_left (D.mem y).2 hs)).trans
    rw [← add_smul]
    exact (smul_le_smul_of_nonneg_right k OrderUnitSpace.ousUnit_nonneg).trans_eq (one_smul _ _)
  obtain ⟨z,hz⟩ := (D.full _).mp ⟨add_nonneg (smul_nonneg hr (D.mem x).1)
    (smul_nonneg hs (D.mem y).1),up⟩
  have v := (D.sum (F.act i x) (F.act j y) z).mp (by rw [D.act,D.act]; exact hz.symm)
  exact ⟨z,hz,by rw [ω.additive _ _ _ v,ω.scalar,ω.scalar]⟩

include D in
lemma lower {p : X} (hp : Sharp F p) (ω : State F) (cert : (ω.value p).val = 1) (a : X) :
    (ω.value a).val ≤ (ω.value (F.seq p a)).val := by
  by_contra! bad
  let t := ((ω.value a).val - (ω.value (F.seq p a)).val)/2
  have t0 : 0 < t := by unfold t; linarith
  have t1 : t ≤ 1 := by
    unfold t
    linarith [(ω.value a).property.2,(ω.value (F.seq p a)).property.1]
  have cmp := comparison D.S (D.sharp hp) (D.mem a) t0.le
  rw [D.left] at cmp
  have scaled := smul_le_smul_of_nonneg_left cmp (by norm_num : (0:ℝ) ≤ 1/4)
  obtain ⟨z,hz,vz⟩ := D.mix ω p a (1/4) (1/4*t) (by norm_num) (by positivity) (by linarith)
  obtain ⟨w,hw,vw⟩ := D.mix ω F.one (F.seq p a) (1/4*(1+t^2)) (1/4*t)
    (by positivity) (by positivity) (by nlinarith)
  have k : F.le z w := (D.order _ _).mp (by
    rw [hz,hw,D.unit]
    simpa only [smul_add,smul_smul] using scaled)
  have inequality := ω.mono k
  rw [vz,vw,cert,ω.normalized] at inequality
  have e : (ω.value a).val = (ω.value (F.seq p a)).val + 2*t := by unfold t; ring
  nlinarith [congrArg (fun r : ℝ => t*r) e, sq_pos_of_pos t0]

include D in
theorem compressible : Compressible F := by
  intro p hp a ω cert
  apply Subtype.ext
  have unit : F.seq p F.one = p := by
    let := F.sea
    exact TauCeti.SequentialEffectAlgebra.seqProd_one p
  have g := F.S1 p _ _ _ (F.add_compl a)
  rw [unit] at g
  have l := ω.additive _ _ _ g
  have r := ω.additive _ _ _ (F.add_compl a)
  have b := D.lower hp ω cert a
  have c := D.lower hp ω cert (F.compl a)
  linarith [ω.normalized]

end Display

theorem compression (F : SEA X) : Compressible F := by
  obtain ⟨W,o,⟨D⟩⟩ := display F
  exact D.compressible

end NormalSEA
end
