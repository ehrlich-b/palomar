/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import SequentialJordan.Space.Archimedean

/-!
# The order unit norm

`size u x` is the least `r ≥ 0` with `-r • u ≤ x ≤ r • u`, and it is a norm.
-/

@[expose] public section

universe uOct
noncomputable section
namespace Bridge.Ready
variable {W : Type uOct} [AddCommGroup W] [PartialOrder W] [IsOrderedAddMonoid W]
  [Module ℝ W] [IsOrderedModule ℝ W] {u : W}
def radii (u x : W) : Set ℝ := {r | 0 ≤ r ∧ -x ≤ r • u ∧ x ≤ r • u}
def size (u x : W) : ℝ := sInf (radii u x)
variable (H : Ready u)
include H
lemma exists_radius (x : W) : (radii u x).Nonempty := by
  obtain ⟨a,p,h⟩ := H.bounds (-x)
  obtain ⟨b,q,k⟩ := H.bounds x
  exact ⟨max a b,p.trans (le_max_left _ _),h.trans (H.scalar _ _ (le_max_left _ _)),
    k.trans (H.scalar _ _ (le_max_right _ _))⟩
lemma size_nn (x : W) : 0 ≤ size u x :=
  le_csInf (H.exists_radius _) fun _ h => h.1
omit H [IsOrderedAddMonoid W] [IsOrderedModule ℝ W] in
lemma upper {x : W} {r : ℝ} (h : r ∈ radii u x) : size u x ≤ r :=
  csInf_le ⟨0,fun _ p => p.1⟩ h

lemma closed {x : W} {r : ℝ} (g : ∀ ε : ℝ, 0 < ε → x ≤ (r+ε) • u) : x ≤ r • u := by
  rw [← sub_nonpos]
  apply H.arch
  intro ε p
  rw [sub_le_iff_le_add,add_comm,← add_smul]
  exact g ε p

theorem attained (x : W) : size u x ∈ radii u x := by
  have e : ∀ ε : ℝ, 0 < ε → (size u x + ε) ∈ radii u x := by
    intro ε p
    obtain ⟨a,h,k⟩ := exists_lt_of_csInf_lt (H.exists_radius x)
      (show sInf (radii u x) < size u x + ε from lt_add_of_pos_right _ p)
    have t := H.scalar _ _ k.le
    exact ⟨h.1.trans k.le,h.2.1.trans t,h.2.2.trans t⟩
  exact ⟨H.size_nn x,H.closed fun ε p => (e ε p).2.1,H.closed fun ε p => (e ε p).2.2⟩

theorem law (x : W) (r : ℝ) (p : 0 ≤ r) :
    size u x ≤ r ↔ -(r • u) ≤ x ∧ x ≤ r • u := by
  constructor
  · intro h
    have t := H.scalar _ _ h
    exact ⟨neg_le.mp ((H.attained x).2.1.trans t), (H.attained x).2.2.trans t⟩
  · rintro ⟨h,g⟩
    exact upper ⟨p,neg_le.mp h,g⟩

lemma sz_zero : size u 0 = 0 := by
  exact le_antisymm (upper ⟨le_rfl,by simp,by simp⟩) (H.size_nn _)
lemma definite (x : W) (h : size u x = 0) : x = 0 := by
  have p := (H.law x 0 le_rfl).mp h.le
  rw [zero_smul,neg_zero] at p
  exact le_antisymm p.2 p.1
lemma sz_add (x y : W) : size u (x+y) ≤ size u x + size u y := by
  obtain ⟨p,h,g⟩ := H.attained x
  obtain ⟨q,k,l⟩ := H.attained y
  apply upper
  exact ⟨add_nonneg p q,by rw [neg_add,add_smul]; exact add_le_add h k,
    by rw [add_smul]; exact add_le_add g l⟩
lemma sz_neg (x : W) : size u (-x) = size u x := by
  have k : ∀ z : W, size u (-z) ≤ size u z := by
    intro z
    obtain ⟨p,h,g⟩ := H.attained z
    exact upper ⟨p,by rwa [neg_neg],h⟩
  exact le_antisymm (k x) (by simpa only [neg_neg] using k (-x))
lemma sz_pos_mul (x : W) {r : ℝ} (p : 0 ≤ r) : size u (r • x) ≤ r * size u x := by
  obtain ⟨q,h,g⟩ := H.attained x
  refine upper ⟨mul_nonneg p q,?_,?_⟩
  · rw [← smul_neg,← smul_smul]; exact smul_le_smul_of_nonneg_left h p
  · rw [← smul_smul]; exact smul_le_smul_of_nonneg_left g p
lemma sz_mul (r : ℝ) (x : W) : size u (r • x) ≤ ‖r‖ * size u x := by
  rw [Real.norm_eq_abs]
  rcases le_total 0 r with h|h
  · rw [abs_of_nonneg h]; exact H.sz_pos_mul x h
  · rw [abs_of_nonpos h]
    simpa only [neg_smul,H.sz_neg] using H.sz_pos_mul x (neg_nonneg.mpr h)

def gauge (H : Ready u) : AddGroupNorm W where
  toFun := size u
  map_zero' := H.sz_zero
  neg' := H.sz_neg
  add_le' := H.sz_add
  eq_zero_of_map_eq_zero' := H.definite
@[instance_reducible]
def space (H : Ready u) : letI := H.gauge.toNormedAddCommGroup; NormedSpace ℝ W :=
  letI := H.gauge.toNormedAddCommGroup
  NormedSpace.mk H.sz_mul
end Bridge.Ready
