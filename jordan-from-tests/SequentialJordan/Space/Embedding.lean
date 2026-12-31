/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Mathlib.Algebra.Module.MinimalAxioms
public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
public import Mathlib.Tactic.Abel
public import SequentialJordan.Space.Dilation

/-!
# The ordered vector space

`V E` is the group of differences of the cone, a real ordered vector space. The map `emb` sends `E` onto
the whole interval `[0, emb 1]` and keeps order, sums and scalars.
-/

@[expose] public section

universe uOct
open TauCeti TauCeti.EffectAlgebra Algebra
noncomputable section
namespace Bridge
open Mass
def V (E : Type uOct) [EffectAlgebra E] [Action E] := GrothendieckAddGroup (Mass E)
namespace V
variable {E : Type uOct} [EffectAlgebra E] [Action E]
instance : AddCommGroup (V E) := inferInstanceAs (AddCommGroup (GrothendieckAddGroup (Mass E)))
def j : Mass E →+ V E := GrothendieckAddGroup.of
lemma inj : Function.Injective (j (E:=E)) := GrothendieckAddGroup.of_injective
lemma diff (v : V E) : ∃ a b : Mass E, v = j a - j b := by
  unfold V at v
  refine AddLocalization.ind (S:=⊤) (p:=fun v => ∃ a b : Mass E, v = j a - j b) ?_ v
  rintro ⟨a,b⟩
  refine ⟨a,b,?_⟩
  change AddLocalization.mk a b =
    (AddLocalization.addMonoidOf ⊤) a - (AddLocalization.addMonoidOf ⊤) b.val
  rw [← AddLocalization.mk_zero_eq_addMonoidOf_mk,← AddLocalization.mk_zero_eq_addMonoidOf_mk,
    sub_eq_add_neg, GrothendieckAddGroup.neg_mk, AddLocalization.mk_add, zero_add]
  simp

instance : PartialOrder (V E) where
  le x y := ∃ a, y = x + j a
  le_refl x := ⟨0,by simp⟩
  le_trans x y z h g := by
    obtain ⟨a,rfl⟩ := h
    obtain ⟨b,rfl⟩ := g
    exact ⟨a+b,by rw [map_add,add_assoc]⟩
  le_antisymm x y h g := by
    obtain ⟨a,rfl⟩ := h
    obtain ⟨b,hb⟩ := g
    have k : j (a+b) = (0:V E) := by
      apply add_left_cancel (a:=x)
      rw [map_add,← add_assoc,← hb,add_zero]
    have e := pointed (inj (k.trans (map_zero j).symm))
    rw [e,map_zero,add_zero]
instance : IsOrderedAddMonoid (V E) where
  add_le_add_left x y h z := by
    obtain ⟨a,rfl⟩ := h
    exact ⟨a,add_right_comm _ _ _⟩
lemma nonneg (v : V E) : 0 ≤ v ↔ ∃ a, v = j a := by
  change (∃ a, v = 0 + j a) ↔ _
  simp only [zero_add]
lemma j_nn (a : Mass E) : 0 ≤ j a := (nonneg _).mpr ⟨_,rfl⟩

variable {r t : ℝ}
def onMass (r : ℝ) : Mass E →+ V E :=
  AddMonoidHom.mk' (fun a => j (dil r a)) (by
    intro a b
    by_cases p : 0 ≤ r
    · rw [dil_plus p,map_add]
    · simp [dil,not_lt.mpr (le_of_not_ge p)])
def D (r : ℝ) : V E →+ V E := GrothendieckAddGroup.lift (onMass r)
lemma D_j (r : ℝ) (a : Mass E) : D r (j a) = j (dil r a) :=
  DFunLike.congr_fun (GrothendieckAddGroup.lift.symm_apply_apply (onMass r)) a
lemma D_zero (v : V E) : D 0 v = 0 := by
  obtain ⟨a,b,rfl⟩ := diff v
  rw [map_sub,D_j,D_j,dil_zero,dil_zero,sub_self]
lemma D_one (v : V E) : D 1 v = v := by
  obtain ⟨a,b,rfl⟩ := diff v
  rw [map_sub,D_j,D_j,dil_one,dil_one]
lemma D_mul (p : 0 ≤ r) (q : 0 ≤ t) (v : V E) : D (r*t) v = D r (D t v) := by
  obtain ⟨a,b,rfl⟩ := diff v
  simp only [map_sub,D_j,dil_mul p q]
lemma D_add (p : 0 ≤ r) (q : 0 ≤ t) (v : V E) : D (r+t) v = D r v + D t v := by
  obtain ⟨a,b,rfl⟩ := diff v
  simp only [map_sub,D_j,dil_add p q,map_add]
  abel
def A (r : ℝ) : V E →+ V E := D (max r 0) - D (max (-r) 0)
lemma A_pos (p : 0 ≤ r) (v : V E) : A r v = D r v := by
  rw [A,sub_apply,max_eq_left p,max_eq_right (neg_nonpos.mpr p),D_zero,sub_zero]
lemma A_neg (r : ℝ) (v : V E) : A (-r) v = -A r v := by
  simp only [A,sub_apply,neg_neg,neg_sub]
lemma parts (r : ℝ) : max r 0 - max (-r) 0 = r := by
  rcases le_total r 0 with p|p
  · rw [max_eq_right p,max_eq_left (neg_nonneg.mpr p),zero_sub,neg_neg]
  · rw [max_eq_left p,max_eq_right (neg_nonpos.mpr p),sub_zero]
lemma A_sub (p : 0 ≤ r) (q : 0 ≤ t) (v : V E) : A (r-t) v = D r v - D t v := by
  rw [A,sub_apply,sub_eq_sub_iff_add_eq_add,
    ← D_add (le_max_right _ _) q,← D_add p (le_max_right _ _)]
  congr 2
  linarith [parts (r-t)]
lemma A_add (r t : ℝ) (v : V E) : A (r+t) v = A r v + A t v := by
  have e : r+t = (max r 0 + max t 0) - (max (-r) 0 + max (-t) 0) := by
    linarith [parts r,parts t]
  rw [e,A_sub (add_nonneg (le_max_right _ _) (le_max_right _ _))
    (add_nonneg (le_max_right _ _) (le_max_right _ _)),
    D_add (le_max_right _ _) (le_max_right _ _),D_add (le_max_right _ _) (le_max_right _ _)]
  simp only [A,sub_apply]
  abel
lemma A_mul_pos (p : 0 ≤ r) (q : 0 ≤ t) (v : V E) : A (r*t) v = A r (A t v) := by
  rw [A_pos (mul_nonneg p q),A_pos p,A_pos q,D_mul p q]
lemma A_mul_left (p : 0 ≤ r) (t : ℝ) (v : V E) : A (r*t) v = A r (A t v) := by
  rcases le_total 0 t with q|q
  · exact A_mul_pos p q _
  simpa only [mul_neg,A_neg,map_neg,neg_inj] using A_mul_pos p (neg_nonneg.mpr q) v
lemma A_mul (r t : ℝ) (v : V E) : A (r*t) v = A r (A t v) := by
  rcases le_total 0 r with p|p
  · exact A_mul_left p t _
  simpa only [neg_mul,A_neg,neg_inj] using A_mul_left (neg_nonneg.mpr p) t v
instance : SMul ℝ (V E) := ⟨fun r x => A r x⟩
instance : Module ℝ (V E) := Module.ofMinimalAxioms (fun r => map_add (A r))
  A_add A_mul (fun x => (A_pos zero_le_one x).trans (D_one x))
lemma smul_j (p : 0 ≤ r) (a : Mass E) : r • j a = j (dil r a) :=
  (A_pos p _).trans (D_j _ _)
instance : IsOrderedModule ℝ (V E) := IsOrderedModule.of_smul_nonneg (by
  intro r p v h
  obtain ⟨a,rfl⟩ := (nonneg v).mp h
  rw [smul_j p]
  exact j_nn _)

def emb (x : E) : V E := j (inc x)
lemma emb_inj : Function.Injective (emb (E:=E)) := inj.comp inc_inj
lemma emb_zero : emb (0:E) = 0 := map_zero j
lemma emb_pos (x : E) : 0 ≤ emb x := j_nn _
theorem emb_sum {x y z : E} : emb x + emb y = emb z ↔ Sum x y z := by
  rw [emb,emb,emb,← map_add,inj.eq_iff,inc_sum]
theorem emb_le {x y : E} : emb x ≤ emb y ↔ le x y := by
  constructor
  · rintro ⟨a,h⟩
    have e := inj (show j (a+inc x) = j (inc y) by rw [add_comm,map_add]; exact h.symm)
    obtain ⟨z,rfl,_⟩ := below e
    exact (inc_sum.mp (by rw [add_comm]; exact e)).left
  · rintro ⟨z,h⟩
    exact ⟨inc z,(emb_sum.mpr h).symm⟩
lemma emb_s (p : Valid r) (x : E) : emb (s r x) = r • emb x := by
  rw [emb,emb,smul_j p.1,dil_inc p]
theorem interval {v : V E} : 0 ≤ v ∧ v ≤ emb (1:E) ↔ ∃ x, emb x = v := by
  constructor
  · rintro ⟨p,q⟩
    obtain ⟨a,rfl⟩ := (nonneg v).mp p
    obtain ⟨b,h⟩ := q
    obtain ⟨x,f,_⟩ := below (inj (show j (a+b) = j (inc (1:E)) by rw [map_add]; exact h.symm))
    exact ⟨x,congrArg j f⟩
  · rintro ⟨x,rfl⟩
    exact ⟨emb_pos _,emb_le.mpr (le_one _)⟩
theorem generate {v : V E} (h : 0 ≤ v) : ∃ (r : ℝ) (x : E), 0 < r ∧ v = r • emb x := by
  obtain ⟨a,rfl⟩ := (nonneg v).mp h
  obtain ⟨r,x,p,e⟩ := represent a
  exact ⟨r,x,p,by rw [emb,smul_j p.le,← e]⟩
theorem bound (v : V E) : ∃ r : ℝ, 0 ≤ r ∧ v ≤ r • emb (1:E) := by
  obtain ⟨a,b,rfl⟩ := diff v
  obtain ⟨r,x,p,e⟩ := generate (j_nn a)
  refine ⟨r,p.le,(sub_le_self _ (j_nn b)).trans ?_⟩
  rw [e]
  exact smul_le_smul_of_nonneg_left (emb_le.mpr (le_one x)) p.le
end V
end Bridge
