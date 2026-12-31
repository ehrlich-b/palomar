/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import SequentialJordan.Geometry.Core

/-!
# Central cuts and points

Central sharp effects split the space. A `Point` is an ultrafilter of them, that is, a consistent choice
of one side of every central cut.
-/

@[expose] public section

universe uOct
noncomputable section
open Filter Topology Sequential Sequential.Reconstruction
namespace InfiniteReduction
attribute [local instance] ordered scaled
variable {V : Type uOct} [OrderUnitSpace V] {S : Base V}
local notation "U" => orderUnit V
local notation "E" => orderEffect
open Base
variable {a b c d x y z p q e f w : V} {r s t : ℝ}

lemma Base.idU (S : Base V) (x : V) : S.L U x = x :=
  Base.extE (A := S.L U) (B := LinearMap.id) (fun _ hx => S.rules.S3 hx) x

namespace Base.Central
lemma comm (hz : S.Central z) (ha : E a) : S.Comm a z :=
  (S.split_iff hz.1 ha).mp (hz.2 a).symm

lemma co (hz : S.Central z) : S.Central (U-z) := by
  refine ⟨S.co hz.1,fun x => ?_⟩
  rw [sub_sub_cancel,add_comm,hz.2]

lemma commute (hz : S.Central z) (ha : E a) (x : V) :
    S.L z (S.L a x) = S.L a (S.L z x) := by
  have h := hz.comm ha
  rw [S.comp hz.1.1 ha (Eq.symm h),S.comp ha hz.1.1 h,show S.L a z = _ from h]

lemma down (hz : S.Central z) (hx : 0 ≤ x) : S.L z x ≤ x :=
  (le_add_of_nonneg_right (S.pos hz.co.1.1 hx)).trans_eq (hz.2 _)

lemma test (hz : S.Central z) (i : S.L z x ≤ S.L z y)
    (j : S.L (U-z) x ≤ S.L (U-z) y) : x ≤ y :=
  by simpa only [hz.2] using add_le_add i j

lemma cut (hz : S.Central z) (hp : S.Sharp p) : S.Sharp (S.L z p) := by
  refine ⟨S.EL hz.1.1 hp.1,?_⟩
  have k := S.comp hz.1.1 hp.1 (Eq.symm (hz.comm hp.1)) (S.L z p)
  rw [← k,(S.fixes hp (S.EL hz.1.1 hp.1) (hz.down hp.1.1)).1]
  exact (S.fixes hz.1 (S.EL hz.1.1 hp.1) (S.left hz.1.1 hp.1)).1

lemma meet (hz : S.Central z) (hw : S.Central w) : S.Central (S.L z w) := by
  have k := hz.cut hw.1
  refine ⟨k,fun x => ?_⟩
  refine Base.extE (A := S.L _ + S.L _) (B := LinearMap.id) (fun v hv => ?_) x
  have i := S.rules.commuteMul hv hz.1.1 hw.1.1 (hz.comm hv) (hw.comm hv) (Eq.symm (hz.comm hw.1.1))
  exact ((S.split_iff k hv).mpr i).symm

lemma one (S : Base V) : S.Central U := by
  refine ⟨S.compression_base.one,fun x => ?_⟩
  refine Base.extE (A := S.L _ + S.L _) (B := LinearMap.id) (fun v hv => ?_) x
  have i : S.Comm v U := (S.unit hv).trans (S.idU v).symm
  exact ((S.split_iff S.compression_base.one hv).mpr i).symm

lemma zero (S : Base V) : S.Central (0:V) := by simpa using (one S).co

lemma distrib (hz : S.Central z) (hw : S.Central w) (x : V) :
    S.L (S.L z w) x + S.L (S.L z (U-w)) x = S.L z x := by
  rw [← S.comp hz.1.1 hw.1.1 (Eq.symm (hz.comm hw.1.1)),
    ← S.comp hz.1.1 hw.co.1.1 (Eq.symm (hz.comm hw.co.1.1)),← map_add,hw.2]

lemma glb (hz : S.Central z) (hw : S.Central w) (ha : S.Sharp a) :
    a ≤ S.L z w ↔ a ≤ z ∧ a ≤ w := by
  refine ⟨fun h => ⟨h.trans (S.left hz.1.1 hw.1.1),h.trans (hz.down hw.1.1.1)⟩,fun h => ?_⟩
  exact (S.fixes hz.1 ha.1 h.1).1.symm.trans_le (S.mono hz.1.1 h.2)
end Base.Central

lemma Base.Selected.co (hp : S.Selected p) : S.Selected (U-p) :=
  ⟨S.co hp.1,hp.2.2,by rw [sub_sub_cancel]; exact hp.2.1⟩

lemma Base.Selected.full (hp : S.Selected p) (hz : S.Central z) (hn : z ≠ 0) :
    S.L z p ≠ 0 := by
  intro h
  obtain ⟨w,_,i⟩ := hp.2.1 _ (Central.zero S).1 hp.1.1.1
  have k : S.L 0 p = 0 := by
    simpa using S.orth (Central.zero S).1 hp.1.1 (by simpa using hp.1.1.2)
  exact hn ((i _ ⟨hz,h⟩).trans (i _ ⟨Central.zero S,k⟩).symm)

structure Point (S : Base V) where
  u : Ultrafilter V
  good : ∀ᶠ z in (u : Filter V), S.Central z ∧ z ≠ 0
  decide : ∀ w, S.Central w → ∀ᶠ z in (u : Filter V), z ≤ w ∨ z ≤ U-w

namespace Point
variable (K : Point S)
def near (z : V) := S.Central z ∧ ∀ᶠ w in (K.u : Filter V), w ≤ z
lemma top : K.near U := ⟨Central.one S,K.good.mono fun _ h => h.1.1.1.2⟩
lemma inf (i : K.near z) (j : K.near w) : K.near (S.L z w) := by
  refine ⟨i.1.meet j.1,?_⟩
  filter_upwards [K.good,i.2,j.2] with v h l r
  exact (i.1.glb j.1 h.1.1).mpr ⟨l,r⟩
lemma nz (i : K.near z) : z ≠ 0 := by
  obtain ⟨v,⟨h,n⟩,l⟩ := (K.good.and i.2).exists
  exact fun e => n (le_antisymm (l.trans_eq e) h.1.1.1)
def F : Filter V where
  sets := {s | ∃ z, K.near z ∧ ∀ w, K.near w → w ≤ z → w ∈ s}
  univ_sets := ⟨_,K.top,fun _ _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨z,h,l⟩ i
    exact ⟨_,h,fun w hw le => i (l _ hw le)⟩
  inter_sets := by
    rintro _ _ ⟨z,h,l⟩ ⟨w,j,r⟩
    refine ⟨_,K.inf h j,fun v hv k => ?_⟩
    obtain ⟨a,b⟩ := (h.1.glb j.1 hv.1.1).mp k
    exact ⟨l _ hv a,r _ hv b⟩
instance : K.F.NeBot := by
  constructor
  intro e
  have b : (∅ : Set V) ∈ K.F := by rw [e]; trivial
  revert b
  rintro ⟨z,h,i⟩
  exact i z h le_rfl
lemma nearby : ∀ᶠ z in K.F, K.near z := ⟨_,K.top,fun _ h _ => h⟩
lemma cuts : ∀ᶠ z in K.F, S.Central z ∧ z ≠ 0 :=
  K.nearby.mono fun _ h => ⟨h.1,K.nz h⟩
lemma below (hz : K.near z) : ∀ᶠ w in K.F, w ≤ z := ⟨_,hz,fun _ _ l => l⟩
lemma either (hz : S.Central z) : K.near z ∨ K.near (U-z) :=
  (Ultrafilter.eventually_or.mp (K.decide z hz)).imp (And.intro hz) (And.intro hz.co)

lemma exists_bad (bad : V → Prop) (start : bad U)
    (up : ∀ z w, S.Central z → S.Central w → z ≤ w → bad z → bad w)
    (step : ∀ z w, S.Central z → S.Central w → bad z →
      bad (S.L z w) ∨ bad (S.L z (U-w))) (nz : ¬ bad 0) :
    ∃ K : Point S, ∀ᶠ z in K.F, bad z := by
  classical
  have get (s : Finset V) : ∃ z, S.Central z ∧ bad z ∧
      ∀ w ∈ s, S.Central w → z ≤ w ∨ z ≤ U-w := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_,Central.one S,start,by simp⟩
    | @insert w s _ ih =>
      obtain ⟨z,hz,h,i⟩ := ih
      have m : ∃ y, S.Central y ∧ bad y ∧ y ≤ z ∧ (S.Central w → y ≤ w ∨ y ≤ U-w) := by
        by_cases a : S.Central w
        · rcases step _ _ hz a h with k|k
          · exact ⟨_,hz.meet a,k,S.left hz.1.1 a.1.1,fun _ => .inl (hz.down a.1.1.1)⟩
          · exact ⟨_,hz.meet a.co,k,S.left hz.1.1 a.co.1.1,fun _ => .inr (hz.down a.co.1.1.1)⟩
        exact ⟨_,hz,h,le_rfl,fun b => (a b).elim⟩
      obtain ⟨y,hy,b,l,r⟩ := m
      refine ⟨y,hy,b,fun v hv j => ?_⟩
      rcases Finset.mem_insert.mp hv with rfl|h'
      · exact r j
      exact (i v h' j).imp l.trans l.trans
  choose g hg hb hd using get
  let u := Ultrafilter.of (map g atTop)
  have ev {P : V → Prop} (h : ∀ᶠ i in atTop, P (g i)) : ∀ᶠ z in (u : Filter V), P z :=
    (eventually_map.mpr h).filter_mono (Ultrafilter.of_le _)
  let K : Point S := ⟨u,ev (.of_forall fun i => ⟨hg i,fun e => nz (e ▸ hb i)⟩),fun w hw =>
    ev ((eventually_ge_atTop ({w} : Finset V)).mono fun i hi => hd i w (hi (by simp)) hw)⟩
  refine ⟨K,K.nearby.mono fun z hz => ?_⟩
  obtain ⟨w,h,a,b⟩ := ((ev (.of_forall hg)).and ((ev (.of_forall hb)).and hz.2)).exists
  exact up _ _ h hz.1 b a
end Point
end InfiniteReduction
end
