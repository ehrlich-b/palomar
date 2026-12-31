/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import SequentialJordan.Geometry.Transitive

/-!
# Maps on the quotient

Positive maps and automorphisms that respect central cuts descend to the quotient at a point.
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
namespace Point
variable (K : Point S)
lemma zeroSharp (hp : S.Sharp p) (h : K.π p = 0) : ∀ᶠ z in K.F, S.L z p = 0 := by
  filter_upwards [K.cuts,K.almost p (by rw [h,norm_zero]; exact zero_lt_one)] with z hz i
  exact by_contra fun n => i.ne (S.nsharp (hz.1.cut hp) n)
lemma sharpDiff (hp : S.Sharp p) (hq : S.Sharp q) (h : q ≤ p) : S.Sharp (p-q) := by
  have k := S.co (S.sharpSum (S.co hp) hq (by rw [sub_add_eq_add_sub]; exact sub_le_iff_le_add.mpr (add_le_add le_rfl h)))
  rwa [show U-(U-p+q)=p-q by abel] at k
lemma eqSharp (hp : S.Sharp p) (hq : S.Sharp q) (h : q ≤ p) (i : K.π p = K.π q) :
    ∀ᶠ z in K.F, S.L z p = S.L z q := by
  filter_upwards [K.zeroSharp (sharpDiff hp hq h) (by rw [map_sub,i,sub_self])] with z hz
  rwa [map_sub,sub_eq_zero] at hz

lemma liftMap (A : V →ₗ[ℝ] V) (ha : Monotone A)
    (c : ∀ z, S.Central z → ∀ x, S.L z (A x) = A (S.L z x)) :
    ∃ D : K.Q →ₗ[ℝ] K.Q, Monotone D ∧ ∀ x, D (K.π x) = K.π (A x) := by
  have pa {v} (h : 0 ≤ v) : 0 ≤ A v := by simpa only [map_zero] using ha h
  have n (x : V) : ‖A x‖ ≤ ‖x‖ * ‖A U‖ := by
    obtain ⟨l,r⟩ := (S.order_norm x _ (norm_nonneg _)).mp le_rfl
    have u := ha l
    have v := ha r
    rw [map_neg,map_smul] at u
    rw [map_smul] at v
    have m := smul_le_smul_of_nonneg_left (S.le_norm (A U)) (norm_nonneg x)
    rw [smul_smul] at m
    exact (S.order_norm _ _ (by positivity)).mpr ⟨(neg_le_neg m).trans u,v.trans m⟩
  have ker : K.nullSpace ≤ LinearMap.ker (K.π.comp A) := by
    intro x hx
    change K.π (A x) = 0
    rw [K.vanish,K.small]
    intro ε he
    obtain ⟨t,ht,l⟩ := tiny (C := ‖A U‖) he
    filter_upwards [K.cuts,(K.small _).mp hx t ht] with z hz i
    rw [c z hz.1]
    exact (n _).trans_lt ((mul_le_mul_of_nonneg_right i.le (norm_nonneg _)).trans_lt l)
  let D := K.nullSpace.liftQ (K.π.comp A) ker
  have m (x) : D (K.π x) = K.π (A x) := rfl
  refine ⟨D,?_,m⟩
  intro x y h
  change K.rel x y at h
  intro ε he
  obtain ⟨t,ht,l⟩ := tiny (C := ‖A U‖) he
  obtain ⟨v,hv,i⟩ := h t ht
  have k := (smul_le_smul_of_nonneg_left (S.le_norm (A U)) ht.le).trans
    ((mul_smul t ‖A U‖ U).symm.trans_le (smul_smaller OrderUnitSpace.ousUnit_nonneg l.le))
  refine ⟨_,add_nonneg (pa hv) (sub_nonneg.mpr k),?_⟩
  rw [map_add,map_sub,map_smul,map_smul,← m,← m,i,map_add,map_sub,map_smul]
  abel

lemma downIso (G : Auto S) : ∃ D : Iso K.Q, ∀ x, D.f (K.π x) = K.π (G.f x) := by
  obtain ⟨A,a,i⟩ := K.liftMap _ G.mono G.central
  obtain ⟨B,b,j⟩ := K.liftMap G.g G.back G.inv.central
  refine ⟨⟨A,B,?_,?_,a,b⟩,i⟩
  · intro v
    obtain ⟨x,rfl⟩ := K.onto v
    rw [j,i,G.fg]
  intro v
  obtain ⟨x,rfl⟩ := K.onto v
  rw [i,j,G.gf]
end Point

def Dom (x y : V) := ∃ t : ℝ, 0 < t ∧ x ≤ t • y
infix:50 " ≼ᵈ " => Dom

lemma Dom.trans (h : x ≼ᵈ y) (k : y ≼ᵈ z) : x ≼ᵈ z := by
  obtain ⟨t,ht,l⟩ := h
  obtain ⟨s,hs,r⟩ := k
  exact ⟨_,mul_pos ht hs,l.trans ((smul_le_smul_of_nonneg_left r ht.le).trans_eq (mul_smul _ _ _).symm)⟩
lemma Dom.map {A : V →ₗ[ℝ] V} (h : x ≼ᵈ y) (a : Monotone A) : A x ≼ᵈ A y := by
  obtain ⟨t,ht,l⟩ := h
  exact ⟨_,ht,by simpa only [map_smul] using a l⟩
lemma dom (l : x ≤ y) : x ≼ᵈ y := ⟨1,one_pos,by rwa [one_smul]⟩
lemma Dom.absorb (h : x ≼ᵈ p) (hp : S.Sharp p) (he : E x) : x ≤ p := by
  obtain ⟨t,ht,l⟩ := h
  exact (S.face hp he ⟨t,ht.le,l⟩).2.2
lemma Dom.zero (h : x ≼ᵈ y) (hx : 0 ≤ x) (hy : y = 0) : x = 0 := by
  obtain ⟨t,_,l⟩ := h
  exact le_antisymm (by simpa only [hy,smul_zero] using l) hx
lemma Dom.inv (h : s • x ≤ y) (hs : 0 < s) : x ≼ᵈ y :=
  ⟨_,inv_pos.mpr hs,by simpa only [inv_smul_smul₀ hs.ne'] using smul_le_smul_of_nonneg_left h (inv_pos.mpr hs).le⟩

lemma Law.image (H : Law S) (G : Auto S) (hp : S.Sharp p) :
    ∃ d, S.Sharp d ∧ G.f p ≼ᵈ d ∧ d ≼ᵈ G.f p := by
  obtain ⟨a,ha,i⟩ := unitIn.dominates (G.f U)
  obtain ⟨b,hb,j⟩ := unitIn.dominates (G.g U)
  let v := a • G.f p
  have he : E v := ⟨smul_nonneg ha.le (G.pos hp.1.1),
    (smul_le_smul_of_nonneg_left (G.mono hp.1.2) ha.le).trans i⟩
  obtain ⟨t,ht,l⟩ := exists_between (lt_min (mul_pos ha hb) zero_lt_one)
  obtain ⟨u,r⟩ := lt_min_iff.mp l
  obtain ⟨d,hd,_,lo,hi,c⟩ := H.band he S.compression_base.one he.2 ht r.le
  have eq := ((S.split_iff hd he).mpr c)
  unfold Splits at eq
  have low := lo.trans ((le_add_of_nonneg_right (S.pos (S.co hd).1 he.1)).trans_eq eq.symm)
  have k : v ≼ᵈ G.f p := ⟨a,ha,le_rfl⟩
  refine ⟨d,hd,?_,(Dom.inv low ht).trans k⟩
  have q := S.EL (S.co hd).1 he
  have m : S.L (U-d) v ≤ v := (le_add_of_nonneg_left (S.pos hd.1 he.1)).trans_eq eq.symm
  have z := ((dom m).trans k).map G.back
  rw [G.gf] at z
  have bnd := G.back (hi.trans (smul_le_smul_of_nonneg_left (S.co hd).1.2 ht.le))
  rw [map_smul G.g t] at bnd
  have res := (smul_le_smul_of_nonneg_left bnd hb.le).trans
    ((smul_comm b t _).trans_le (smul_le_smul_of_nonneg_left j ht.le))
  let y := b • G.g (S.L (U-d) v)
  have yp : 0 ≤ y := smul_nonneg hb.le (G.inv.pos q.1)
  have yz : y ≼ᵈ p := (show y ≼ᵈ G.g (S.L (U-d) v) from ⟨_,hb,le_rfl⟩).trans z
  have bound := S.mono hp.1 (show y ≤ t • U from res)
  rw [(S.fixes hp ⟨yp,res.trans (OrderUnitSpace.isEffect_smul_unit ht.le r.le).2⟩
    (yz.absorb hp ⟨yp,res.trans (OrderUnitSpace.isEffect_smul_unit ht.le r.le).2⟩)).1,
    map_smul,S.unit hp.1] at bound
  have g := G.mono bound
  unfold y at g
  rw [map_smul G.f b,G.fg,map_smul G.f t] at g
  have h := S.mono (S.co hd).1 (smul_le_smul_of_nonneg_left g ha.le)
  rw [smul_comm a t,map_smul (S.L (U-d)) a,map_smul (S.L (U-d)) b,S.nest (S.co hd) (S.co hd) le_rfl,map_smul (S.L (U-d)) t] at h
  have zero : S.L (U-d) v = 0 := by
    by_contra n
    exact u.not_ge ((scalar_le q.1 n).mp (by rw [mul_smul]; exact h))
  rw [zero,add_zero] at eq
  exact Dom.inv (show a • G.f p ≤ d from eq.trans_le (S.left hd.1 he)) ha
end InfiniteReduction
end
