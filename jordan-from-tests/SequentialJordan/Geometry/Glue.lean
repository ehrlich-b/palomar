/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import SequentialJordan.Geometry.Paste

/-!
# Norm symmetry for selected sharp effects

If every point had `Triples`, common parts could be subtracted again and again over the whole space, and
one infimum would give a contradiction. So some point has none, and `halfB` excludes the gap.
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

namespace Base
/-- An effect killed by a sharp lies under its complement. -/
lemma away (S : Base V) (hg : S.Sharp p) (ha : E a) (h : S.L p a = 0) : a ≤ U-p := by
  have k : S.L a p = 0 := S.rules.S4 hg.1 ha h
  have c : S.Comm a p := (show S.L a p = S.L p a from k.trans h.symm)
  have s := (S.split_iff hg ha).mpr c
  unfold Splits at s
  rw [h,zero_add] at s
  exact le_of_eq_of_le s (S.left (S.co hg).1 ha)
end Base

namespace Point

lemma inside (K : Point S) (hx : Inside x) : Inside (K.π x) := by
  obtain ⟨t,ht,l⟩ := hx
  refine ⟨t,ht,?_⟩
  have := K.mono l
  rwa [map_smul,K.unit] at this

/-- If every point has arbitrarily good triples, the common subtraction can be done
globally: one positive vector, interior remainders, and the bound at every point. -/
lemma gremove (H : Law S) (he : S.Selected e) (tr : ∀ K : Point S, Triples K.Q)
    (hx : Inside x) (hy : Inside y) (k : ∀ K : Point S, Cross (K.π x) (K.π y)) (hr : 0 < r) :
    ∃ w, 0 ≤ w ∧ Inside (x-w) ∧ Inside (y-w) ∧
      ∀ K : Point S, ¬ r • orderUnit K.Q ≤ K.π ((x-w)+(y-w)) := by
  let P (c : V) := ∃ w, 0 ≤ w ∧ S.L (U-c) w = 0 ∧ Inside (x-w) ∧ Inside (y-w) ∧
      ∀ J : Point S, J.near c → ¬ r • orderUnit J.Q ≤ J.π ((x-w)+(y-w))
  have main : P U := by
    refine compact (S := S) P ?_ ?_ ?_ ?_
    · exact ⟨0,le_rfl,map_zero _,by simpa using hx,by simpa using hy,
        fun J h => (J.nz h rfl).elim⟩
    · rintro z c hz hc l ⟨w,w0,-,i1,i2,n⟩
      have lw : S.L z w ≤ w := hz.down w0
      refine ⟨S.L z w,S.pos hz.1.1 w0,?_,i1.up (sub_le_sub_left lw x),
        i2.up (sub_le_sub_left lw y),?_⟩
      · have k1 := hz.2 (S.L z w)
        rw [S.nest hz.1 hz.1 le_rfl] at k1
        exact add_eq_left.mp k1
      · intro J h
        have := n J (J.wider h hc l)
        simpa only [map_add,map_sub,J.trim h] using this
    · rintro z c hz hc ⟨w1,a0,as,a1,a2,an⟩ ⟨w2,b0,bs,b1,b2,bn⟩
      have m1 := hz.meet hc
      have m2 := hz.meet hc.co
      have zc : S.L z c ≤ c := hz.down hc.1.1.1
      have zc' : S.L z (U-c) ≤ U-c := hz.down hc.co.1.1.1
      have k1 : S.L (U-c) w1 = 0 := by
        rw [← S.nest m1.co.1 hc.co.1 (sub_le_sub_left zc U),as,map_zero]
      have k2 : S.L c w2 = 0 := by
        rw [← S.nest m2.co.1 hc.1 (le_sub_comm.mp zc'),bs,map_zero]
      have s1 : S.L (U-z) w1 = 0 := by
        rw [← S.nest m1.co.1 hz.co.1 (sub_le_sub_left (S.left hz.1.1 hc.1.1) U),as,map_zero]
      have s2 : S.L (U-z) w2 = 0 := by
        rw [← S.nest m2.co.1 hz.co.1 (sub_le_sub_left (S.left hz.1.1 hc.co.1.1) U),bs,map_zero]
      have ex : ∀ v : V, v-(w1+w2) = S.L c (v-w1) + S.L (U-c) (v-w2) := by
        intro v
        have h := hc.2 (v-(w1+w2))
        rw [← h]
        simp only [map_sub,map_add,k1,k2,add_zero,zero_add]
      refine ⟨w1+w2,add_nonneg a0 b0,by rw [map_add,s1,s2,add_zero],?_,?_,?_⟩
      · rw [ex x]; exact hc.paste a1 b1
      · rw [ex y]; exact hc.paste a2 b2
      · intro J h
        rcases J.either hc with j|j
        · have nb := J.inf h j
          have z2 : S.L (S.L z c) w2 = 0 := by
            rw [← S.nest m2.co.1 m1.1 (zc.trans (le_sub_comm.mp zc')),bs,map_zero]
          have e2 : J.π w2 = 0 := by
            have q := m1.2 w2
            rw [z2,zero_add] at q
            rw [← q]; exact J.part nb w2
          have := an J nb
          simpa only [map_add,map_sub,e2,add_zero] using this
        · have nb := J.inf h j
          have z1 : S.L (S.L z (U-c)) w1 = 0 := by
            rw [← S.nest m1.co.1 m2.1 (zc'.trans (sub_le_sub_left zc U)),as,map_zero]
          have e1 : J.π w1 = 0 := by
            have q := m2.2 w1
            rw [z1,zero_add] at q
            rw [← q]; exact J.part nb w1
          have := bn J nb
          simpa only [map_add,map_sub,e1,zero_add] using this
    · intro K
      have G := K.geometry H he
      obtain ⟨ζ,ζ0,⟨t1,ht1,l1⟩,⟨t2,ht2,l2⟩,nn⟩ :=
        G.remove (tr K) (K.inside hx) (K.inside hy) (k K) hr
      obtain ⟨δ,δ0,d1,d2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < t1 ∧ δ < t2 :=
        ⟨min t1 t2/2,half_pos (lt_min ht1 ht2),
          (half_lt_self (lt_min ht1 ht2)).trans_le (min_le_left _ _),
          (half_lt_self (lt_min ht1 ht2)).trans_le (min_le_right _ _)⟩
      have u0 : (0 : K.Q) ≤ δ • orderUnit K.Q :=
        smul_nonneg δ0.le OrderUnitSpace.ousUnit_nonneg
      obtain ⟨w0,hw0⟩ := K.onto (ζ + δ • orderUnit K.Q)
      have iw : Inside (K.π w0) := by
        rw [hw0]; exact ⟨δ,δ0,le_add_of_nonneg_left ζ0⟩
      have ix : Inside (K.π (x-w0)) := by
        rw [map_sub,hw0,← sub_sub]
        refine ⟨t1-δ,sub_pos.mpr d1,?_⟩
        rw [sub_smul]; exact sub_le_sub_right l1 _
      have iy : Inside (K.π (y-w0)) := by
        rw [map_sub,hw0,← sub_sub]
        refine ⟨t2-δ,sub_pos.mpr d2,?_⟩
        rw [sub_smul]; exact sub_le_sub_right l2 _
      have ng : ¬ 0 ≤ K.π ((x-w0)+(y-w0)-r • U) := by
        intro h
        apply nn
        rw [map_sub,map_smul,K.unit,sub_nonneg] at h
        refine h.trans ?_
        rw [map_add,map_sub,map_sub,hw0]
        exact add_le_add (sub_le_sub_left (le_add_of_nonneg_right u0) _)
          (sub_le_sub_left (le_add_of_nonneg_right u0) _)
      filter_upwards [K.nearby,K.cuts,K.localInside iw,K.localSub hx ix,K.localSub hy iy,
        K.openNeg H he ng] with z hz hc ⟨t,ht,lz⟩ jx jy jn
      refine ⟨S.L z w0,(smul_nonneg ht.le hc.1.1.1.1).trans lz,?_,jx,jy,?_⟩
      · have k1 := hc.1.2 (S.L z w0)
        rw [S.nest hc.1.1 hc.1.1 le_rfl] at k1
        exact add_eq_left.mp k1
      · intro J h l
        apply jn J h
        rw [map_sub,map_smul,J.unit,sub_nonneg]
        simpa only [map_add,map_sub,J.trim h] using l
  obtain ⟨w,w0,-,i1,i2,n⟩ := main
  exact ⟨w,w0,i1,i2,fun K => n K K.top⟩

/-- Some point has no arbitrarily good triples. Otherwise subtract globally, take one
infimum in the ambient space, and read the contradiction off a single thin corner. -/
lemma noTriples (H : Law S) (he : S.Selected e) : ∃ K : Point S, ¬ Triples K.Q := by
  by_contra hall
  push Not at hall
  have e0 : 0 ≤ e := he.1.1.1
  have e1 : 0 ≤ U-e := (S.co he.1).1.1
  have enz : e ≠ 0 := fun h => he.full (Base.Central.one S) H.nz (by rw [h,map_zero])
  obtain ⟨d0,hd0⟩ : ∃ d0 : V, d0 = e-(1/2:ℝ) • U := ⟨_,rfl⟩
  have cross : ∀ (y : V) (K : Point S), Cross (K.π (y+d0)) (K.π y) := by
    intro y K
    have ed := K.edge he
    have D : K.π (y+d0) - K.π y = K.π e - (1/2:ℝ) • orderUnit K.Q := by
      rw [← map_sub,add_sub_cancel_left,hd0,map_sub,map_smul,K.unit]
    constructor
    · intro l
      have l' := sub_nonpos.mpr l
      rw [D,sub_nonpos] at l'
      have := K.model.norm_le ed.eff.1 (by norm_num) l'
      rw [ed.norm] at this
      norm_num at this
    · intro l
      have l' := sub_nonneg.mpr l
      rw [D,sub_nonneg] at l'
      have q : orderUnit K.Q - K.π e ≤ (1/2:ℝ) • orderUnit K.Q := by
        have := sub_le_sub_left l' (orderUnit K.Q)
        rwa [show orderUnit K.Q - (1/2:ℝ) • orderUnit K.Q = (1/2:ℝ) • orderUnit K.Q by
          module] at this
      have := K.model.norm_le ed.co.eff.1 (by norm_num) q
      rw [ed.opp] at this
      norm_num at this
  have step : ∀ (n : ℕ) (y : {y : V // Inside y ∧ Inside (y+d0)}),
      ∃ y' : {y : V // Inside y ∧ Inside (y+d0)}, y'.1 ≤ y.1 ∧
        ∀ K : Point S, ¬ ((n:ℝ)+1)⁻¹ • orderUnit K.Q ≤ K.π ((y'.1+d0)+y'.1) := by
    intro n y
    obtain ⟨w,w0,i1,i2,nn⟩ := gremove H he hall y.2.2 y.2.1 (fun K => cross y.1 K)
      (r := ((n:ℝ)+1)⁻¹) (by positivity)
    have ee : y.1-w+d0 = y.1+d0-w := by abel
    refine ⟨⟨y.1-w,i2,by rw [ee]; exact i1⟩,sub_le_self _ w0,fun K => ?_⟩
    show ¬ ((n:ℝ)+1)⁻¹ • orderUnit K.Q ≤ K.π ((y.1-w+d0)+(y.1-w))
    rw [ee]; exact nn K
  choose g g1 g2 using step
  have i0 : Inside (U-(1/2:ℝ) • e) := ⟨1/2,by norm_num,by
    rw [← sub_nonneg,show U-(1/2:ℝ) • e-(1/2:ℝ) • U = (1/2:ℝ) • (U-e) by module]
    exact smul_nonneg (by norm_num) e1⟩
  have i0' : Inside (U-(1/2:ℝ) • e+d0) := ⟨1/2,by norm_num,by
    rw [hd0,← sub_nonneg,
      show U-(1/2:ℝ) • e+(e-(1/2:ℝ) • U)-(1/2:ℝ) • U = (1/2:ℝ) • e by module]
    exact smul_nonneg (by norm_num) e0⟩
  obtain ⟨seq,hs0,hs⟩ : ∃ seq : ℕ → {y : V // Inside y ∧ Inside (y+d0)},
      (seq 0).1 = U-(1/2:ℝ) • e ∧ ∀ n, seq (n+1) = g n (seq n) :=
    ⟨fun n => Nat.rec ⟨_,i0,i0'⟩ (fun n y => g n y) n,rfl,fun _ => rfl⟩
  have dec : ∀ n, (seq (n+1)).1 ≤ (seq n).1 := fun n => by rw [hs n]; exact g1 n (seq n)
  have pos : ∀ n, 0 ≤ (seq n).1 := fun n => (seq n).2.1.pos
  have top : ∀ n, (seq n).1 ≤ U-(1/2:ℝ) • e := by
    intro n
    induction n with
    | zero => exact hs0.le
    | succ n ih => exact (dec n).trans ih
  obtain ⟨ys,lb,glb⟩ : ∃ ys : V, (∀ n, ys ≤ (seq n).1) ∧
      ∀ l : V, (∀ n, l ≤ (seq n).1) → l ≤ ys := by
    obtain ⟨X,hX⟩ := S.sigma_complete H.sc (fun n => -(seq n).1)
      (monotone_nat_of_le_succ fun n => neg_le_neg (dec n))
      ⟨0,by rintro _ ⟨n,rfl⟩; exact neg_nonpos.mpr (pos n)⟩
    refine ⟨-X,fun n => neg_le.mp (hX.1 (Set.mem_range_self n)),fun l h => ?_⟩
    exact le_neg.mp (hX.2 (by rintro _ ⟨n,rfl⟩; exact neg_le_neg (h n)))
  have y0' : 0 ≤ ys := glb 0 pos
  have x0' : 0 ≤ ys+d0 := by
    have h := glb (-d0) fun n => by
      rw [← sub_nonneg,sub_neg_eq_add]; exact (seq n).2.2.pos
    rwa [← sub_nonneg,sub_neg_eq_add] at h
  have uy : ys ≤ U := (lb 0).trans ((top 0).trans (sub_le_self U (smul_nonneg (by norm_num) e0)))
  have ux : ys+d0 ≤ U := by
    have := add_le_add ((lb 0).trans (top 0)) (le_refl d0)
    refine this.trans ?_
    rw [hd0,show U-(1/2:ℝ) • e+(e-(1/2:ℝ) • U) = U-(1/2:ℝ) • (U-e) by module]
    exact sub_le_self U (smul_nonneg (by norm_num) e1)
  have s0 : 0 ≤ ys+d0+ys := add_nonneg x0' y0'
  have small : ∀ (K : Point S) (n : ℕ),
      ¬ ((n:ℝ)+1)⁻¹ • orderUnit K.Q ≤ K.π (ys+d0+ys) := by
    intro K n l
    refine g2 n (seq n) K (l.trans (K.mono ?_))
    rw [← hs n]
    exact add_le_add (add_le_add (lb (n+1)) (le_refl d0)) (lb (n+1))
  obtain ⟨d,hd,sp,lo,hi⟩ := Point.level (S := S) H (ys+d0+ys) (1/4)
  have hd' := S.co hd
  have Ld0 : 0 ≤ S.L (U-d) (ys+d0+ys) := S.pos hd'.1 s0
  have Lds : S.L d (ys+d0+ys) ≤ ys+d0+ys := (le_add_of_nonneg_right Ld0).trans_eq sp.symm
  have notunit : ∀ K : Point S, K.π d ≠ K.π U := by
    intro K h
    apply small K 3
    have := K.mono (lo.trans Lds)
    rw [map_smul,h,K.unit] at this
    convert this using 2
    norm_num
  have dnz : d ≠ 0 := by
    intro h
    rw [h,sub_zero,S.idU] at hi
    have a1 : d0 ≤ ys+d0+ys := by
      have := add_le_add (add_le_add y0' (le_refl d0)) y0'
      rwa [zero_add,add_zero] at this
    have a2 : e ≤ (3/4:ℝ) • U := by
      have := a1.trans hi
      rw [hd0,sub_le_iff_le_add,← add_smul] at this
      convert this using 2
      norm_num
    have := S.norm_le e0 (by norm_num) a2
    rw [S.nsharp he.1 enz] at this
    norm_num at this
  obtain ⟨K,hKd⟩ : ∃ K : Point S, K.π d ≠ 0 := by
    by_contra hK
    push Not at hK
    exact dnz (le_antisymm (detect (S := S) fun K => by rw [hK K,map_zero]) hd.1.1)
  obtain ⟨z,⟨hzn,-⟩,hzp⟩ := ((K.nearby.and K.cuts).and (K.persists H he hd hKd)).exists
  have hz := hzn.1
  have claim : ∀ J : Point S, J.π (S.L z (S.L (U-d) (ys+d0+ys))) = 0 := by
    intro J
    rcases J.either hz with j|j
    · rw [J.trim j]
      have a1 := hzp J j
      have a2 := notunit J
      have n1 : J.π (U-d) ≠ 0 := by
        rw [map_sub]; exact sub_ne_zero.mpr (Ne.symm a2)
      have n2 : J.π (U-d) ≠ J.π U := by
        rw [map_sub]; intro h; exact a1 (sub_eq_self.mp h)
      obtain ⟨f,hf,-,ff⟩ := J.state H he hd' n1 n2
      rw [ff]
      rcases (hf.pos (J.pos s0)).eq_or_lt with h0|hpos
      · rw [← h0,zero_smul]
      · exfalso
        have c0 : 0 < min (1/4:ℝ) (f (J.π (ys+d0+ys))) := lt_min (by norm_num) hpos
        obtain ⟨n,hn⟩ := exists_nat_gt (min (1/4:ℝ) (f (J.π (ys+d0+ys))))⁻¹
        have rn : ((n:ℝ)+1)⁻¹ ≤ min (1/4:ℝ) (f (J.π (ys+d0+ys))) :=
          inv_le_of_inv_le₀ c0 (hn.le.trans (by linarith))
        apply small J n
        have e1 : J.π (ys+d0+ys) =
            J.π (S.L d (ys+d0+ys)) + f (J.π (ys+d0+ys)) • J.π (U-d) := by
          rw [← ff,← map_add,← sp]
        have l1 : (1/4:ℝ) • J.π d ≤ J.π (S.L d (ys+d0+ys)) := by
          simpa only [map_smul] using J.mono lo
        have u : orderUnit J.Q = J.π d + J.π (U-d) := by
          rw [← map_add,add_sub_cancel,J.unit]
        refine le_of_le_of_eq ?_ e1.symm
        rw [u,smul_add]
        exact add_le_add
          ((smul_smaller (J.pos hd.1.1) (rn.trans (min_le_left _ _))).trans l1)
          (smul_smaller (J.pos hd'.1.1) (rn.trans (min_le_right _ _)))
    · have := J.part j (S.L (U-d) (ys+d0+ys))
      rwa [sub_sub_cancel] at this
  have Z : S.L z (S.L (U-d) (ys+d0+ys)) = 0 :=
    le_antisymm (detect (S := S) fun J => by rw [claim J,map_zero]) (S.pos hz.1.1 Ld0)
  have hg : S.Sharp (S.L z (U-d)) := hz.cut hd'
  have gs : S.L (S.L z (U-d)) (ys+d0+ys) = 0 :=
    (S.comp hz.1.1 hd'.1 (Eq.symm (hz.comm hd'.1)) _).symm.trans Z
  have kill : ∀ a : V, 0 ≤ a → a ≤ ys+d0+ys → a ≤ U → a ≤ U-S.L z (U-d) := by
    intro a a0 as au
    exact S.away hg ⟨a0,au⟩ (le_antisymm ((S.mono hg.1 as).trans_eq gs) (S.pos hg.1 a0))
  have hb := S.co hg
  have n3 : K.π (U-S.L z (U-d)) ≠ 0 := by
    rw [map_sub,K.trim hzn,map_sub,sub_sub_cancel]; exact hKd
  have n4 : K.π (U-S.L z (U-d)) ≠ K.π U := by
    rw [map_sub,K.trim hzn,map_sub,sub_sub_cancel]; exact notunit K
  have thin := K.properThin H he hb n3 n4
  have c1 := K.corner H hb thin ⟨x0',ux⟩ (kill _ x0' (le_add_of_nonneg_right y0') ux)
  have c2 := K.corner H hb thin ⟨y0',uy⟩ (kill _ y0' (le_add_of_nonneg_left x0') uy)
  have cr := cross ys K
  rw [c1,c2] at cr
  rcases le_total ‖K.π (ys+d0)‖ ‖K.π ys‖ with h|h
  · exact cr.1 (smul_smaller (K.pos hb.1.1) h)
  · exact cr.2 (smul_smaller (K.pos hb.1.1) h)

end Point

/-- Selected sharp effects have no gap. -/
theorem halfB : ∀ (W : Type uOct) [OrderUnitSpace W] (T : Setting W),
    orderUnit W ≠ 0 → T.NoGap := by
  intro W _ T nz e f a l he hf i j
  have H : Law T.toBase := ⟨T.SC,T.CC,nz⟩
  obtain ⟨K,nt⟩ := Point.noTriples H he
  exact K.noGapAt H nt e f a l he hf i j

end InfiniteReduction
end
