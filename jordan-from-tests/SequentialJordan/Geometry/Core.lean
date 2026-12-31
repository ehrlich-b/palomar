/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Mathlib.Tactic.Module
public import SequentialJordan.Product.SharpComplement

/-!
# Tools for the second half of norm symmetry

Cuts, dilations and order automorphisms of a setting. The definitions at the top repeat those of
`SequentialJordan.Product.Setting` in the namespace `InfiniteReduction`.
-/

@[expose] public section

universe uOct
namespace Support
variable {V : Type*} [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V]

def E (u x : V) : Prop := 0 ≤ x ∧ x ≤ u

def SeqComplete (u : V) : Prop :=
  ∀ f : ℕ → V, (∀ n, E u (f n)) → (∀ n, f n ≤ f (n+1)) →
  ∃ s, E u s ∧ (∀ n, f n ≤ s) ∧ (∀ z, E u z → (∀ n, f n ≤ z) → s ≤ z)

structure Rules (u : V) (L : V → V → V) : Prop where
  closed : ∀ {a b}, E u a → E u b → E u (L a b)
  S1 : ∀ {a b c}, E u a → E u b → E u c → E u (b+c) → L a (b+c) = L a b + L a c
  S3 : ∀ {a}, E u a → L u a = a
  S4 : ∀ {a b}, E u a → E u b → L a b = 0 → L b a = 0
  S5 : ∀ {a b c}, E u a → E u b → E u c → L a b = L b a → L a (L b c) = L (L a b) c
  S6c : ∀ {a b}, E u a → E u b → L a b = L b a → L a (u-b) = L (u-b) a

variable {u a b x y : V} {L : V → V → V}

lemma compl (ha : E u a) : E u (u-a) :=
  ⟨sub_nonneg.mpr ha.2, sub_le_self _ ha.1⟩

lemma infs (sc : SeqComplete u) (f : ℕ → V) (hf : ∀ n, E u (f n))
    (hd : ∀ n, f (n+1) ≤ f n) :
    ∃ p, E u p ∧ (∀ n, p ≤ f n) ∧ (∀ z, E u z → (∀ n, z ≤ f n) → z ≤ p) := by
  obtain ⟨s,hs,hub,least⟩ := sc (fun n => u - f n) (fun n => compl (hf n))
    (fun n => sub_le_sub_left (hd n) u)
  refine ⟨u-s, compl hs, fun n => ?_, fun z hz h => ?_⟩
  · simpa only [sub_sub_cancel] using sub_le_sub_left (hub n) u
  · have k := least (u-z) (compl hz) (fun n => sub_le_sub_left (h n) u)
    simpa only [sub_sub_cancel] using sub_le_sub_left k u

namespace Rules
variable (R : Rules u L)
include R

lemma unit (ha : E u a) : L a u = a := by
  have hz : E u 0 := ⟨le_rfl, ha.1.trans ha.2⟩
  have h := R.S1 ha hz hz (by rwa [add_zero])
  rw [add_zero] at h
  have h0 : L a 0 = 0 := add_eq_left.mp h.symm
  simpa only [sub_zero, R.S3 ha] using R.S6c ha hz (h0.trans (R.S4 ha hz h0).symm)

lemma mono (ha : E u a) (hx : E u x) (hy : E u y) (h : x ≤ y) : L a x ≤ L a y := by
  have hd : E u (y-x) := ⟨sub_nonneg.mpr h, (sub_le_self _ hx.1).trans hy.2⟩
  have he := R.S1 ha hx hd (by rwa [add_sub_cancel])
  rw [add_sub_cancel] at he
  exact he.symm ▸ (le_add_of_nonneg_right (R.closed ha hd).1 : L a x ≤ L a x + L a (y-x))

lemma split (ha : E u a) (hb : E u b) : L a b + L a (u-b) = a := by
  have h := R.S1 ha hb (compl hb) (by rw [add_sub_cancel]; exact ⟨ha.1.trans ha.2, le_rfl⟩)
  rw [add_sub_cancel, R.unit ha] at h
  exact h.symm

lemma sharpCompl (ha : E u a) (h : L a a = a) : L (u-a) (u-a) = u-a := by
  have hs := R.split ha ha
  rw [h] at hs
  have k := R.split (compl ha) ha
  rw [R.S4 ha (compl ha) (add_eq_left.mp hs), zero_add] at k
  exact k

omit [IsOrderedAddMonoid V] in
lemma commuteMul (ha : E u a) (hb : E u b) (hx : E u x)
    (hab : L a b = L b a) (hax : L a x = L x a) (hbx : L b x = L x b) :
    L a (L b x) = L (L b x) a := by
  rw [R.S5 ha hb hx hab, hab, ← R.S5 hb ha hx hab.symm, hax, R.S5 hb hx ha hbx]

omit R in
def powers (op : V → V → V) (v : V) : ℕ → V
  | 0 => v
  | n+1 => op v (powers op v n)

omit [IsOrderedAddMonoid V] in
lemma powEff (hb : E u b) (n : ℕ) : E u (powers L b n) := by
  induction n with
  | zero => exact hb
  | succ n ih => exact R.closed hb ih

omit [IsOrderedAddMonoid V] in
lemma commutePow (ha : E u a) (hb : E u b) (h : L a b = L b a) (n : ℕ) :
    L a (powers L b n) = L (powers L b n) a := by
  suffices L a (powers L b n) = L (powers L b n) a ∧
      L b (powers L b n) = L (powers L b n) b from this.1
  induction n with
  | zero => exact ⟨h,rfl⟩
  | succ n ih =>
    exact ⟨R.commuteMul ha hb (R.powEff hb n) h ih.1 ih.2,
           R.commuteMul hb hb (R.powEff hb n) rfl ih.2 ih.2⟩

lemma dropEq (hb : E u b) (n : ℕ) :
    powers L b (n+1) + L (u-b) (powers L b n) = powers L b n := by
  have hc := (R.commutePow hb hb rfl n).symm
  have hs := R.split (R.powEff hb n) hb
  rw [R.S6c (R.powEff hb n) hb hc, hc] at hs
  exact hs

omit [IsOrderedAddMonoid V] in
lemma fixedPow (ha : E u a) (hb : E u b) (h : L a b = L b a) (hf : L a b = a)
    (n : ℕ) : L a (powers L b n) = a := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [powers, R.S5 ha hb (R.powEff hb n) h, hf, ih]

lemma sharpInf (hb : E u b) {p : V} (hp : E u p)
    (lower : ∀ n, p ≤ powers L b n)
    (greatest : ∀ z, E u z → (∀ n, z ≤ powers L b n) → z ≤ p) : L p p = p := by
  have hpw := R.powEff hb
  have vanish (d : V) (h0 : 0 ≤ d) (hle : ∀ n, p+d ≤ powers L b n) : d = 0 := by
    have he : E u (p+d) := ⟨add_nonneg hp.1 h0, (hle 0).trans hb.2⟩
    exact le_antisymm (le_of_add_le_add_left ((greatest _ he hle).trans_eq (add_zero p).symm)) h0
  have hz : L (u-b) p = 0 := by
    apply vanish _ (R.closed (compl hb) hp).1
    intro n
    exact (add_le_add (lower (n+1)) (R.mono (compl hb) hp (hpw n) (lower n))).trans_eq
      (R.dropEq hb n)
  have hr := R.S4 (compl hb) hp hz
  have hc := R.S6c hp (compl hb) (hr.trans hz.symm)
  rw [sub_sub_cancel] at hc
  have hf := R.split hp hb
  rw [hr, add_zero] at hf
  have hk : L (u-p) p = 0 := by
    apply vanish _ (R.closed (compl hp) hp).1
    intro n
    have hcp := (R.commutePow hp hb hc n).symm
    have hs := R.split (hpw n) hp
    rw [R.S6c (hpw n) hp hcp, hcp, R.fixedPow hp hb hc hf n] at hs
    exact (add_le_add le_rfl (R.mono (compl hp) hp (hpw n) (lower n))).trans_eq hs
  have hs := R.split hp hp
  rw [R.S4 (compl hp) hp hk, add_zero] at hs
  exact hs
end Rules
end Support

noncomputable section
open Filter Topology Sequential Sequential.Reconstruction
namespace InfiniteReduction

variable {V : Type uOct} [OrderUnitSpace V]
local notation "U" => orderUnit V
local notation "E" => orderEffect
local instance ordered : IsOrderedAddMonoid V where
  add_le_add_left a b h c := by
    rw [add_comm a, add_comm b]
    exact OrderUnitSpace.add_le_add_left _ _ h _
local instance scaled : PosSMulMono ℝ V where
  smul_le_smul_of_nonneg_left _ h _ _ k := OrderUnitSpace.smul_nonneg_mono _ h k

/- The ambient class supplies the real normed space, partial order (hence
   pointedness), order compatibility, positive unit and order bounds.
   FiveProduct supplies only sp, closed, S1, S3, S4, S5, S6_compl and S6_sum. -/
structure Base (V : Type uOct) [OrderUnitSpace V] extends FiveProduct V where
  complete : CompleteSpace V
  cone_closed : IsClosed {x : V | 0 ≤ x}
  order_norm : OrderNorm V

def IntervalSup (f : ℕ → V) (x : V) : Prop :=
  E x ∧ (∀ i, f i ≤ x) ∧ ∀ y, E y → (∀ i, f i ≤ y) → x ≤ y

structure Setting (V : Type uOct) [OrderUnitSpace V] extends Base V where
  SC : Support.SeqComplete (orderUnit V)
  CC : ∀ (f : ℕ → V) (x a : V), (∀ i, orderEffect (f i)) →
    (∀ i, f i ≤ f (i+1)) → IntervalSup f x → orderEffect a →
    (∀ i, sp a (f i) = sp (f i) a) → sp a x = sp x a

namespace Base
variable (S : Base V) {a b c p q x y z d : V} {s t : ℝ}

def L (a : V) : V →ₗ[ℝ] V := by
  classical
  exact if h : E a then (left_map S.order_norm S.toBareProduct a h).choose else 0

def Sharp (p : V) := E p ∧ S.L p p = p
def N := ∀ ⦃p q : V⦄, S.Sharp p → S.Sharp q → ‖S.L p q‖ = ‖S.L q p‖
end Base
def Base.Central (S : Base V) (z : V) : Prop := S.Sharp z ∧ ∀ x, S.L z x + S.L (U - z) x = x
def Base.Selected (S : Base V) (p : V) : Prop := S.Sharp p ∧ (∀ d, S.Sharp d → d ≤ p → ∃! z, S.Central z ∧ S.L z p = d) ∧ (∀ d, S.Sharp d → d ≤ U - p → ∃! z, S.Central z ∧ S.L z (U - p) = d)
def Base.NoGap (S : Base V) : Prop := ∀ (e f : V) (a l : ℝ), S.Selected e → S.Selected f → a • e ≤ S.L e f → S.L f e ≤ l • f → a ≤ l
namespace Base
def Proper (S : Base V) (p : V) := S.Sharp p ∧ p ≠ 0 ∧ p ≠ U
def Atom (S : Base V) (p : V) := S.Sharp p ∧ p ≠ 0 ∧
  ∀ q, S.Sharp q → q ≠ 0 → q ≤ p → q = p
def Two (S : Base V) := ∀ p, S.Proper p → S.Atom p ∧ S.Atom (U-p)
end Base

def TrivialCentre (V : Type uOct) [OrderUnitSpace V] : Prop :=
  ∀ S : Setting V, S.Two → S.N

namespace Base
variable (S : Base V) {a b c p q x y z d : V} {s t : ℝ}
lemma spec (ha : E a) : IsLeftMap S.toBareProduct a (S.L a) := by
  unfold L
  rw [dite_eq_left ha]
  exact (left_map S.order_norm S.toBareProduct a ha).choose_spec

lemma onE (ha : E a) (hb : E b) : S.L a b = S.sp a b := (S.spec ha).1 _ hb
lemma unit (ha : E a) : S.L a U = a := (S.spec ha).2.2
lemma pos (ha : E a) (hx : 0 ≤ x) : 0 ≤ S.L a x := (S.spec ha).2.1 _ hx
lemma mono (ha : E a) : Monotone (S.L a) := by
  intro x y h
  have k := S.pos ha (sub_nonneg.mpr h)
  rwa [map_sub, sub_nonneg] at k
lemma EL (ha : E a) (hb : E b) : E (S.L a b) :=
  (S.onE ha hb).symm ▸ S.closed _ _ ha hb
lemma left (ha : E a) (hb : E b) : S.L a b ≤ a := (S.mono ha hb.2).trans_eq (S.unit ha)

lemma rules : Support.Rules U (fun x y => S.L x y) where
  closed := fun ha hb => S.EL ha hb
  S1 := fun _ _ _ _ => map_add _ _ _
  S3 := by intro a ha; exact (S.onE OrderUnitSpace.isEffect_unit ha).trans (S.S3 _ ha)
  S4 := by
    intro a b ha hb h
    exact (S.onE hb ha).trans (S.S4 _ _ ha hb ((S.onE ha hb).symm.trans h))
  S5 := by
    intro a b c ha hb hc h
    change S.L a b = S.L b a at h
    rw [S.onE ha hb, S.onE hb ha] at h
    rw [S.onE ha (S.EL hb hc), S.onE (S.EL ha hb) hc, S.onE hb hc, S.onE ha hb,
      S.S5 _ _ _ ha hb hc h]
  S6c := by
    intro a b ha hb h
    have he : E (U-b) := Support.compl hb
    exact (S.onE ha he).trans ((S.S6_compl _ _ ha hb
      ((S.onE ha hb).symm.trans (h.trans (S.onE hb ha)))).trans (S.onE he ha).symm)

def Comm (a b : V) := S.L a b = S.L b a

lemma alt (hp : S.Sharp p) : S.toBareProduct.IsSharp p :=
  ⟨hp.1,(S.onE hp.1 hp.1).symm.trans hp.2⟩
lemma co (hp : S.Sharp p) : S.Sharp (U-p) :=
  ⟨Support.compl hp.1,S.rules.sharpCompl hp.1 hp.2⟩
lemma face (hp : S.Sharp p) (hx : E x) (h : Below x p) :
    S.L p x = x ∧ S.L x p = x ∧ x ≤ p := by
  obtain ⟨h₁,h₂,h₃,_⟩ := sharp_fixes_face S.order_norm _ (S.alt hp) hx h
  exact ⟨(S.onE hp.1 hx).trans h₁,(S.onE hx hp.1).trans h₂,h₃⟩
lemma fixes (hp : S.Sharp p) (hx : E x) (h : x ≤ p) :
    S.L p x = x ∧ S.L x p = x :=
  let k := S.face hp hx ⟨1,zero_le_one,by rwa [one_smul]⟩
  ⟨k.1,k.2.1⟩
lemma addComm (ha : E a) (hb : E b) (hc : E c) (hs : E (b+c))
    (h : S.Comm a b) (k : S.Comm a c) : S.Comm a (b+c) := by
  unfold Comm at *
  rw [S.onE ha hb, S.onE hb ha] at h
  rw [S.onE ha hc, S.onE hc ha] at k
  rw [S.onE ha hs, S.onE hs ha, S.S6_sum _ _ _ ha hb hc hs h k]
include S
lemma le_norm (x : V) : x ≤ ‖x‖ • U := ((S.order_norm x _ (norm_nonneg x)).mp le_rfl).2
lemma norm_le (hx : 0 ≤ x) (ht : 0 ≤ t) (h : x ≤ t • U) : ‖x‖ ≤ t :=
  (S.order_norm x t ht).mpr ⟨(neg_nonpos.mpr (smul_nonneg ht OrderUnitSpace.ousUnit_nonneg)).trans hx,h⟩
lemma nmono (hx : 0 ≤ x) (h : x ≤ y) : ‖x‖ ≤ ‖y‖ :=
  S.norm_le hx (norm_nonneg y) (h.trans (S.le_norm y))
lemma nle (hx : E x) : ‖x‖ ≤ 1 := S.norm_le hx.1 zero_le_one (by rw [one_smul]; exact hx.2)
lemma nsharp (hp : S.Sharp p) (hn : p ≠ 0) : ‖p‖ = 1 := by
  have h := norm_pos_iff.mpr hn
  have he : E (‖p‖⁻¹ • p) := by
    refine ⟨smul_nonneg (by positivity) hp.1.1, ?_⟩
    simpa only [inv_smul_smul₀ h.ne'] using
      smul_le_smul_of_nonneg_left (S.le_norm p) (inv_pos.mpr h).le
  have k := S.nmono he.1 (S.face hp he ⟨_, (inv_pos.mpr h).le,le_rfl⟩).2.2
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr h).le,inv_mul_cancel₀ h.ne'] at k
  exact le_antisymm (S.nle hp.1) k
lemma contract (ha : E a) (hx : 0 ≤ x) : ‖S.L a x‖ ≤ ‖x‖ := by
  have k := S.mono ha (S.le_norm x)
  rw [map_smul, S.unit ha] at k
  exact S.norm_le (S.pos ha hx) (norm_nonneg _) (k.trans (smul_le_smul_of_nonneg_left ha.2 (norm_nonneg _)))

omit S in
lemma extE {A B : V →ₗ[ℝ] V} (h : ∀ x, E x → A x = B x) (v : V) : A v = B v := by
  have k (x : V) (hx : 0 ≤ x) : A x = B x := by
    obtain ⟨r,hr,hu⟩ := OrderUnitSpace.archimedean x
    have ht : 0 < r+1 := by linarith
    have hh : x ≤ (r+1) • U := hu.trans
      (OrderUnitSpace.smul_le_smul_of_le_of_nonneg (by linarith) OrderUnitSpace.ousUnit_nonneg)
    have he : E ((r+1)⁻¹ • x) := ⟨smul_nonneg (by positivity) hx, by
      simpa only [inv_smul_smul₀ ht.ne'] using smul_le_smul_of_nonneg_left hh (inv_pos.mpr ht).le⟩
    simpa only [map_smul, smul_inv_smul₀ ht.ne'] using congrArg ((r+1) • ·) (h _ he)
  obtain ⟨r,hr,hu⟩ := OrderUnitSpace.archimedean (-v)
  have he := k (v + r • U) (by simpa [add_comm] using neg_le_iff_add_nonneg.mp hu)
  rwa [map_add, map_add, k _ (smul_nonneg hr OrderUnitSpace.ousUnit_nonneg),add_left_inj] at he

lemma comp (ha : E a) (hb : E b) (hc : S.Comm a b) (x : V) :
    S.L a (S.L b x) = S.L (S.L a b) x :=
  extE (A := (S.L a).comp (S.L b)) (B := S.L (S.L a b))
    (fun _ hx => S.rules.S5 ha hb hx hc) x

lemma nest (hp : S.Sharp p) (hq : S.Sharp q) (h : q ≤ p) (x : V) :
    S.L q (S.L p x) = S.L q x := by
  obtain ⟨a,b⟩ := S.fixes hp hq.1 h
  rw [S.comp hq.1 hp.1 (b.trans a.symm), b]


lemma rightLimit {f : ℕ → V} (h : Tendsto f atTop (𝓝 x)) (k : ∀ᶠ n in atTop, f n ≤ y) :
    x ≤ y := by
  apply sub_nonneg.mp
  apply S.cone_closed.mem_of_tendsto (tendsto_const_nhds.sub h)
  exact k.mono fun _ he => sub_nonneg.mpr he

lemma leftLimit {f : ℕ → V} (h : Tendsto f atTop (𝓝 x)) (k : ∀ᶠ n in atTop, y ≤ f n) :
    y ≤ x := by
  apply sub_nonneg.mp
  apply S.cone_closed.mem_of_tendsto (h.sub tendsto_const_nhds)
  exact k.mono fun _ he => sub_nonneg.mpr he

lemma copies (ha : E a) (hb : E b) (h : S.Comm a b) (n : ℕ) (hn : E (n • b)) :
    S.Comm a (n • b) := by
  induction n with
  | zero =>
    rw [zero_smul]
    exact (map_zero (S.L a)).trans (S.rules.S4 ha OrderUnitSpace.isEffect_zero (map_zero _)).symm
  | succ n ih =>
    rw [succ_nsmul] at *
    have he : E (n • b) :=
      ⟨nsmul_nonneg hb.1 _, (le_add_of_nonneg_right hb.1).trans hn.2⟩
    exact S.addComm ha he hb hn (ih he) h

def ScalarCentral (r : ℝ) := ∀ ⦃x : V⦄, E x → S.Comm x (r • U)

lemma fraction (m n : ℕ) (hn : 0 < (n : ℝ)) (hm : (m:ℝ)/n ≤ 1) :
    S.ScalarCentral ((m:ℝ)/n) := by
  have hi : (n:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ n by exact_mod_cast hn))
  have he {a : V} (ha : E a) : E ((n:ℝ)⁻¹ • a) := OrderUnitSpace.isEffect_smul (by positivity) hi ha
  have self {a : V} (ha : E a) : S.Comm ((n:ℝ)⁻¹ • a) a := by
    have h : n • ((n:ℝ)⁻¹ • a) = a := by rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ hn.ne']
    simpa only [h] using S.copies (he ha) (he ha) rfl n (h.symm ▸ ha)
  intro x hx
  have hc := S.rules.S6c (he (Support.compl hx)) (Support.compl hx) (self (Support.compl hx))
  rw [sub_sub_cancel] at hc
  have e : (n:ℝ)⁻¹ • x + (n:ℝ)⁻¹ • (U-x) = (n:ℝ)⁻¹ • U := by rw [← smul_add,add_sub_cancel]
  have k := S.addComm hx (he hx) (he (Support.compl hx)) (e.symm ▸ he OrderUnitSpace.isEffect_unit)
    (Eq.symm (self hx)) hc.symm
  rw [e] at k
  have r : m • ((n:ℝ)⁻¹ • U) = ((m:ℝ)/n) • U := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, div_eq_mul_inv]
  simpa only [r] using S.copies hx (he OrderUnitSpace.isEffect_unit) k m
    (r.symm ▸ (show E (((m:ℝ)/n) • U) from OrderUnitSpace.isEffect_smul_unit (by positivity) hm))

lemma realCentral (cc : ∀ (f : ℕ → V) (x a : V), (∀ i, E (f i)) →
    (∀ i, f i ≤ f (i+1)) → IntervalSup f x → E a →
    (∀ i, S.sp a (f i) = S.sp (f i) a) → S.sp a x = S.sp x a)
    (ht : 0 < t) (ht' : t ≤ 1) : S.ScalarCentral t := by
  obtain ⟨f,hf,hr,hl⟩ := Rat.denseRange_cast.exists_seq_strictMono_tendsto_of_lt
    Rat.cast_strictMono.monotone ht
  let g (i : ℕ) := (f i : ℝ) • U
  have he (i) : E (g i) := OrderUnitSpace.isEffect_smul_unit (hr i).1.le ((hr i).2.le.trans ht')
  have htu : E (t • U) := OrderUnitSpace.isEffect_smul_unit ht.le ht'
  have hg : Tendsto g atTop (𝓝 (t • U)) := hl.smul_const _
  have mono : Monotone g := fun i j h => OrderUnitSpace.smul_le_smul_of_le_of_nonneg
    (Rat.cast_strictMono.monotone (hf.monotone h)) OrderUnitSpace.ousUnit_nonneg
  have sup : IntervalSup g (t • U) :=
    ⟨htu, fun i => OrderUnitSpace.smul_le_smul_of_le_of_nonneg (hr i).2.le OrderUnitSpace.ousUnit_nonneg,
      fun _ _ h => S.rightLimit hg (Eventually.of_forall h)⟩
  intro a ha
  unfold Comm
  rw [S.onE ha htu,S.onE htu ha]
  apply cc g _ _ he (fun i => mono (Nat.le_succ i)) sup ha
  intro i
  rw [← S.onE ha (he i),← S.onE (he i) ha]
  have hn : 0 ≤ (f i).num := Rat.num_nonneg.mpr (by exact_mod_cast (hr i).1.le)
  have eq : ((f i).num.toNat : ℝ) / (f i).den = (f i : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn, Rat.cast_def]
  have k := S.fraction (f i).num.toNat (f i).den (by exact_mod_cast (f i).den_pos)
    (eq.trans_le ((hr i).2.le.trans ht'))
  rw [eq] at k
  exact k ha

lemma scalar (hc : S.ScalarCentral t) (x : V) : S.L (t • U) x = t • x := by
  refine extE (A := S.L _) (B := t • LinearMap.id) (fun y hy => ?_) x
  change S.L (t • U) y = t • y
  rw [← show S.L y (t • U) = _ from hc hy,map_smul,S.unit hy]

def axis (p : V) (a : ℝ) := p + a • (U-p)
def T (p : V) (s : ℝ) := s • S.L (axis p s⁻¹)
def R (p : V) (s : ℝ) := S.L (axis (U-p) s⁻¹)

omit S in
lemma axisE (hp : E p) (hs : 1 ≤ s) : E (axis p s⁻¹) := by
  have hi : 0 ≤ s⁻¹ := by positivity
  exact ⟨add_nonneg hp.1 (smul_nonneg hi (Support.compl hp).1),
    (add_le_add_right (OrderUnitSpace.smul_le_smul_of_le_of_nonneg (inv_le_one_of_one_le₀ hs)
      (Support.compl hp).1) p).trans_eq (by rw [one_smul,add_sub_cancel])⟩

lemma axisP (hp : S.Sharp p) (hs : 1 ≤ s) :
    S.L p (axis p s⁻¹) = p ∧ S.L (axis p s⁻¹) p = p := by
  have h : S.L p (axis p s⁻¹) = p := by
    rw [axis,map_add,map_smul,map_sub,hp.2,S.unit hp.1,sub_self,smul_zero,add_zero]
  have he := axisE hp.1 hs
  have h0 : S.L p (U-axis p s⁻¹) = 0 := by rw [map_sub,h,S.unit hp.1,sub_self]
  have k := S.rules.S6c hp.1 (Support.compl he) (h0.trans (S.rules.S4 hp.1 (Support.compl he) h0).symm)
  rw [sub_sub_cancel] at k
  exact ⟨h,k.symm.trans h⟩

lemma axes (hp : S.Sharp p) (hs : 1 ≤ s) :
    S.L (axis p s⁻¹) (axis (U-p) s⁻¹) = s⁻¹ • U := by
  rw [(show axis (U-p) s⁻¹ = U-p + s⁻¹ • (U-(U-p)) from rfl),sub_sub_cancel,map_add,map_sub,map_smul,S.unit (axisE hp.1 hs),(S.axisP hp hs).2]
  unfold axis
  module

lemma invert (hp : S.Sharp p) (hs : 1 ≤ s) (hc : S.ScalarCentral s⁻¹) (x : V) :
    S.T p s (S.R p s x) = x ∧ S.R p s (S.T p s x) = x := by
  have h := S.axes hp hs
  have k := S.axes (S.co hp) hs
  rw [sub_sub_cancel] at k
  have hn : s ≠ 0 := by linarith
  have ha := axisE hp.1 hs
  have hb := axisE (S.co hp).1 hs
  change s • S.L _ (S.L _ x) = x ∧ S.L _ (s • S.L _ x) = x
  rw [map_smul,S.comp ha hb (h.trans k.symm),S.comp hb ha (k.trans h.symm),h,k,
    S.scalar hc,smul_inv_smul₀ hn]
  exact ⟨rfl,rfl⟩

lemma Tmono (hp : S.Sharp p) (hs : 1 ≤ s) : Monotone (S.T p s) :=
  fun _ _ h => smul_le_smul_of_nonneg_left (S.mono (axisE hp.1 hs) h) (by linarith : 0 ≤ s)
lemma Rmono (hp : S.Sharp p) (hs : 1 ≤ s) : Monotone (S.R p s) :=
  S.mono (axisE (S.co hp).1 hs)
lemma Tunit (hp : S.Sharp p) (hs : 1 ≤ s) : S.T p s U = U + (s-1) • p := by
  change s • S.L (axis p s⁻¹) U = _
  rw [S.unit (axisE hp.1 hs),axis,smul_add,smul_inv_smul₀ (by linarith : s ≠ 0)]
  module
lemma PT (hp : S.Sharp p) (hs : 1 ≤ s) (x : V) :
    S.L p (S.T p s x) = s • S.L p x := by
  obtain ⟨a,b⟩ := S.axisP hp hs
  change S.L p (s • S.L (axis p s⁻¹) x) = _
  rw [map_smul,S.comp hp.1 (axisE hp.1 hs) (a.trans b.symm),a]
lemma fixed (hp : S.Sharp p) (hx : 0 ≤ x) (h : x ≤ s • p) (hs : 0 < s) : S.L p x = x := by
  have hh := smul_le_smul_of_nonneg_left h (inv_pos.mpr hs).le
  rw [inv_smul_smul₀ hs.ne'] at hh
  have k := (S.fixes hp ⟨smul_nonneg (inv_pos.mpr hs).le hx,hh.trans hp.1.2⟩ hh).1
  simpa only [map_smul, smul_inv_smul₀ hs.ne'] using congrArg (s • ·) k

lemma Tpos (hp : S.Sharp p) (hs : 1 ≤ s) (hx : 0 ≤ x) : 0 ≤ S.T p s x := by
  simpa only [map_zero] using S.Tmono hp hs hx
lemma Rpos (hp : S.Sharp p) (hs : 1 ≤ s) (hx : 0 ≤ x) : 0 ≤ S.R p s x := by
  simpa only [map_zero] using S.Rmono hp hs hx
/- Sequential part. The construction is a monotone iteration of common
   subeffects. No product is passed through a limit. -/
def ClosedComm : Prop := ∀ (f : ℕ → V) (x a : V), (∀ i, E (f i)) →
    (∀ i, f i ≤ f (i+1)) → IntervalSup f x → E a →
    (∀ i, S.sp a (f i) = S.sp (f i) a) → S.sp a x = S.sp x a

lemma commSup (cc : S.ClosedComm) {f : ℕ → V} (he : ∀ i, E (f i)) (hi : ∀ i, f i ≤ f (i+1))
    (hs : IntervalSup f x) (ha : E a) (h : ∀ i, S.Comm a (f i)) : S.Comm a x := by
  unfold Comm at *
  rw [S.onE ha hs.1,S.onE hs.1 ha]
  exact cc f x a he hi hs ha (fun i => by rw [← S.onE ha (he i),← S.onE (he i) ha,h i])

omit S in
lemma diff (ha : E a) (hb : E b) (h : b ≤ a) : E (a-b) :=
  ⟨sub_nonneg.mpr h,(sub_le_self _ hb.1).trans ha.2⟩

lemma commSub (hx : E x) (ha : E a) (hb : E b) (h : b ≤ a)
    (h₁ : S.Comm x a) (h₂ : S.Comm x b) : S.Comm x (a-b) := by
  have e : E (U-a+b) := ⟨add_nonneg (Support.compl ha).1 hb.1,
    (add_le_add_right h (U-a)).trans_eq (sub_add_cancel _ _)⟩
  have k := S.rules.S6c hx e (S.addComm hx (Support.compl ha) hb e (S.rules.S6c hx ha h₁) h₂)
  rwa [show U-(U-a+b) = a-b by abel] at k

def matchPart (a b : V) : ℕ → V
  | 0 => 0
  | n+1 => let w := matchPart a b n
           w + S.L (a-w) (b-w)

lemma signSplit (sc : Support.SeqComplete U) (cc : S.ClosedComm)
    (ha : E a) (hb : E b) (hab : S.Comm a b) :
    ∃ x y, E x ∧ E y ∧ x ≤ a ∧ a-b = x-y ∧ S.L x y = 0 ∧
      ∀ z, E z → S.Comm z a → S.Comm z b → S.Comm z x := by
  let f := S.matchPart a b
  have step (n) : f (n+1) = f n + S.L (a-f n) (b-f n) := rfl
  have inv (n) : E (f n) ∧ f n ≤ a ∧ f n ≤ b ∧
      ∀ z, E z → S.Comm z a → S.Comm z b → S.Comm z (f n) := by
    induction n with
    | zero =>
      refine ⟨OrderUnitSpace.isEffect_zero,ha.1,hb.1,fun z hz _ _ => ?_⟩
      exact (map_zero (S.L z)).trans (S.rules.S4 hz OrderUnitSpace.isEffect_zero (map_zero _)).symm
    | succ n ih =>
      obtain ⟨he,hfa,hfb,hc⟩ := ih
      have hx := diff ha he hfa
      have hy := diff hb he hfb
      have k : S.Comm (a-f n) (b-f n) := by
        have l := S.commSub hb ha he hfa (Eq.symm hab) (hc b hb (Eq.symm hab) rfl)
        have m := S.commSub he ha he hfa (Eq.symm (hc a ha rfl hab)) rfl
        exact S.commSub hx hb he hfb (Eq.symm l) (Eq.symm m)
      have hl := S.EL hx hy
      have pa : f (n+1) ≤ a := by rw [step]; exact le_sub_iff_add_le'.mp (S.left hx hy)
      have pb : f (n+1) ≤ b := by rw [step,show S.L (a-f n) (b-f n) = _ from k]; exact le_sub_iff_add_le'.mp (S.left hy hx)
      have e : E (f (n+1)) := ⟨add_nonneg he.1 hl.1,pa.trans ha.2⟩
      exact ⟨e,pa,pb,fun z hz za zb => S.addComm hz he hl e (hc z hz za zb)
        (S.rules.commuteMul hz hx hy (S.commSub hz ha he hfa za (hc z hz za zb))
          (S.commSub hz hb he hfb zb (hc z hz za zb)) k)⟩
  have he (i) := (inv i).1
  have hi (i) : f i ≤ f (i+1) := by
    rw [step]
    exact le_add_of_nonneg_right (S.pos (diff ha (he i) (inv i).2.1) (sub_nonneg.mpr (inv i).2.2.1))
  obtain ⟨w,hw⟩ : ∃ w, IntervalSup f w := sc f he hi
  have wa := hw.2.2 _ ha (fun i => (inv i).2.1)
  have wb := hw.2.2 _ hb (fun i => (inv i).2.2.1)
  have hx := diff ha hw.1 wa
  have hy := diff hb hw.1 wb
  have cx (z) (hz : E z) (za : S.Comm z a) (zb : S.Comm z b) :=
    S.commSub hz ha hw.1 wa za (S.commSup cc he hi hw hz (fun i => (inv i).2.2.2 z hz za zb))
  refine ⟨a-w,b-w,hx,hy,sub_le_self _ hw.1.1,by abel,?_,cx⟩
  let d := S.L (a-w) (b-w)
  have hd := S.pos hx hy.1
  have hl (i) : d ≤ S.L (a-f i) (b-f i) := by
    have ba := cx b hb (Eq.symm hab) rfl
    have fw (n) := cx (f n) (he n) (Eq.symm ((inv n).2.2.2 a ha rfl hab))
      (Eq.symm ((inv n).2.2.2 b hb (Eq.symm hab) rfl))
    have h := S.commSub hx hb (he i) (inv i).2.2.1 (Eq.symm ba) (Eq.symm (fw i))
    exact (S.mono hx (sub_le_sub_left (hw.2.1 i) b)).trans
      ((show S.L (a-w) (b-f i) = _ from h).trans_le
        ((S.mono (diff hb (he i) (inv i).2.2.1) (sub_le_sub_left (hw.2.1 i) a)).trans_eq
          (show S.L (b-f i) (a-f i) = _ from S.commSub (diff hb (he i) (inv i).2.2.1) ha
            (he i) (inv i).2.1
            (Eq.symm (S.commSub ha hb (he i) (inv i).2.2.1 hab ((inv i).2.2.2 a ha rfl hab)))
            (Eq.symm (S.commSub (he i) hb (he i) (inv i).2.2.1
              (Eq.symm ((inv i).2.2.2 b hb (Eq.symm hab) rfl)) rfl)))))
  have upper (i) : f i ≤ w-d := by
    rw [le_sub_iff_add_le]
    exact (add_le_add le_rfl (hl i)).trans ((step i).symm.trans_le (hw.2.1 _))
  have hw' := hw.2.2 (w-d) ⟨(he 0).1.trans (upper 0),(sub_le_self _ hd).trans hw.1.2⟩ upper
  exact le_antisymm (sub_nonneg.mp (by simpa using sub_nonneg.mpr hw' : 0 ≤ 0 - d)) hd

open Support.Rules in
lemma supportSplit (sc : Support.SeqComplete U) (cc : S.ClosedComm)
    (hx : E x) (hy : E y) (h : S.L x y = 0) :
    ∃ d, S.Sharp d ∧ x ≤ d ∧ S.L d y = 0 ∧ (∀ r, S.Sharp r → x ≤ r → d ≤ r) ∧
      ∀ z, E z → S.Comm z x → S.Comm z d := by
  let b := U-x
  let g := powers (fun a v => S.L a v) b
  have hb : E b := Support.compl hx
  have hg (i) : E (g i) := S.rules.powEff hb i
  have hd (i) : g (i+1) ≤ g i :=
    (le_add_of_nonneg_right (S.EL (Support.compl hb) (hg i)).1).trans_eq (S.rules.dropEq hb i)
  obtain ⟨p,hp,lo,gl⟩ := Support.infs sc g hg hd
  have sp : S.Sharp p := ⟨hp,S.rules.sharpInf hb hp lo gl⟩
  have kill (a : V) (ha : E a) (k : S.L x a = 0) : a ≤ p := by
    have r := S.rules.S4 hx ha k
    have c := S.rules.S6c ha hx (r.trans k.symm)
    have e : S.L a b = a := by rw [show b = U-x from rfl,map_sub,r,S.unit ha,sub_zero]
    apply gl a ha
    intro i
    have j : S.L (g i) a = a := (S.rules.commutePow ha hb c i).symm.trans (S.rules.fixedPow ha hb c e i)
    exact j.symm.trans_le (S.left (hg i) ha)
  have l : p ≤ U-x := lo 0
  refine ⟨U-p,S.co sp,le_sub_comm.mp l,?_,?_,?_⟩
  · have k := (S.fixes sp hy (kill y hy h)).2
    exact S.rules.S4 hy (S.co sp).1 (by rw [map_sub,S.unit hy,k,sub_self])
  · intro r hr xr
    have k : S.L x (U-r) = 0 := by rw [map_sub,S.unit hx,(S.fixes hr hx xr).2,sub_self]
    simpa only [sub_sub_cancel] using sub_le_sub_left (kill _ (S.co hr).1 k) U
  · intro z hz k
    have hs : IntervalSup (fun i => U-g i) (U-p) :=
      ⟨(S.co sp).1, fun i => sub_le_sub_left (lo i) U, fun v hv h => by
        have m := gl (U-v) (Support.compl hv) (fun i => sub_le_comm.mp (h i))
        simpa only [sub_sub_cancel] using sub_le_sub_left m U⟩
    exact S.commSup cc (fun i => Support.compl (hg i)) (fun i => sub_le_sub_left (hd i) U) hs hz
      (fun i => S.rules.S6c hz (hg i) (S.rules.commutePow hz hb (S.rules.S6c hz hx k) i))

end Base
structure CompressionBase (P : V → Prop) (J : V → V →ₗ[ℝ] V) : Prop where
  one : P U
  complement : ∀ {p}, P p → P (U-p)
  sum : ∀ {p q}, P p → P q → p+q ≤ U → P (p+q)
  normal : ∀ {d e f}, E d → E e → E f → d+e+f ≤ U → P (d+e) → P (d+f) → P d
  effect : ∀ {p}, P p → E p
  positive : ∀ {p x}, P p → 0 ≤ x → 0 ≤ J p x
  focus : ∀ {p}, P p → J p U = p
  fixes : ∀ {p x}, P p → E x → x ≤ p → J p x = x
  kernel : ∀ {p x}, P p → E x → J p x = 0 → x ≤ U-p
  compose : ∀ {p q r}, P p → P q → P r → p+q+r ≤ U →
    ∀ x, J (p+r) (J (q+r) x) = J r x

def Splits (J : V → V →ₗ[ℝ] V) (p a : V) := a = J p a + J (U-p) a

def Comparability (P : V → Prop) (J : V → V →ₗ[ℝ] V) : Prop :=
  ∀ a : V, ∃ p, P p ∧ Splits J p a ∧ (∀ q, P q → Splits J q a → Splits J p q) ∧
    J (U-p) a ≤ 0 ∧ 0 ≤ J p a

def Identity (P : V → Prop) (J : V → V →ₗ[ℝ] V) : Prop :=
  ∀ p q, P p → P q → J p q + J (U-p) (U-q) = J q p + J (U-q) (U-p)

/-- A Jordan Banach algebra on this very real space. The cone is the squares. -/
def JB (V : Type uOct) [OrderUnitSpace V] : Prop :=
  CompleteSpace V ∧ ∃ m : V →ₗ[ℝ] V →ₗ[ℝ] V,
    (∀ a b, m a b = m b a) ∧ (∀ a, m (orderUnit V) a = a) ∧
    (∀ a b, m a (m (m a a) b) = m (m a a) (m a b)) ∧
    (∀ a b, ‖m a b‖ ≤ ‖a‖ * ‖b‖) ∧ (∀ a, ‖m a a‖ = ‖a‖^2) ∧
    (∀ a b, ‖m a a‖ ≤ ‖m a a + m b b‖) ∧ (∀ x, 0 ≤ x ↔ ∃ y, m y y = x)

def MonotoneSigma (V : Type uOct) [OrderUnitSpace V] : Prop :=
  ∀ f : ℕ → V, Monotone f → BddAbove (Set.range f) → ∃ x, IsLUB (Set.range f) x

namespace Base
variable (S : Base V) {p q r d e f a b x : V}

lemma orth (hp : S.Sharp p) (hx : E x) (h : x ≤ U-p) : S.L p x = 0 := by
  have l := S.mono hp.1 h
  rw [map_sub,S.unit hp.1,hp.2,sub_self] at l
  exact le_antisymm l (S.pos hp.1 hx.1)

lemma sharpSum (hp : S.Sharp p) (hq : S.Sharp q) (h : p+q ≤ U) : S.Sharp (p+q) := by
  have k := (sharp_complement_in S.order_norm _ (S.alt (S.co hp)) (S.alt hq)
    (le_sub_iff_add_le'.mpr h)).1
  have m : S.Sharp (U-p-q) := ⟨k.1,(S.onE k.1 k.1).trans k.2⟩
  simpa only [show U-(U-p-q) = p+q by abel] using S.co m

lemma overlap (hd : E d) (he : E e) (hf : E f) (h : d+e+f ≤ U)
    (hp : S.Sharp (d+e)) (hq : S.Sharp (d+f)) :
    S.L (d+e) (S.L (d+f) x) = S.L d x := by
  have l : S.L (d+e) (d+f) = d := by
    rw [map_add,(S.fixes hp hd (le_add_of_nonneg_right he.1)).1,
      S.orth hp hf (le_sub_iff_add_le'.mpr h),add_zero]
  have k : S.L (d+f) (d+e) = d := by
    rw [map_add,(S.fixes hq hd (le_add_of_nonneg_right hf.1)).1,
      S.orth hq he (le_sub_iff_add_le'.mpr (by rwa [add_right_comm])),add_zero]
  rw [S.comp hp.1 hq.1 (l.trans k.symm),l]

theorem compression_base : CompressionBase S.Sharp S.L where
  one := ⟨OrderUnitSpace.isEffect_unit,S.unit OrderUnitSpace.isEffect_unit⟩
  complement := fun h => S.co h
  sum := fun hp hq h => S.sharpSum hp hq h
  normal := by
    intro d e f hd he hf h hp hq
    refine ⟨hd,?_⟩
    rw [← S.overlap hd he hf h hp hq,(S.fixes hq hd (le_add_of_nonneg_right hf.1)).1,
      (S.fixes hp hd (le_add_of_nonneg_right he.1)).1]
  effect := fun h => h.1
  positive := fun hp h => S.pos hp.1 h
  focus := fun hp => S.unit hp.1
  fixes := fun hp he h => (S.fixes hp he h).1
  kernel := by
    intro p x hp hx h
    have k := S.rules.S4 hp.1 hx h
    have c := S.rules.S6c hx hp.1 (k.trans h.symm)
    rw [← show S.L x (U-p) = x by rw [map_sub,S.unit hx,k,sub_zero],c]
    exact S.left (S.co hp).1 hx
  compose := by
    intro p q r hp hq hr h x
    have k : r+p+q ≤ U := by simpa only [add_assoc,add_left_comm,add_comm] using h
    have a := S.sharpSum hr hp ((le_add_of_nonneg_right hq.1.1).trans k)
    have b := S.sharpSum hr hq ((le_add_of_nonneg_right hp.1.1).trans
      (show r+q+p ≤ U by rwa [add_right_comm]))
    rw [add_comm p r,add_comm q r]
    exact S.overlap hr.1 hp.1 hq.1 k a b

lemma split_iff (hp : S.Sharp p) (ha : E a) : Splits S.L p a ↔ S.Comm a p := by
  constructor
  · intro h
    have x := S.EL hp.1 ha
    have y := S.EL (S.co hp).1 ha
    have k := S.fixes hp x (S.left hp.1 ha)
    have z := S.orth hp y (S.left (S.co hp).1 ha)
    have e : E (S.L p a + S.L (U-p) a) := Eq.mp (congrArg E h) ha
    have m := S.addComm hp.1 x y e (k.1.trans k.2.symm)
      (z.trans (S.rules.S4 hp.1 y z).symm)
    unfold Splits at h
    rw [← h] at m
    exact Eq.symm m
  · intro h
    have k := S.rules.split ha hp.1
    rw [S.rules.S6c ha hp.1 h,show S.L a p = S.L p a from h] at k
    exact k.symm

theorem comparable (sc : Support.SeqComplete U) (cc : S.ClosedComm) : Comparability S.Sharp S.L := by
  intro v
  let r := ‖v‖+1
  have r0 : 0 < r := by unfold r; positivity
  let t := (2*r)⁻¹
  have t0 : 0 < t := by unfold t; positivity
  let a := t • (v+r • U)
  let b := (t*r) • U
  have k : t*r = 1/2 := by unfold t; field_simp
  have br : t*r ≤ 1 := by rw [k]; norm_num
  have bound := (S.order_norm v r r0.le).mp (show ‖v‖ ≤ r by unfold r; linarith)
  have ha : E a := by
    refine ⟨smul_nonneg t0.le (neg_le_iff_add_nonneg.mp bound.1),?_⟩
    have m := smul_le_smul_of_nonneg_left (add_le_add_left bound.2 (r • U)) t0.le
    rw [← add_smul,← two_mul,inv_smul_smul₀ (by positivity : 2*r ≠ 0)] at m
    exact m
  have hb : E b := OrderUnitSpace.isEffect_smul_unit (mul_pos t0 r0).le br
  have central := S.realCentral cc (mul_pos t0 r0) br
  obtain ⟨x,y,hx,hy,_,eq,hxy,all⟩ := S.signSplit sc cc ha hb (central ha)
  obtain ⟨d,hd,xd,ky,_,all'⟩ := S.supportSplit sc cc hx hy hxy
  have id : v = t⁻¹ • (x-y) := by
    rw [← eq]
    unfold a b
    rw [mul_smul,← smul_sub,add_sub_cancel_right,inv_smul_smul₀ t0.ne']
  have dx := (S.fixes hd hx xd).1
  have dy := (S.fixes (S.co hd) hy (S.compression_base.kernel hd hy ky)).1
  have ex := S.orth (S.co hd) hx (by rwa [sub_sub_cancel])
  have pd : S.L d v = t⁻¹ • x := by rw [id,map_smul,map_sub,dx,ky,sub_zero]
  have nd : S.L (U-d) v = -(t⁻¹ • y) := by rw [id,map_smul,map_sub,ex,dy,zero_sub,smul_neg]
  refine ⟨d,hd,?_,?_,nd.trans_le (neg_nonpos.mpr (smul_nonneg (inv_pos.mpr t0).le hy.1)),
    (smul_nonneg (inv_pos.mpr t0).le hx.1).trans_eq pd.symm⟩
  · unfold Splits
    rw [pd,nd,id,smul_sub,sub_eq_add_neg]
  · intro q hq hqv
    have qa : Splits S.L q a := by
      unfold Splits a
      rw [map_smul,map_smul,map_add,map_add,map_smul,map_smul,S.unit hq.1,S.unit (S.co hq).1]
      calc
        _ = t • (S.L q v + S.L (U-q) v + r • U) := by rw [← show v = _ from hqv]
        _ = _ := by module
    exact (S.split_iff hd hq.1).mpr (all' q hq.1 (all q hq.1
      (Eq.symm ((S.split_iff hq ha).mp qa)) (central hq.1)))

include S in
theorem sigma_complete (sc : Support.SeqComplete U) : MonotoneSigma V := by
  have scale (a : V) (ha : 0 ≤ a) : ∃ t : ℝ, 1 ≤ t ∧ E (t⁻¹ • a) := by
    refine ⟨‖a‖+1,by simp,smul_nonneg (by positivity) ha,?_⟩
    have h := (S.le_norm a).trans (OrderUnitSpace.smul_le_smul_of_le_of_nonneg
      (show ‖a‖ ≤ ‖a‖+1 by linarith) OrderUnitSpace.ousUnit_nonneg)
    simpa only [inv_smul_smul₀ (by positivity : ‖a‖+1 ≠ 0)] using
      smul_le_smul_of_nonneg_left h (by positivity : 0 ≤ (‖a‖+1)⁻¹)
  have ambient {g : ℕ → V} (he : ∀ i, E (g i)) (hi : Monotone g) {w : V}
      (hw : IntervalSup g w) (z : V) (h : ∀ i, g i ≤ z) : w ≤ z := by
    obtain ⟨t,ht,hz⟩ := scale z ((he 0).1.trans (h 0))
    have h0 : 0 < t := by linarith
    have l := (inv_pos.mpr h0).le
    have u : E (t⁻¹ • U) := OrderUnitSpace.isEffect_smul_unit l (inv_le_one_of_one_le₀ ht)
    have f (i) : E (t⁻¹ • g i) := OrderUnitSpace.isEffect_smul l (inv_le_one_of_one_le₀ ht) (he i)
    obtain ⟨x,hx,k,m⟩ := sc _ f (fun i => smul_le_smul_of_nonneg_left (hi (Nat.le_succ i)) l)
    have a := smul_le_smul_of_nonneg_left (m _ u (fun i => smul_le_smul_of_nonneg_left (he i).2 l)) h0.le
    have b := smul_le_smul_of_nonneg_left (m _ hz (fun i => smul_le_smul_of_nonneg_left (h i) l)) h0.le
    rw [smul_inv_smul₀ h0.ne'] at a b
    exact (hw.2.2 _ ⟨smul_nonneg h0.le hx.1,a⟩ (fun i => by
      simpa only [smul_inv_smul₀ h0.ne'] using smul_le_smul_of_nonneg_left (k i) h0.le)).trans b
  rintro f hf ⟨b,hb⟩
  have u (i) : f i ≤ b := hb (Set.mem_range_self i)
  obtain ⟨t,ht,h⟩ := scale (b-f 0) (sub_nonneg.mpr (u 0))
  have h0 : 0 < t := by linarith
  have l := (inv_pos.mpr h0).le
  let g (i : ℕ) := t⁻¹ • (f i - f 0)
  have he (i) : E (g i) := ⟨smul_nonneg l (sub_nonneg.mpr (hf (Nat.zero_le _))),
    (smul_le_smul_of_nonneg_left (sub_le_sub_right (u i) _) l).trans h.2⟩
  have hi : Monotone g := fun i j ij => smul_le_smul_of_nonneg_left (sub_le_sub_right (hf ij) _) l
  obtain ⟨w,hw⟩ : ∃ w, IntervalSup g w := sc g he (fun i => hi (Nat.le_succ _))
  refine ⟨t • w + f 0,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    rw [← sub_le_iff_le_add]
    simpa only [g,smul_inv_smul₀ h0.ne'] using smul_le_smul_of_nonneg_left (hw.2.1 i) h0.le
  · intro z hz
    have k := ambient he hi hw (t⁻¹ • (z-f 0)) (fun i =>
      smul_le_smul_of_nonneg_left (sub_le_sub_right (hz (Set.mem_range_self i)) _) l)
    have m := smul_le_smul_of_nonneg_left k h0.le
    rw [smul_inv_smul₀ h0.ne'] at m
    exact le_sub_iff_add_le.mp m
end Base

/- These three proofs in the reduction use just SC and CC. -/
structure Law (S : Base V) : Prop where
  sc : Support.SeqComplete (orderUnit V)
  cc : S.ClosedComm
  nz : orderUnit V ≠ 0
namespace Law
open Base
variable {S : Base V} (H : Law S)
variable {p q a b x y : V} {s t : ℝ}
include H
lemma cut (ha : E a) (hb : E b) (hab : S.Comm a b) (hp : S.Sharp p) (ap : a ≤ p) :
    ∃ d, S.Sharp d ∧ d ≤ p ∧ S.L d b ≤ S.L d a ∧ S.L (U-d) a ≤ S.L (U-d) b ∧
      ∀ z, E z → S.Comm z a → S.Comm z b → S.Comm z d := by
  obtain ⟨x,y,hx,hy,xa,eq,k,m⟩ := S.signSplit H.sc H.cc ha hb hab
  obtain ⟨d,hd,xd,dy,l,n⟩ := S.supportSplit H.sc H.cc hx hy k
  refine ⟨d,hd,l p hp (xa.trans ap),?_,?_,fun z hz u v => n z hz (m z hz u v)⟩
  · rw [← sub_nonneg,← map_sub,eq,map_sub,dy,sub_zero]
    exact S.pos hd.1 hx.1
  · rw [← sub_nonpos,← map_sub,eq,map_sub,S.orth (S.co hd) hx (by rwa [sub_sub_cancel]),zero_sub]
    exact neg_nonpos.mpr (S.pos (S.co hd).1 hy.1)

lemma band (ha : E a) (hp : S.Sharp p) (ap : a ≤ p) (ht : 0 < t) (ht' : t ≤ 1) :
    ∃ d, S.Sharp d ∧ d ≤ p ∧ t • d ≤ S.L d a ∧ S.L (U-d) a ≤ t • (U-d) ∧ S.Comm a d := by
  have hb : E (t • U) := OrderUnitSpace.isEffect_smul_unit ht.le ht'
  have k := S.realCentral H.cc ht ht' ha
  obtain ⟨d,hd,dp,l,h,m⟩ := H.cut ha hb k hp ap
  rw [map_smul,S.unit hd.1] at l
  rw [map_smul,S.unit (S.co hd).1] at h
  exact ⟨d,hd,dp,l,h,m a ha rfl k⟩

lemma witness (ha : E a) (hp : S.Sharp p) (ap : a ≤ p) (ht : 0 < t) (ht' : t < ‖a‖) :
    ∃ d, S.Sharp d ∧ d ≠ 0 ∧ d ≤ p ∧ t • d ≤ a := by
  obtain ⟨d,hd,dp,h,k,c⟩ := H.band ha hp ap ht (ht'.le.trans (S.nle ha))
  have e := (S.split_iff hd ha).mpr c
  unfold Splits at e
  refine ⟨d,hd,?_,dp,h.trans ((le_add_of_nonneg_right (S.pos (S.co hd).1 ha.1)).trans_eq e.symm)⟩
  intro f
  subst d
  rw [sub_zero,S.rules.S3 ha] at k
  exact ht'.not_ge (S.norm_le ha.1 ht.le k)
end Law
end InfiniteReduction
end

noncomputable section
open Filter Topology Sequential Sequential.Reconstruction
namespace InfiniteReduction
attribute [local instance] ordered scaled
variable {V : Type uOct} [OrderUnitSpace V] {S : Base V}
local notation "U" => orderUnit V
local notation "E" => orderEffect
open Base
variable {a b c d x y z p q : V} {r s t : ℝ}

/-! ## Endpoints and boundary rays

M and m test the two scalar order inequalities. After affine rescaling,
a nonscalar gives an effect whose two complementary norms are one.
Both halves of the cut at 1/2 then saturate their atomic bounds. -/
lemma scalar_le (hx : 0 ≤ x) (hn : x ≠ 0) : s • x ≤ t • x ↔ s ≤ t := by
  refine ⟨fun h => ?_, fun h => OrderUnitSpace.smul_le_smul_of_le_of_nonneg h hx⟩
  by_contra! k
  have l := sub_nonpos.mpr h
  rw [← sub_smul] at l
  exact (smul_ne_zero (sub_pos.mpr k).ne' hn)
    (le_antisymm l (smul_nonneg (sub_pos.mpr k).le hx))

lemma Base.Proper.co (hp : S.Proper p) : S.Proper (U-p) :=
  ⟨S.co hp.1,sub_ne_zero.mpr hp.2.2.symm,fun e => hp.2.1 (sub_eq_self.mp e)⟩
lemma Base.Proper.norm (hp : S.Proper p) : ‖p‖ = 1 := S.nsharp hp.1 hp.2.1

def M (x : V) := ‖x + ‖x‖ • U‖ - ‖x‖
def m (x : V) := -M (-x)
def mid (x : V) := (M x + m x)/2
def wid (x : V) := (M x - m x)/2
def Scalar (x : V) := ∃ t : ℝ, x = t • U
def Inside (x : V) := ∃ t : ℝ, 0 < t ∧ t • U ≤ x
def Ray (x : V) := 0 ≤ x ∧ x ≠ 0 ∧ ¬ Inside x

namespace Law
variable (H : Law S)
include H

lemma ucmp : s • U ≤ t • U ↔ s ≤ t :=
  scalar_le OrderUnitSpace.ousUnit_nonneg H.nz
lemma upper (x : V) (s : ℝ) : x ≤ s • U ↔ M x ≤ s := by
  have n := neg_le_iff_add_nonneg.mp ((S.order_norm x ‖x‖ (norm_nonneg _)).mp le_rfl).1
  have n' : 0 ≤ x + ‖x‖ • U := by simpa [add_comm] using n
  rw [← add_le_add_iff_right (‖x‖ • U), ← add_smul, M, sub_le_iff_le_add]
  refine ⟨fun h => S.norm_le n' ?_ h, fun h => (S.le_norm _).trans (H.ucmp.mpr h)⟩
  exact H.ucmp.mp ((zero_smul ℝ U).trans_le (n'.trans h))

lemma lower (x : V) (s : ℝ) : s • U ≤ x ↔ s ≤ m x := by
  rw [m,le_neg,← H.upper,neg_smul,neg_le_neg_iff]

lemma lo (x : V) : m x • U ≤ x := (H.lower _ _).mpr le_rfl
lemma hi (x : V) : x ≤ M x • U := (H.upper _ _).mpr le_rfl
lemma gap (x : V) : m x ≤ M x := H.ucmp.mp ((H.lo x).trans (H.hi x))
lemma posM (hx : 0 ≤ x) : M x = ‖x‖ := by
  have h : 0 ≤ M x := H.ucmp.mp ((zero_smul ℝ U).trans_le (hx.trans (H.hi x)))
  exact le_antisymm ((H.upper _ _).mp (S.le_norm x)) (S.norm_le hx h (H.hi x))

end Law
lemma Base.Proper.ray (hp : S.Proper p) : Ray p := by
  refine ⟨hp.1.1.1,hp.2.1,?_⟩
  rintro ⟨s,hs,h⟩
  have k := S.mono hp.co.1.1 h
  rw [map_smul,S.unit hp.co.1.1,S.orth hp.co.1 hp.1.1 (by rw [sub_sub_cancel])] at k
  exact smul_ne_zero hs.ne' hp.co.2.1 (le_antisymm k (smul_nonneg hs.le hp.co.1.1.1))

lemma Inside.pos (hx : Inside x) : 0 ≤ x := by
  obtain ⟨t,ht,h⟩ := hx
  exact (smul_nonneg ht.le OrderUnitSpace.ousUnit_nonneg).trans h

lemma Inside.up (hx : Inside x) (h : x ≤ y) : Inside y := by
  obtain ⟨t,ht,k⟩ := hx
  exact ⟨_,ht,k.trans h⟩

lemma Inside.scale (hx : Inside x) (ht : 0 < t) : Inside (t • x) := by
  obtain ⟨s,hs,k⟩ := hx
  exact ⟨_,mul_pos ht hs,by rw [mul_smul]; exact smul_le_smul_of_nonneg_left k ht.le⟩

lemma Inside.dominates (hx : Inside x) (z : V) : ∃ t : ℝ, 0 < t ∧ t • z ≤ x := by
  obtain ⟨t,ht,k⟩ := hx
  obtain ⟨s,hs,l⟩ := OrderUnitSpace.archimedean z
  have h := l.trans (OrderUnitSpace.smul_le_smul_of_le_of_nonneg
    (show s ≤ s+1 by linarith) OrderUnitSpace.ousUnit_nonneg)
  have hv : 0 < s+1 := by positivity
  exact ⟨t/(s+1),by positivity,(smul_le_smul_of_nonneg_left h (by positivity : 0 ≤ t/(s+1))).trans
    (by rw [smul_smul,div_mul_cancel₀ _ hv.ne']; exact k)⟩

lemma unitIn : Inside U := ⟨1,zero_lt_one,by rw [one_smul]⟩

structure Iso (V : Type uOct) [OrderUnitSpace V] where
  f : V →ₗ[ℝ] V
  g : V →ₗ[ℝ] V
  fg : ∀ x, f (g x) = x
  gf : ∀ x, g (f x) = x
  mono : Monotone f
  back : Monotone g

namespace Iso
def inv (F : Iso V) : Iso V := ⟨F.g,F.f,F.gf,F.fg,F.back,F.mono⟩
def mul (F G : Iso V) : Iso V :=
  ⟨F.f.comp G.f,G.g.comp F.g,fun x => by simp only [LinearMap.comp_apply,G.fg,F.fg],
    fun x => by simp only [LinearMap.comp_apply,F.gf,G.gf],F.mono.comp G.mono,G.back.comp F.back⟩
def scale (t : ℝ) (ht : 0 < t) : Iso V :=
  ⟨t • LinearMap.id,t⁻¹ • LinearMap.id,fun x => smul_inv_smul₀ ht.ne' x,
    fun x => inv_smul_smul₀ ht.ne' x,fun _ _ h => smul_le_smul_of_nonneg_left h ht.le,
    fun _ _ h => smul_le_smul_of_nonneg_left h (inv_pos.mpr ht).le⟩

variable (F : Iso V)
lemma pos (hx : 0 ≤ x) : 0 ≤ F.f x := by simpa only [map_zero] using F.mono hx
lemma nz (hx : x ≠ 0) : F.f x ≠ 0 := fun e => hx (by rw [← F.gf x,e,map_zero])
lemma inside (hx : Inside x) : Inside (F.f x) := by
  obtain ⟨t,ht,k⟩ := hx.dominates (F.g U)
  exact ⟨t,ht,by simpa only [map_smul,F.fg] using F.mono k⟩
lemma ray (hx : Ray x) : Ray (F.f x) := by
  refine ⟨F.pos hx.1,F.nz hx.2.1,fun h => hx.2.2 ?_⟩
  simpa only [inv,F.gf] using F.inv.inside h
lemma bound (S : Base V) (x : V) : ‖F.f x‖ ≤ ‖x‖ * ‖F.f U‖ := by
  obtain ⟨a,b⟩ := (S.order_norm x _ (norm_nonneg x)).mp le_rfl
  have e := F.mono a
  have k := F.mono b
  rw [map_neg,map_smul] at e
  rw [map_smul] at k
  have u := smul_le_smul_of_nonneg_left (S.le_norm (F.f U)) (norm_nonneg x)
  rw [← mul_smul] at u
  exact (S.order_norm _ _ (by positivity)).mpr ⟨(neg_le_neg u).trans e,k.trans u⟩
end Iso

namespace Law
variable (H : Law S)
include H
lemma axisIso (hp : S.Sharp p) (hs : 1 ≤ s) :
    ∃ F : Iso V, F.f p = s • p ∧ F.f (U-p) = U-p ∧ F.f = S.T p s ∧ F.g = S.R p s := by
  have i := S.invert hp hs (S.realCentral H.cc (by positivity) (inv_le_one_of_one_le₀ hs))
  have h : S.T p s p = s • p := congrArg (s • ·) (S.axisP hp hs).2
  refine ⟨⟨_,_,fun x => (i x).1,fun x => (i x).2,S.Tmono hp hs,S.Rmono hp hs⟩,
    h,?_,rfl,rfl⟩
  change S.T p s (U-p) = _
  rw [map_sub,h,S.Tunit hp hs]
  module

end Law
lemma Inside.major (hx : Inside x) (z : V) : ∃ t : ℝ, 0 < t ∧ z ≤ t • x := by
  obtain ⟨t,h,k⟩ := hx.dominates z
  exact ⟨t⁻¹,inv_pos.mpr h,by simpa only [inv_smul_smul₀ h.ne'] using
    smul_le_smul_of_nonneg_left k (inv_pos.mpr h).le⟩

lemma Inside.down (hx : Inside (t • x)) (ht : 0 < t) : Inside x := by
  simpa only [inv_smul_smul₀ ht.ne'] using hx.scale (inv_pos.mpr ht)

lemma smul_smaller (ha : 0 ≤ a) (h : s ≤ t) : s • a ≤ t • a :=
  OrderUnitSpace.smul_le_smul_of_le_of_nonneg h ha

lemma tiny {ε C : ℝ} (h : 0 < ε) : ∃ t : ℝ, 0 < t ∧ t * C < ε := by
  have k : 0 < |C| + 1 := by positivity
  refine ⟨ε / (|C|+1),by positivity,?_⟩
  exact (mul_lt_mul_of_pos_left (show C < |C|+1 by linarith [le_abs_self C])
    (div_pos h k)).trans_eq (div_mul_cancel₀ _ k.ne')

lemma Base.near (S : Base V) (h : ‖x-y‖ ≤ s) : y-s • U ≤ x ∧ x ≤ y+s • U := by
  obtain ⟨u,v⟩ := (S.order_norm _ s ((norm_nonneg _).trans h)).mp h
  exact ⟨by rw [sub_eq_add_neg,add_comm]; exact le_sub_iff_add_le.mp u,
    sub_le_iff_le_add'.mp v⟩

lemma nearNorm (h : ‖x-y‖ < s) : ‖x‖ ≤ ‖y‖ + s := by
  linarith [norm_sub_norm_le x y]

structure St (f : V → ℝ) : Prop where
  unit : f U = 1
  add : ∀ x y, f (x+y) = f x + f y
  smul : ∀ (t : ℝ) x, f (t • x) = t * f x
  mono : Monotone f

namespace St
variable {f g : V → ℝ} (h : St f)
include h
lemma zero : f 0 = 0 := by simpa only [zero_smul,zero_mul] using h.smul 0 U
lemma neg (x : V) : f (-x) = -f x := by simpa using h.smul (-1) x
lemma sub (x y : V) : f (x-y) = f x-f y := by rw [sub_eq_add_neg,h.add,h.neg,sub_eq_add_neg]
lemma pos (hx : 0 ≤ x) : 0 ≤ f x := h.zero.ge.trans (h.mono hx)
lemma eff (hx : E x) : f x ≤ 1 := (h.mono hx.2).trans_eq h.unit
lemma inorm (S : Base V) (x : V) : f x ≤ ‖x‖ := by
  simpa only [h.smul,h.unit,mul_one] using h.mono (S.le_norm x)
lemma near (S : Base V) (hxy : ‖x-y‖ < t) : f y-t < f x ∧ f x < f y+t := by
  have a := h.inorm S (x-y)
  have b := h.inorm S (y-x)
  rw [h.sub] at a
  rw [h.sub,norm_sub_rev] at b
  constructor <;> linarith
lemma average (k : St g) : St (fun x => (f x + g x)/2) := by
  constructor
  · simp only [h.unit,k.unit]; norm_num
  · intro x y; simp only [h.add,k.add]; ring
  · intro t x; simp only [h.smul,k.smul]; ring
  · intro x y le; exact div_le_div_of_nonneg_right (add_le_add (h.mono le) (k.mono le)) (by norm_num)
lemma pull (F : Iso V) (u : 0 < f (F.f U)) : St (fun x => f (F.f x)/f (F.f U)) := by
  constructor
  · exact div_self u.ne'
  · intro x y; simp only [map_add,h.add,add_div]
  · intro t x; simp only [map_smul,h.smul,mul_div_assoc]
  · intro x y le; exact div_le_div_of_nonneg_right (h.mono (F.mono le)) u.le
end St
end InfiniteReduction
end
