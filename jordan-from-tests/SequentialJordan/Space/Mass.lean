/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import SequentialJordan.Space.Scaling

/-!
# The cone

`Mass E` consists of formal multiples `n • x` of effects, with two of them equal when they agree after
every large enough scaling down. It is a commutative cancellative monoid that contains `E`.
-/

@[expose] public section

universe uOct
open TauCeti TauCeti.EffectAlgebra Filter
noncomputable section
namespace Bridge
structure Label (E : Type uOct) where
  n : ℕ
  pos : 0 < n
  x : E

variable {E : Type uOct} [EffectAlgebra E] [Action E]
variable {r t B C : ℝ} {x y z : E}

def Label.eval (a : Label E) (B : ℝ) := s (a.n/B) a.x
omit [EffectAlgebra E] [Action E] in
lemma Label.hp (a : Label E) : (0:ℝ) < a.n := by exact_mod_cast a.pos
lemma rescale (x : E) (p : 0 ≤ r) (q : 0 < B) (h : r ≤ B) (k : B ≤ C) :
    s (B/C) (s (r/B) x) = s (r/C) x := by
  rw [s_mul (split q.le (q.trans_le k) k) (split p q h)]
  congr 1
  field_simp
lemma Label.grow (a : Label E) (h : (a.n:ℝ) ≤ B) (k : B ≤ C) :
    s (B/C) (a.eval B) = a.eval C :=
  rescale a.x a.hp.le (a.hp.trans_le h) h k
theorem budget (a b : Label E) (h : (a.n:ℝ) ≤ B) (g : (b.n:ℝ) ≤ B) (k : B ≤ C) :
    a.eval B = b.eval B ↔ a.eval C = b.eval C := by
  have q := a.hp.trans_le h
  rw [← a.grow h k,← b.grow g k]
  exact (inject (E:=E) (split q.le (q.trans_le k) k) (div_pos q (q.trans_le k))).eq_iff.symm

def same (E : Type uOct) [EffectAlgebra E] [Action E] : Setoid (Label E) where
  r a b := a.eval =ᶠ[atTop] b.eval
  iseqv := ⟨fun _ => EventuallyEq.rfl,fun h => h.symm,fun h g => h.trans g⟩
def Mass (E : Type uOct) [EffectAlgebra E] [Action E] := Quotient (same E)
namespace Mass
def put (a : Label E) : Mass E := Quotient.mk (same E) a
def rep (a : Mass E) : Label E := Quotient.out (s:=same E) a
def get (a : Mass E) := a.rep.eval
lemma put_rep (a : Mass E) : put a.rep = a := Quotient.out_eq (s:=same E) a
lemma get_put (a : Label E) : ∀ᶠ B in atTop, (put a).get B = a.eval B :=
  Quotient.exact (s:=same E) (put_rep (put a))
theorem put_eq (a b : Label E) (h : (a.n:ℝ) ≤ B) (g : (b.n:ℝ) ≤ B) :
    put a = put b ↔ a.eval B = b.eval B := by
  constructor
  · intro e
    have u : a.eval =ᶠ[atTop] b.eval := Quotient.exact (s:=same E) e
    obtain ⟨C,p,q⟩ := (u.and (eventually_ge_atTop B)).exists
    exact (budget a b h g q).mpr p
  · intro e
    apply Quotient.sound (s:=same E)
    exact (eventually_ge_atTop B).mono fun _ k => (budget a b h g k).mp e
lemma ext {a b : Mass E} (h : ∀ᶠ B in atTop, a.get B = b.get B) : a = b :=
  (put_rep a).symm.trans ((Quotient.sound (s:=same E) h).trans (put_rep b))
def inc (x : E) : Mass E := put ⟨1,by decide,x⟩
lemma get_inc (x : E) : ∀ᶠ B in atTop, (inc x).get B = s (1/B) x := by
  simpa only [Label.eval,Nat.cast_one,inc] using get_put (E:=E) ⟨1,by decide,x⟩
lemma inc_inj : Function.Injective (inc (E:=E)) := by
  intro x y h
  have e := (put_eq (E:=E) ⟨1,by decide,x⟩ ⟨1,by decide,y⟩ (B:=1)
    (by simp) (by simp)).mp h
  simpa [Label.eval] using e
instance : Zero (Mass E) := ⟨inc 0⟩
lemma get_zero : ∀ᶠ B in atTop, (0 : Mass E).get B = 0 := by
  filter_upwards [get_inc (0:E),eventually_ge_atTop (1:ℝ)] with B h k
  exact h.trans (s_null (split zero_le_one (zero_lt_one.trans_le k) k))

lemma combine (a b : Label E) :
    ∃ z : E, Sum (a.eval (↑(a.n+b.n))) (b.eval (↑(a.n+b.n))) z := by
  let C : ℝ := ↑(a.n+b.n)
  have p : (a.n:ℝ) ≤ C := by simp [C]
  have q : (b.n:ℝ) ≤ C := by simp [C]
  have t := a.hp.trans_le p
  have u := split a.hp.le t p
  have v := split b.hp.le t q
  have k : a.n/C + b.n/C ≤ 1 := by rw [← add_div]; exact (div_le_one t).mpr (by simp [C])
  obtain ⟨z,h,_⟩ := (s_add u v k (1:E)).down (s_mono u (le_one a.x)) (s_mono v (le_one b.x))
  exact ⟨z,h⟩

def plusLabel (a b : Label E) : Label E :=
  ⟨a.n+b.n,Nat.add_pos_left a.pos _,(combine a b).choose⟩
lemma eval_plus (a b : Label E) (h : (↑(a.n+b.n):ℝ) ≤ B) :
    Sum (a.eval B) (b.eval B) ((plusLabel a b).eval B) := by
  have p : (a.n:ℝ) ≤ ↑(a.n+b.n) := by simp
  have q : (b.n:ℝ) ≤ ↑(a.n+b.n) := by simp
  have t := a.hp.trans_le p
  have k := (combine a b).choose_spec.sc (split t.le (t.trans_le h) h)
  rw [a.grow p h,b.grow q h] at k
  exact k
instance : Add (Mass E) := ⟨fun a b => put (plusLabel a.rep b.rep)⟩
lemma get_add (a b : Mass E) : ∀ᶠ B in atTop, Sum (a.get B) (b.get B) ((a+b).get B) := by
  filter_upwards [get_put (plusLabel a.rep b.rep),
    eventually_ge_atTop (↑(a.rep.n+b.rep.n):ℝ)] with B e h
  rw [show (a+b).get B = _ from e]
  exact eval_plus _ _ h
theorem add_put (a b : Label E) : put a + put b = put (plusLabel a b) := by
  apply ext
  filter_upwards [get_add (put a) (put b),get_put a,get_put b,get_put (plusLabel a b),
    eventually_ge_atTop (↑(a.n+b.n):ℝ)] with B h i j k l
  rw [i,j] at h
  exact (h.uniq (eval_plus a b l)).trans k.symm

lemma comm (a b : Mass E) : a+b = b+a := by
  apply ext
  filter_upwards [get_add a b,get_add b a] with _ h g using h.symm.uniq g
lemma plus_zero (a : Mass E) : a+0 = a := by
  apply ext
  filter_upwards [get_add a 0,get_zero (E:=E)] with B h e
  rw [e] at h
  exact h.uniq ⟨_,oplus_zero _⟩
lemma assoc (a b c : Mass E) : a+b+c = a+(b+c) := by
  apply ext
  filter_upwards [get_add a b,get_add (a+b) c,get_add b c,get_add a (b+c)] with B p q r t
  obtain ⟨w,i,j⟩ := p.assoc q
  rw [i.uniq r] at j
  exact j.uniq t
instance : AddCommMonoid (Mass E) where
  add_assoc := assoc
  add_comm := comm
  zero_add a := (comm 0 a).trans (plus_zero a)
  add_zero := plus_zero
  nsmul := nsmulRec
lemma cancel (a b c : Mass E) (h : a+b = a+c) : b = c := by
  apply ext
  filter_upwards [get_add a b,get_add a c] with B p q
  rw [h] at p
  exact p.cancel q
instance : IsCancelAdd (Mass E) where
  add_left_cancel a := fun {b c} h => cancel a b c h
  add_right_cancel a := fun {b c} h => cancel a b c (by rwa [add_comm a,add_comm a])
theorem pointed {a b : Mass E} (e : a+b = 0) : a = 0 := by
  apply ext
  filter_upwards [get_add a b,get_zero (E:=E)] with B h t
  rw [e,t] at h
  obtain ⟨u,p⟩ := h
  exact ((oplus_eq_zero_iff u).mp p).1.trans t.symm

theorem inc_sum : inc x + inc y = inc z ↔ Sum x y z := by
  have g := (((get_add (inc x) (inc y)).and (get_inc x)).and (get_inc y)).and (get_inc z)
  constructor
  · intro e
    obtain ⟨B,⟨⟨⟨h,i⟩,j⟩,k⟩,l⟩ := (g.and (eventually_ge_atTop (1:ℝ))).exists
    rw [e,i,j,k] at h
    have p := zero_lt_one.trans_le l
    exact reflect_sum (split zero_le_one p l) (one_div_pos.mpr p) h
  · intro h
    apply ext
    filter_upwards [g,eventually_ge_atTop (1:ℝ)] with B m l
    obtain ⟨⟨⟨u,i⟩,j⟩,k⟩ := m
    rw [i,j] at u
    exact (u.uniq (h.sc (split zero_le_one (zero_lt_one.trans_le l) l))).trans k.symm

theorem below {a b : Mass E} (e : a+b = inc z) : ∃ x, inc x = a ∧ le x z := by
  obtain ⟨B,⟨h,i⟩,l⟩ := (((get_add a b).and (get_inc z)).and
    (eventually_ge_atTop (max 1 (a.rep.n:ℝ)))).exists
  obtain ⟨p,q⟩ := max_le_iff.mp l
  rw [e,i] at h
  have r := zero_lt_one.trans_le p
  obtain ⟨x,k,f⟩ := onto (split zero_le_one r p) (one_div_pos.mpr r) h.left
  refine ⟨x,?_,k⟩
  apply Eq.trans _ (put_rep a)
  apply (put_eq (B:=B) ⟨1,by decide,x⟩ a.rep (by simpa) q).mpr
  simpa only [get,Label.eval,Nat.cast_one] using f
end Mass
end Bridge
