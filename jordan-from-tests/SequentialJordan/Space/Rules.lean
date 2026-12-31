/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Ehrlich
-/
module

public import SequentialJordan.Space.Interval

/-!
# Rules for a product on an effect algebra

`Rules p` lists the algebraic laws that the proof uses, and `Sigma p` the laws about decreasing sequences.
It asks for infima of decreasing sequences, that `p a ·` keeps them, and that commutation passes to them.
-/

@[expose] public section

universe uOct
open TauCeti TauCeti.EffectAlgebra TauCeti.SequentialEffectAlgebra
noncomputable section
namespace Bridge
variable {E : Type uOct} [EffectAlgebra E]
def Comm (p : E → E → E) (a b : E) := p a b = p b a
def DownCC (p : E → E → E) :=
  ∀ (f : ℕ → E) (x b : E), Desc f → Infimum f x → (∀ n, Comm p b (f n)) → Comm p b x
def Normal (p : E → E → E) :=
  ∀ (f : ℕ → E) (x b : E), Desc f → Infimum f x →
    Infimum (fun n => p b (f n)) (p b x)

/-- The three decreasing-sequence clauses of Definition 2.3. -/
structure Sigma (p : E → E → E) : Prop where
  infs : CountableInf E
  normal : Normal p
  closed : DownCC p

/-- The algebraic laws used. That what commutes with `a` and `b` commutes with `p a b` isn't needed. -/
structure Rules (p : E → E → E) : Prop where
  add : ∀ (a : E) {b c d}, Sum b c d → Sum (p a b) (p a c) (p a d)
  unit : ∀ a, p 1 a = a
  vanish : ∀ {a b}, p a b = 0 → p b a = 0
  compl : ∀ {a b}, Comm p a b → Comm p a (orthocompl b)
  assoc : ∀ {a b} (c : E), Comm p a b → p a (p b c) = p (p a b) c
  plus : ∀ {a b c d}, Sum b c d → Comm p a b → Comm p a c → Comm p a d

theorem printedRules (X : Type uOct) [SequentialEffectAlgebra X] : Rules (seqProd (E:=X)) where
  add a {b c d} h := by
    obtain ⟨g,rfl⟩ := h
    exact ⟨_,(seqProd_oplus a g).symm⟩
  unit := one_seqProd
  vanish := seqProd_eq_zero_symm
  compl := seqProd_orthocompl_comm
  assoc c h := seqProd_assoc_of_comm c h
  plus h i j := by
    obtain ⟨g,rfl⟩ := h
    exact seqProd_comm_oplus g i j

def Inc (f : ℕ → E) := ∀ n, le (f n) (f (n+1))
def Supremum (f : ℕ → E) (x : E) :=
  (∀ n, le (f n) x) ∧ ∀ z, (∀ n, le (f n) z) → le x z
lemma flip {x y : E} : le (orthocompl x) (orthocompl y) ↔ le y x := by
  refine ⟨fun h => ?_,orthocompl_le_orthocompl⟩
  simpa only [orthocompl_orthocompl] using orthocompl_le_orthocompl h
lemma swap {x y : E} : le (orthocompl x) y ↔ le (orthocompl y) x := by
  simpa only [orthocompl_orthocompl] using (flip (x:=x) (y:=orthocompl y))
lemma swap' {x y : E} : le x (orthocompl y) ↔ le y (orthocompl x) := by
  simpa only [orthocompl_orthocompl] using (flip (x:=orthocompl x) (y:=y))
theorem rise (sc : CountableInf E) (f : ℕ → E) (h : Inc f) : ∃ x, Supremum f x := by
  obtain ⟨x,p,q⟩ := sc (fun i => orthocompl (f i)) (fun i => flip.mpr (h i))
  exact ⟨orthocompl x,fun i => swap'.mp (p i),fun z hz => swap.mpr
    (q (orthocompl z) (fun i => flip.mpr (hz i)))⟩
theorem rise_cc {p : E → E → E} (R : Rules p) (cc : DownCC p) (f : ℕ → E)
    (x b : E) (h : Inc f) (s : Supremum f x) (g : ∀ n, Comm p b (f n)) : Comm p b x := by
  have k : Infimum (fun i => orthocompl (f i)) (orthocompl x) :=
    ⟨fun i => flip.mpr (s.1 i), fun z hz => swap'.mpr (s.2 _ (fun i => swap'.mp (hz i)))⟩
  have d : Desc (fun i => orthocompl (f i)) := fun i => flip.mpr (h i)
  simpa only [orthocompl_orthocompl] using R.compl (cc _ _ b d k (fun i => R.compl (g i)))
end Bridge
