module

public import SequentialRules.Omnibus.Components

@[expose] public section


noncomputable section
open EuclideanJordan Filter
namespace SequentialRules

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

namespace CentralDecomposition

open Omnibus
variable (D : CentralDecomposition J)

/-- Assemble a family by transporting the pointwise operations. -/
def assemble (R : ∀ i, SequentialProduct (D.blocks i).V) : SequentialProduct J := by
  let f (a b : J) := D.equiv.symm (fun i => (R i).sp (D.equiv a i) (D.equiv b i))
  have eval (a b : J) (i : Fin D.n) :
      D.equiv (f a b) i = (R i).sp (D.equiv a i) (D.equiv b i) := by simp [f]
  have eff {a} (ha : IsEffect a) := (effect_iff D a).mp ha
  have compat {a b} (h : Compatible f a b) (i : Fin D.n) :
      Compatible (R i).sp (D.equiv a i) (D.equiv b i) :=
    (eval a b i).symm.trans ((congrArg (fun x => D.equiv x i) h).trans (eval b a i))
  refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb
    apply (effect_iff D _).mpr
    intro i
    rw [eval]
    exact (R i).closed _ _ (eff ha i) (eff hb i)
  · intro a b c ha hb hc hbc
    apply D.equiv.injective
    funext i
    simp only [eval, map_add, Pi.add_apply]
    exact (R i).S1 _ _ _ (eff ha i) (eff hb i) (eff hc i)
      (by simpa only [map_add, Pi.add_apply] using eff hbc i)
  · intro b hb a ha
    apply order_continuity (fun x => f x b) a
    intro x hx ht
    have lim := tendsto_pi_nhds.mp ((D.equiv.continuous_of_finiteDimensional.tendsto a).comp ht)
    apply (D.equiv.symm.continuous_of_finiteDimensional.tendsto _).comp
      (f := fun n i => (R i).sp (D.equiv (x n) i) (D.equiv b i))
    exact tendsto_pi_nhds.mpr fun i => ProofSupply.singular_luders_2 (R i) _ (eff hb i)
      _ (eff ha i) _ (fun n => eff (hx n) i) (lim i)
  · intro a ha
    apply D.equiv.injective
    funext i
    rw [eval, D.unit, (R i).S3 _ (eff ha i)]
  · intro a b ha hb h
    apply D.equiv.injective
    funext i
    rw [eval, map_zero, Pi.zero_apply]
    exact (R i).S4 _ _ (eff ha i) (eff hb i)
      (by rw [← eval, h, map_zero, Pi.zero_apply])
  · intro a b c ha hb hc hab
    apply D.equiv.injective
    funext i
    simp only [eval]
    exact (R i).S5 _ _ _ (eff ha i) (eff hb i) (eff hc i) (compat hab i)
  · intro a b ha hb hab
    apply D.equiv.injective
    funext i
    simp only [eval, map_sub, Pi.sub_apply, D.unit]
    exact (R i).S6_compl _ _ (eff ha i) (eff hb i) (compat hab i)
  · intro a b c ha hb hc hbc hab hac
    apply D.equiv.injective
    funext i
    simp only [eval, map_add, Pi.add_apply]
    exact (R i).S6_sum _ _ _ (eff ha i) (eff hb i) (eff hc i)
      (by simpa only [map_add, Pi.add_apply] using eff hbc i) (compat hab i) (compat hac i)
  · intro a b c ha hb hc hab hac
    apply D.equiv.injective
    funext i
    simp only [eval]
    exact (R i).S7 _ _ _ (eff ha i) (eff hb i) (eff hc i) (compat hab i) (compat hac i)

def coord (a : Effects J) (i : Fin D.n) : Effects (D.blocks i).V :=
  ⟨D.equiv a.val i, (effect_iff D _).mp a.property i⟩

omit [FiniteDimensional ℝ J] in
theorem coord_surjective (i : Fin D.n) : Function.Surjective (fun a => coord D a i) :=
  fun x => ⟨⟨incl D i x.val, incl_effect D i x.property⟩, Subtype.ext (here D i x.val)⟩

/-- Restriction is bijective on effect-level products, with inverse given by assembly. -/
theorem componentwise :
    ∃ e : ProductSpace J ≃ (∀ i, ProductSpace (D.blocks i).V),
      ∀ P a b i, D.equiv (P.val a b).val i = ((e P i).val (coord D a i) (coord D b i)).val := by
  let G (P : ProductSpace J) (R : ∀ i, ProductSpace (D.blocks i).V) :=
    ∀ a b i, D.equiv (P.val a b).val i = ((R i).val (coord D a i) (coord D b i)).val
  apply graph_equiv G
  · intro P
    obtain ⟨S, hS⟩ := P.property
    have h : G P (fun i => onEffects (restrict D S i)) := by
      intro a b i
      rw [hS]
      exact restrict_spec D S i _ _ a.property b.property
    refine ⟨_, h, ?_⟩
    intro R hR
    funext i
    apply product_ext
    intro x y
    obtain ⟨a, rfl⟩ := coord_surjective D i x
    obtain ⟨b, rfl⟩ := coord_surjective D i y
    exact (hR a b i).symm.trans (h a b i)
  · intro R
    choose S hS using fun i => (R i).property
    refine ⟨onEffects (assemble D S), ?_⟩
    intro a b i
    rw [hS]
    change D.equiv (D.equiv.symm (fun j => (S j).sp (D.equiv a.val j) (D.equiv b.val j))) i = _
    rw [D.equiv.apply_symm_apply]
    rfl
  · intro P Q R hP hQ
    exact product_ext fun a b => D.equiv.injective (funext fun i =>
      (hP a b i).trans (hQ a b i).symm)

end CentralDecomposition

/-- Central decomposition (`prop:central`). The equivalence
restricts products to the given blocks and realizes every family of products.
Their embedded values sum to the original product, even for nonsimple blocks. -/
theorem central_general (D : CentralDecomposition J) :
    ∃ e : ProductSpace J ≃ (∀ i, ProductSpace (D.blocks i).V),
      ∀ P a b,
        (∀ i, D.equiv (P.val a b).val i = ((e P i).val (D.coord a i) (D.coord b i)).val) ∧
        (P.val a b).val = ∑ i, D.incl i ((e P i).val (D.coord a i) (D.coord b i)).val := by
  obtain ⟨e, he⟩ := D.componentwise
  refine ⟨e, fun P a b => ⟨he P a b, ?_⟩⟩
  apply D.equiv.injective
  rw [map_sum]
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · rw [D.here, he]
  · exact fun i _ hij => D.away i j (Ne.symm hij) _
  · simp

namespace Omnibus

variable (D : Decomposition J)

/-- Assemble products on the simple summands of a classification. -/
def assemble (R : ∀ i, SequentialProduct (D.blocks i).V) : SequentialProduct J :=
  D.toCentral.assemble R

def coord (a : Effects J) (i : Fin D.n) : Effects (D.blocks i).V :=
  D.toCentral.coord a i

omit [FiniteDimensional ℝ J] in
theorem coord_surjective (i : Fin D.n) : Function.Surjective (fun a => coord D a i) :=
  D.toCentral.coord_surjective i

/-- Restriction and assembly give a coordinatewise equivalence for the supplied
decomposition into simple blocks. -/
theorem componentwise :
    ∃ e : ProductSpace J ≃ (∀ i, ProductSpace (D.blocks i).V),
      ∀ P a b i, D.equiv (P.val a b).val i = ((e P i).val (coord D a i) (coord D b i)).val :=
  D.toCentral.componentwise

end Omnibus
end SequentialRules
