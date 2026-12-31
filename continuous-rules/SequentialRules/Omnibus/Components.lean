module

public import SequentialRules.CentralDecomposition
public import SequentialRules.Omnibus.Sharp
public import SequentialRules.Omnibus.Parameters

@[expose] public section


noncomputable section
open EuclideanJordan Filter
namespace SequentialRules

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

namespace Omnibus

/-- Sequential continuity suffices for the order-unit formulation of S2. -/
theorem order_continuity (f : J → J) (a : J)
    (hf : ∀ x : ℕ → J, (∀ n, IsEffect (x n)) → Tendsto x atTop (nhds a) →
      Tendsto (fun n => f (x n)) atTop (nhds (f a)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a', IsEffect a' → ouNorm (a' - a) < δ →
      ouNorm (f a' - f a) < ε := by
  by_contra! h
  choose x hx hδ he using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)
  have ht : Tendsto x atTop (nhds a) := by
    apply (order_norm_topology x a).mp
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun _ => Real.sInf_nonneg fun _ hr => hr.1) (fun n => (hδ n).le)
  have lim := (order_norm_topology _ _).mpr (hf x hx ht)
  obtain ⟨n, hn⟩ := (lim.eventually (Iio_mem_nhds hε)).exists
  exact (he n).not_gt hn

end Omnibus

namespace CentralDecomposition

open Omnibus
variable (D : CentralDecomposition J)

def incl (i : Fin D.n) : (D.blocks i).V →ₗ[ℝ] J :=
  D.equiv.symm.toLinearMap.comp (LinearMap.single ℝ (fun j => (D.blocks j).V) i)

omit [FiniteDimensional ℝ J] in
theorem here (i : Fin D.n) (x : (D.blocks i).V) : D.equiv (incl D i x) i = x := by
  simp [incl]

omit [FiniteDimensional ℝ J] in
theorem away (i j : Fin D.n) (h : j ≠ i) (x : (D.blocks i).V) :
    D.equiv (incl D i x) j = 0 := by
  simp [incl, h]

omit [FiniteDimensional ℝ J] in
theorem positive_iff (x : J) : Positive x ↔ ∀ i, Positive (D.equiv x i) := by
  constructor
  · rintro ⟨y, rfl⟩ i
    exact ⟨D.equiv y i, (D.mul y y i).symm⟩
  · intro h
    choose y hy using h
    refine ⟨D.equiv.symm y, D.equiv.injective ?_⟩
    funext i
    rw [D.mul, D.equiv.apply_symm_apply, hy]

omit [FiniteDimensional ℝ J] in
theorem effect_iff (x : J) : IsEffect x ↔ ∀ i, IsEffect (D.equiv x i) := by
  simp only [IsEffect, Below, positive_iff D, map_sub, Pi.sub_apply, D.unit, forall_and]

omit [FiniteDimensional ℝ J] in
theorem incl_effect (i : Fin D.n) {x : (D.blocks i).V} (hx : IsEffect x) :
    IsEffect (incl D i x) := by
  apply (effect_iff D _).mpr
  intro j
  by_cases h : j = i
  · subst j
    rwa [here]
  · rw [away D i j h]
    exact idem_effect (by simp [Idempotent])

omit [FiniteDimensional ℝ J] in
theorem incl_idem (i : Fin D.n) : Idempotent (incl D i 1) := by
  apply D.equiv.injective
  funext j
  rw [D.mul]
  by_cases h : j = i
  · subst j
    rw [here, EuclideanJordanAlgebra.one_mul]
  · rw [away D i j h, zero_mul]

/-- Compression by a block unit is the coordinate projection. -/
theorem project (P : SequentialProduct J) (i : Fin D.n) (x : J) (hx : IsEffect x) :
    P.sp (incl D i 1) x = incl D i (D.equiv x i) := by
  rw [compression P _ _ (incl_idem D i) hx, Q]
  apply D.equiv.injective
  funext j
  simp only [map_sub, Pi.sub_apply, map_smul, Pi.smul_apply, D.mul]
  by_cases h : j = i
  · subst j
    simp only [here, EuclideanJordanAlgebra.one_mul, two_smul, add_sub_cancel_right]
  · simp [away D i j h]

theorem project_compl (P : SequentialProduct J) (i : Fin D.n) (x : J) (hx : IsEffect x) :
    P.sp (1 - incl D i 1) x = x - incl D i (D.equiv x i) := by
  rw [compression P _ _ (compl_idem (incl_idem D i)) hx, Q]
  apply D.equiv.injective
  funext j
  simp only [map_sub, Pi.sub_apply, map_smul, Pi.smul_apply, D.mul, D.unit]
  by_cases h : j = i
  · subst j
    simp [here]
  · simp [away D i j h, EuclideanJordanAlgebra.one_mul, two_smul]

theorem block_compatible (P : SequentialProduct J) (i : Fin D.n) (x : J) (hx : IsEffect x) :
    Compatible P.sp (incl D i 1) x := by
  let p := incl D i 1
  let a := incl D i (D.equiv x i)
  have hp : IsEffect p := idem_effect (incl_idem D i)
  have hq : IsEffect (1 - p) := idem_effect (compl_idem (incl_idem D i))
  have ha : IsEffect a := incl_effect D i ((effect_iff D x).mp hx i)
  have hb : IsEffect (x - a) := project_compl D P i x hx ▸ P.closed _ _ hq hx
  have hqa : P.sp (1 - p) a = 0 := by
    rw [project_compl D P i a ha, show D.equiv a i = D.equiv x i from here D i _]
    exact sub_self a
  have hpa : Compatible P.sp p a := by
    have h := P.S6_compl _ _ ha hq ((P.S4 _ _ hq ha hqa).trans hqa.symm)
    rw [sub_sub_cancel] at h
    exact Eq.symm h
  have hpb : P.sp p (x - a) = 0 := by
    rw [project D P i _ hb, map_sub, Pi.sub_apply, show D.equiv a i = _ from here D i _,
      sub_self, map_zero]
  have hsum : a + (x - a) = x := by abel
  have h := P.S6_sum p a (x - a) hp ha hb (hsum.symm ▸ hx) hpa
    (hpb.trans (P.S4 _ _ hp hb hpb).symm)
  rwa [hsum] at h

/-- The product of the two restrictions is exactly the restriction of the product. -/
theorem local_product (P : SequentialProduct J) (i : Fin D.n)
    (a b : J) (ha : IsEffect a) (hb : IsEffect b) :
    P.sp (incl D i (D.equiv a i)) (incl D i (D.equiv b i)) =
      incl D i (D.equiv (P.sp a b) i) := by
  let p := incl D i 1
  have hp : IsEffect p := idem_effect (incl_idem D i)
  have h := block_compatible D P i a ha
  have hp' : P.sp p p = p := by rw [project D P i p hp, show D.equiv p i = 1 from here D i 1]
  have hc : Compatible P.sp p (P.sp p a) := P.S7 _ _ _ hp hp ha rfl h
  have he := P.S5 p p a hp hp ha rfl
  rw [hp'] at he
  rw [← project D P i a ha, ← project D P i b hb, ← project D P i _ (P.closed _ _ ha hb),
    P.S5 p a b hp ha hb h, P.S5 _ p b (P.closed p a hp ha) hp hb (Eq.symm hc),
    ← show P.sp p (P.sp p a) = _ from hc, he]

/-- Restrict a product to the ideal supported in one coordinate. The complement
in this ideal differs from the ambient complement, so S6 uses locality. -/
def restrict (P : SequentialProduct J) (i : Fin D.n) :
    SequentialProduct (D.blocks i).V := by
  let u := incl D i
  let v := (LinearMap.proj i).comp D.equiv.toLinearMap
  let f := fun a b => v (P.sp (u a) (u b))
  have hu : Function.Injective u := Function.LeftInverse.injective (g := v) (here D i)
  have emb {x} (hx : IsEffect x) : IsEffect (u x) := incl_effect D i hx
  have closed {a b} (ha : IsEffect a) (hb : IsEffect b) : IsEffect (f a b) :=
    (effect_iff D _).mp (P.closed _ _ (emb ha) (emb hb)) i
  have lift {a b} (ha : IsEffect a) (hb : IsEffect b) :
      u (f a b) = P.sp (u a) (u b) := by
    change incl D i (D.equiv (P.sp (u a) (u b)) i) = _
    simpa only [here, u] using (local_product D P i _ _ (emb ha) (emb hb)).symm
  have compat {a b} (ha : IsEffect a) (hb : IsEffect b) (h : Compatible f a b) :
      Compatible P.sp (u a) (u b) :=
    (lift ha hb).symm.trans ((congrArg u h).trans (lift hb ha))
  refine ⟨f, fun _ _ => closed, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c ha hb hc hbc
    apply hu
    rw [lift ha hbc, map_add, map_add, lift ha hb, lift ha hc]
    exact P.S1 _ _ _ (emb ha) (emb hb) (emb hc) (by rw [← map_add]; exact emb hbc)
  · intro b hb a ha
    apply order_continuity (fun x => f x b) a
    intro x hx ht
    have lim := ProofSupply.singular_luders_2 P _ (emb hb) _ (emb ha) (fun n => u (x n))
      (fun n => emb (hx n)) ((u.continuous_of_finiteDimensional.tendsto a).comp ht)
    exact (v.continuous_of_finiteDimensional.tendsto _).comp lim
  · intro a ha
    apply hu
    rw [lift (idem_effect (EuclideanJordanAlgebra.one_mul _)) ha, project D P i _ (emb ha),
      show D.equiv (u a) i = a from here D i _]
  · intro a b ha hb hz
    apply hu
    rw [lift hb ha, map_zero]
    apply P.S4 _ _ (emb ha) (emb hb)
    rw [← lift ha hb, hz, map_zero]
  · intro a b c ha hb hc hab
    apply hu
    rw [lift ha (closed hb hc), lift (closed ha hb) hc, lift hb hc, lift ha hb]
    exact P.S5 _ _ _ (emb ha) (emb hb) (emb hc) (compat ha hb hab)
  · intro a b ha hb hab
    have he : IsEffect (1 - u b) :=
      ⟨(emb hb).2, by simpa only [Below, sub_sub_cancel] using (emb hb).1⟩
    have h := P.S6_compl _ _ (emb ha) (emb hb) (compat ha hb hab)
    have eq := (local_product D P i _ _ (emb ha) he).trans
      ((congrArg (fun x => incl D i (D.equiv x i)) h).trans
        (local_product D P i _ _ he (emb ha)).symm)
    simp only [u, map_sub, Pi.sub_apply, D.unit, here] at eq
    unfold Compatible f
    rw [map_sub]
    exact congrArg v eq
  · intro a b c ha hb hc hbc hab hac
    unfold Compatible
    apply hu
    rw [lift ha hbc, lift hbc ha, map_add]
    exact P.S6_sum _ _ _ (emb ha) (emb hb) (emb hc) (by rw [← map_add]; exact emb hbc)
      (compat ha hb hab) (compat ha hc hac)
  · intro a b c ha hb hc hab hac
    unfold Compatible
    apply hu
    rw [lift ha (closed hb hc), lift (closed hb hc) ha, lift hb hc]
    exact P.S7 _ _ _ (emb ha) (emb hb) (emb hc) (compat ha hb hab) (compat ha hc hac)

theorem restrict_spec (P : SequentialProduct J) (i : Fin D.n) (a b : J)
    (ha : IsEffect a) (hb : IsEffect b) :
    D.equiv (P.sp a b) i = (restrict D P i).sp (D.equiv a i) (D.equiv b i) := by
  change _ = D.equiv (P.sp (incl D i (D.equiv a i)) (incl D i (D.equiv b i))) i
  rw [local_product D P i a b ha hb, here]

end CentralDecomposition

namespace Omnibus

/- The simple-block interface specializes the same constructions used for
arbitrary central summands. -/
variable (D : Decomposition J)

def incl (i : Fin D.n) : (D.blocks i).V →ₗ[ℝ] J :=
  D.toCentral.incl i

omit [FiniteDimensional ℝ J] in
theorem here (i : Fin D.n) (x : (D.blocks i).V) : D.equiv (incl D i x) i = x :=
  D.toCentral.here i x

omit [FiniteDimensional ℝ J] in
theorem away (i j : Fin D.n) (h : j ≠ i) (x : (D.blocks i).V) :
    D.equiv (incl D i x) j = 0 :=
  D.toCentral.away i j h x

omit [FiniteDimensional ℝ J] in
theorem positive_iff (x : J) : Positive x ↔ ∀ i, Positive (D.equiv x i) :=
  D.toCentral.positive_iff x

omit [FiniteDimensional ℝ J] in
theorem effect_iff (x : J) : IsEffect x ↔ ∀ i, IsEffect (D.equiv x i) :=
  D.toCentral.effect_iff x

omit [FiniteDimensional ℝ J] in
theorem incl_effect (i : Fin D.n) {x : (D.blocks i).V} (hx : IsEffect x) :
    IsEffect (incl D i x) :=
  D.toCentral.incl_effect i hx

omit [FiniteDimensional ℝ J] in
theorem incl_idem (i : Fin D.n) : Idempotent (incl D i 1) :=
  D.toCentral.incl_idem i

theorem project (P : SequentialProduct J) (i : Fin D.n) (x : J) (hx : IsEffect x) :
    P.sp (incl D i 1) x = incl D i (D.equiv x i) :=
  D.toCentral.project P i x hx

theorem project_compl (P : SequentialProduct J) (i : Fin D.n) (x : J) (hx : IsEffect x) :
    P.sp (1 - incl D i 1) x = x - incl D i (D.equiv x i) :=
  D.toCentral.project_compl P i x hx

theorem block_compatible (P : SequentialProduct J) (i : Fin D.n) (x : J) (hx : IsEffect x) :
    Compatible P.sp (incl D i 1) x :=
  D.toCentral.block_compatible P i x hx

theorem local_product (P : SequentialProduct J) (i : Fin D.n)
    (a b : J) (ha : IsEffect a) (hb : IsEffect b) :
    P.sp (incl D i (D.equiv a i)) (incl D i (D.equiv b i)) =
      incl D i (D.equiv (P.sp a b) i) :=
  D.toCentral.local_product P i a b ha hb

def restrict (P : SequentialProduct J) (i : Fin D.n) :
    SequentialProduct (D.blocks i).V :=
  D.toCentral.restrict P i

theorem restrict_spec (P : SequentialProduct J) (i : Fin D.n) (a b : J)
    (ha : IsEffect a) (hb : IsEffect b) :
    D.equiv (P.sp a b) i = (restrict D P i).sp (D.equiv a i) (D.equiv b i) :=
  D.toCentral.restrict_spec P i a b ha hb

end Omnibus
end SequentialRules
