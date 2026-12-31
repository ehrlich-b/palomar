module

public import SequentialRules.AssemblyTypes

@[expose] public section


noncomputable section
open EuclideanJordan
namespace SequentialRules.Omnibus

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

/-- Forget arbitrary values of a product outside the effect interval. -/
def onEffects (P : SequentialProduct J) : ProductSpace J :=
  ⟨fun a b => ⟨P.sp a.val b.val, P.closed _ _ a.property b.property⟩, P, fun _ _ => rfl⟩

theorem product_ext {P R : ProductSpace J}
    (h : ∀ a b, (P.val a b).val = (R.val a b).val) : P = R :=
  Subtype.ext (funext fun a => funext fun b => Subtype.ext (h a b))

/-- Uniqueness on products, realization of parameters, and separation of products
give an equivalence with the specified graph. -/
theorem graph_equiv {X Y : Type} (G : X → Y → Prop)
    (unique : ∀ x, ∃! y, G x y) (realize : ∀ y, ∃ x, G x y)
    (separate : ∀ x x' y, G x y → G x' y → x = x') :
    ∃ e : X ≃ Y, ∀ x, G x (e x) := by
  choose f hf hu using unique
  have inj : Function.Injective f := fun x x' h =>
    separate x x' (f x') (h ▸ hf x) (hf x')
  have surj : Function.Surjective f := by
    intro y
    obtain ⟨x, h⟩ := realize y
    exact ⟨x, (hu x y h).symm⟩
  exact ⟨Equiv.ofBijective f ⟨inj, surj⟩, hf⟩

theorem complex_parameters {n : ℕ} (M : ComplexModel J n) (hn : 3 ≤ n)
    (classify : ∀ P : SequentialProduct J, ∃! t, Twist M t P.sp)
    (realize : ∀ t, ∃ P : SequentialProduct J, Twist M t P.sp) :
    ∃ e : ProductSpace J ≃ ℝ, ∀ P, ParamSpec (.complex n hn) M (e P) P := by
  apply graph_equiv (fun P t => ParamSpec (.complex n hn) M t P)
  · intro P
    obtain ⟨R, hR⟩ := P.property
    have spec (t : ℝ) : ParamSpec (.complex n hn) M t P ↔ Twist M t R.sp := by
      constructor
      · intro h a b ha hb
        rw [← hR ⟨a, ha⟩ ⟨b, hb⟩]
        exact h ⟨a, ha⟩ ⟨b, hb⟩
      · intro h a b
        rw [hR]
        exact h _ _ a.property b.property
    obtain ⟨t, ht, hu⟩ := classify R
    exact ⟨t, (spec t).mpr ht, fun s hs => hu s ((spec s).mp hs)⟩
  · intro t
    obtain ⟨P, h⟩ := realize t
    exact ⟨onEffects P, fun a b => h _ _ a.property b.property⟩
  · intro P R t hP hR
    exact product_ext fun a b => M.injective ((hP a b).trans (hR a b).symm)

end SequentialRules.Omnibus
