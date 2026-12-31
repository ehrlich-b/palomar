module

public import SequentialRules.Lib.Established

@[expose] public section


noncomputable section
open EuclideanJordan
namespace SequentialRules.ProofSupply

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]


-- prop:singular.
-- Evaluate the left-map limit at the fixed second effect.
theorem singular_luders_2 (P : SequentialProduct J) (b : J) (hb : IsEffect b) (a : J) (ha : IsEffect a)
    (x : ℕ → J) (hx : ∀ n, IsEffect (x n)) (ht : Filter.Tendsto x Filter.atTop (nhds a)) :
    Filter.Tendsto (fun n => P.sp (x n) b) Filter.atTop (nhds (P.sp a b)) := by
  have hxt : Filter.Tendsto (fun n => ouNorm (x n - a)) Filter.atTop (nhds 0) :=
    (SequentialRules.order_norm_topology x a).2 ht
  have hnonneg (z : J) : 0 ≤ ouNorm z := by
    unfold ouNorm
    exact Real.sInf_nonneg fun _ hr => hr.1
  have hout : Filter.Tendsto
      (fun n => ouNorm (P.sp (x n) b - P.sp a b)) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hbound⟩ := P.S2 b hb a ha ε hε
    have hin : ∀ᶠ n : ℕ in Filter.atTop, ouNorm (x n - a) < δ :=
      hxt.eventually (Iio_mem_nhds hδ)
    filter_upwards [hin] with n hn
    calc
      dist (ouNorm (P.sp (x n) b - P.sp a b)) 0 =
          |ouNorm (P.sp (x n) b - P.sp a b)| := by simp
      _ = ouNorm (P.sp (x n) b - P.sp a b) := abs_of_nonneg (hnonneg _)
      _ < ε := hbound (x n) (hx n) hn
  exact (SequentialRules.order_norm_topology (fun n => P.sp (x n) b) (P.sp a b)).1 hout

end SequentialRules.ProofSupply
