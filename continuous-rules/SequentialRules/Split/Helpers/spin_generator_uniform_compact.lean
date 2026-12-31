module

public import SequentialRules.PhysicsDefinitions


@[expose] public section

noncomputable section
open scoped BigOperators
open EuclideanJordan
namespace SequentialRules.Split.Helpers.Core

variable {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

theorem spin_generator_uniform_compact {d : ℕ} (O : sphere d × ℝ → (Vec d →L[ℝ] Vec d))
    (h : ∀ v : sphere d, ContinuousAt O (v, 0))
    (h0 : ∀ v : sphere d, O (v, 0) = ContinuousLinearMap.id ℝ (Vec d)) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ v t, |t| < δ →
      ‖O (v,t) - ContinuousLinearMap.id ℝ (Vec d)‖ < ε := by
  intro ε hε
  let I : Vec d →L[ℝ] Vec d := ContinuousLinearMap.id ℝ (Vec d)
  have hlocal : ∀ v : sphere d, ∃ U : Set (sphere d), ∃ V : Set ℝ,
      U ∈ nhds v ∧ V ∈ nhds (0 : ℝ) ∧ U ×ˢ V ⊆ O ⁻¹' Metric.ball I ε := by
    intro v
    have hopen : IsOpen (Metric.ball I ε) := Metric.isOpen_ball
    have hi : I ∈ Metric.ball I ε := Metric.mem_ball_self hε
    have hv : O (v, 0) ∈ Metric.ball I ε := by rw [h0 v]; exact hi
    rcases mem_nhds_prod_iff.mp ((h v).preimage_mem_nhds (hopen.mem_nhds hv)) with
      ⟨U, hU, V, hV, hUV⟩
    exact ⟨U, V, hU, hV, hUV⟩
  choose U V hU hV hUV using hlocal
  have hs : IsCompact (Set.univ : Set (sphere d)) := by
    rw [Subtype.isCompact_iff]
    simpa [Metric.sphere, dist_eq_norm] using (isCompact_sphere (0 : Vec d) 1)
  obtain ⟨fs, hfs⟩ := hs.elim_nhds_subcover' (fun v _ => U v) (fun v _ => hU v)
  have hVall : (⋂ v ∈ fs, V v) ∈ nhds (0 : ℝ) :=
    (Filter.biInter_finset_mem fs).2 fun v _ => hV v
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp hVall
  refine ⟨δ, hδ, ?_⟩
  intro v t ht
  obtain ⟨w, hwfs, hwv⟩ := Set.mem_iUnion₂.1 (hfs (by simp : v ∈ (Set.univ : Set (sphere d))))
  have htball : t ∈ Metric.ball (0 : ℝ) δ := by
    simpa [Metric.mem_ball, dist_eq_norm] using ht
  have htI : t ∈ ⋂ w ∈ fs, V w := hδsub htball
  have htV : t ∈ V w := Set.mem_iInter₂.1 htI w hwfs
  simpa [Metric.mem_ball, dist_eq_norm, I] using hUV w ⟨hwv, htV⟩


end SequentialRules.Split.Helpers.Core
