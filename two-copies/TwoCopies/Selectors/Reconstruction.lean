module

public import TwoCopies.Selectors.AtomicStates
public import TwoCopies.Selectors.ConeJordan

@[expose] public section

/-! Reconstruct the algebra using positive left extensions in the given order norm. -/

noncomputable section
open scoped BigOperators Polynomial Topology
open Filter EuclideanJordan

namespace TwoCopies.Selectors.Reconstruction

/-- Reconstruct from the same Archimedean and norm bounds as the public theorem. -/
theorem vdw_reconstruction {V : Type} [OrderUnitSpace V] [FiniteDimensional ℝ V]
    (harch : ArchimedeanCone V) (hnorm : OrderNorm V) (P : OrderProduct V) :
    ∃ A : Object, ∃ e : V ≃ₗ[ℝ] A.V, e (orderUnit V) = 1 ∧ ∀ x, 0 ≤ x ↔ Positive (e x) := by
  have hext := Selectors.positive_left_extensions_of_orderNorm hnorm P
  have hresolution := sharp_spectral_resolution P harch hnorm hext
  have hhom := spectral_homogeneity P hext hresolution
  obtain ⟨ω, hpos, hunit, hsymm, horth⟩ :=
    symmetric_atomic_states P harch hnorm hresolution hhom
  exact koecher_vinberg harch hnorm hhom
    (atomic_states_self_duality P hresolution ω hpos hunit hsymm horth)

end TwoCopies.Selectors.Reconstruction
