module

public import SequentialRules.AssemblyTypes

@[expose] public section


/-! Central direct decompositions for restriction and assembly of sequential products. -/

open EuclideanJordan
namespace SequentialRules

/-- A finite direct decomposition as a unital Jordan algebra. The central summand
units are the inverse images of the individual coordinate units. The blocks may
themselves be decomposable, and the index set may be empty. -/
structure CentralDecomposition (J : Type) [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    [EuclideanJordanAlgebra J] where
  n : ℕ
  blocks : Fin n → Object
  equiv : J ≃ₗ[ℝ] (∀ i, (blocks i).V)
  unit : ∀ i, equiv 1 i = 1
  mul : ∀ x y i, equiv (x*y) i = equiv x i * equiv y i

/-- Forget simplicity while keeping the given coordinates. -/
def Decomposition.toCentral {J : Type} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    [EuclideanJordanAlgebra J] (D : Decomposition J) : CentralDecomposition J :=
  ⟨D.n, D.blocks, D.equiv, D.unit, D.mul⟩

end SequentialRules
