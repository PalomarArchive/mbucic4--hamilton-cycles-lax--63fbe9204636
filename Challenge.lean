module

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Data.Set.Card

public section

namespace HamiltonCycles

universe u

/-- Every finite connected vertex-transitive graph of sufficiently large degree has
a Hamilton cycle. The positive degree threshold is independent of the number of vertices. -/
theorem hamilton_cycles_of_large_degree :
    ∃ D : ℕ, 0 < D ∧ ∀ (V : Type u) [Finite V] [DecidableEq V] (G : SimpleGraph V),
      G.Connected →
      (∀ x y : V, ∃ φ : G ≃g G, φ x = y) →
      (∀ v : V, D ≤ (G.neighborSet v).ncard) →
      ∃ (v : V) (p : G.Walk v v), p.IsHamiltonianCycle := by
  sorry

end HamiltonCycles
