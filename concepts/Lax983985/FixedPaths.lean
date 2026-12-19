import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
---
title: Fixed paths act as a partial permutation
type: lemma
---
Suppose the vertices used by a path system have degree two, except
for specified ends of degree one. Delete any collection of edges.
An exposed end now has at most one other exposed end in its component.

One may therefore follow an entire fixed stretch as a single move.
Reversing a stretch gives the same uniqueness in the other direction.
This controls the contribution of fixed paths when counting returns.
-/

open Finset
open scoped Classical
noncomputable section
namespace Lax983985.FixedPaths

def stretch {V : Type} (H : SimpleGraph V) (x y : V) :=
  (H.neighborSet x).ncard ≤ 1 ∧ (H.neighborSet y).ncard ≤ 1 ∧
  x ≠ y ∧ H.Reachable x y

axiom unique_end :
    ∀ (V : Type) [Fintype V] (G H : SimpleGraph V) (A B : Finset V),
      B ⊆ A → (∀ x, (G.neighborSet x).ncard =
        if x ∈ B then 1 else if x ∈ A then 2 else 0) →
      H ≤ G → ∀ x y z, stretch H x y → stretch H x z → y = z

end Lax983985.FixedPaths
end
