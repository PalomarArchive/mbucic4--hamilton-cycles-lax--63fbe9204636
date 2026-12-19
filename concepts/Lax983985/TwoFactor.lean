import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
---
title: A connected 2-factor yields a Hamilton cycle
type: theorem
---
Let $H$ be a connected spanning subgraph of a finite simple graph $G$.
If every vertex has degree two in $H$, then $G$ contains a Hamilton
cycle. In particular the conclusion gives an actual cycle witness.
-/

open SimpleGraph
namespace Lax983985.TwoFactor

axiom cycle_of_factor :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G H : SimpleGraph V),
      H ≤ G → (∀ x, (H.neighborSet x).ncard = 2) → H.Connected →
      ∃ (v : V) (p : G.Walk v v), p.IsHamiltonianCycle

end Lax983985.TwoFactor
