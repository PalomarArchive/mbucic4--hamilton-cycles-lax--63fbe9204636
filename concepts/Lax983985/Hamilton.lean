import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
---
title: Hamilton cycles in vertex-transitive graphs of large degree
type: theorem
---
There is a natural number $d_0$ such that every finite connected simple
undirected vertex-transitive graph of minimum degree at least $d_0$
has a Hamilton cycle. The same threshold works for every graph order.

Vertex-transitivity means that an automorphism can carry any given vertex
to any other. The conclusion supplies a closed walk satisfying Mathlib's
Hamiltonian cycle predicate.

# Reading the proof

Choose the roots and the switch network together with paths covering
the remaining vertices. Any pairing of the roots completes the network.
Every assignment of switch states then gives a spanning graph of degree
two. A suitable assignment makes it connected and hence a single cycle.
-/

open SimpleGraph
namespace Lax983985.Hamilton

universe u

axiom hamilton_cycles :
    ∃ d₀ : ℕ, ∀ (V : Type u) [Finite V] [DecidableEq V] (G : SimpleGraph V),
      G.Connected → (∀ x y : V, ∃ φ : G ≃g G, φ x = y) →
      (∀ v : V, d₀ ≤ (G.neighborSet v).ncard) →
      ∃ (v : V) (p : G.Walk v v), p.IsHamiltonianCycle

end Lax983985.Hamilton
