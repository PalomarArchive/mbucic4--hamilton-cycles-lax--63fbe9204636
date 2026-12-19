import Lax983985.Switching

/-!
---
title: Building the switch network
type: theorem
---
Every finite connected vertex-transitive graph of sufficiently large
degree admits a switch network with finitely many sites. The exterior
links the sites and covers the vertices outside them. The states of
the switches are still free.
-/

open SimpleGraph
namespace Lax983985.Construction

axiom exists_network :
    ∃ d₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (d : ℕ),
      G.Connected → (∀ x y : V, ∃ φ : G ≃g G, φ x = y) →
      (∀ v : V, (G.neighborSet v).ncard = d) → d₀ ≤ d →
      ∃ (I : Type) (_ : Finite I), Nonempty (Switching.Network G I)

end Lax983985.Construction
