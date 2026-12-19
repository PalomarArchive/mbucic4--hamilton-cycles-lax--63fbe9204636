import Lax983985.Roots

/-!
---
title: Choosing the roots, reaching the switches and covering the rest
type: proposition
---
For sufficiently large degree there is a frame in the graph and a
cover of its unused vertices pairing the roots. The threshold is
independent of the number of vertices.

The difficulty is that the chosen roots determine the network and
hence the vertices left for the cover. Reserve vertices for the
network and keep one insertion in the cover unfinished. The cuts
determine the roots. After building the network, insert the unused
vertices of the reserve into the unfinished cover.
-/

open Finset
open scoped Classical
noncomputable section
namespace Lax983985.RootedCover

axiom exists_frame :
    ∃ d₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (d : ℕ),
      G.Connected → (∀ x y : V, ∃ φ : G ≃g G, φ x = y) →
      (∀ v : V, (G.neighborSet v).ncard = d) → d₀ ≤ d →
      ∃ (I : Type) (_ : Finite I) (F : Roots.Frame G I),
        Nonempty (Roots.Cover F.K F.unused F.roots)

end Lax983985.RootedCover
end
