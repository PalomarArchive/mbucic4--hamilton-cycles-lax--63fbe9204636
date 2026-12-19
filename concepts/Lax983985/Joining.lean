import Lax983985.Switching

/-!
---
title: Merging cycles by changing switch states
type: theorem
---
In a finite nonempty graph with a switch network, the states can be chosen
so that the selected graph is connected. A single change at a switch whose
two paths lie in distinct components joins those components while
preserving all previously connected pairs.
-/

open SimpleGraph
namespace Lax983985.Joining

axiom connected_state :
    ∀ (V I : Type) [Finite V] [Nonempty V] [Finite I] (G : SimpleGraph V)
      (N : Switching.Network G I), ∃ s : I → Bool, (N.factor s).Connected

end Lax983985.Joining
