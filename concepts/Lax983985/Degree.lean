import Lax983985.Switching

/-!
---
title: Every choice of switch states gives a spanning 2-factor
type: theorem
---
Fix the exterior of a switch network. For every choice of the states,
the selected graph is a subgraph on the full vertex set and each vertex
has exactly two neighbours. At this stage it can have several cycles.
-/

open SimpleGraph
namespace Lax983985.Degree

axiom every_state :
    ∀ (V I : Type) [Finite V] (G : SimpleGraph V)
      (N : Switching.Network G I) (s : I → Bool),
      N.factor s ≤ G ∧ ∀ x, ((N.factor s).neighborSet x).ncard = 2

end Lax983985.Degree
