import Lax983985.ReturnTree
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
---
title: Opening the cycles into paths between roots
type: lemma
---
Suppose the cut links form a forest of paths whose ends are the
roots $Q$ and the positions $X$ in the vertices $U$ to be covered.
An uncut link joins its two positions. Each end of a cut link reaches
a root. The turns at the positions are available graph edges disjoint
from these paths.

Under the short-return, hitting and size hypotheses, the remaining
vertices can be covered by paths with endpoints precisely $Q$.
The conclusion records degrees and acyclicity on the original graph.
-/

open Finset
open scoped Classical
noncomputable section
namespace Lax983985.PathCover

variable {V X C : Type}

def need (U Q : Set V) (x : V) : ℕ := if x ∈ U then 2 else if x ∈ Q then 1 else 0

structure Forest (G : SimpleGraph V) (U Q : Set V) where
  paths : SimpleGraph V
  sub : paths ≤ G
  degree : ∀ x, (paths.neighborSet x).ncard = need U Q x
  acyclic : paths.IsAcyclic

structure Layout (S : Positions.System X C) (G : SimpleGraph V) (U Q : Set V) where
  pos : X ↪ V
  inside : ∀ x, pos x ∈ U
  disjoint : Disjoint U Q
  links : Forest G (U \ Set.range pos) (Q ∪ Set.range pos)
  cycle : ∀ x b, G.Adj (pos x) (pos (S.turn b x))
  free : ∀ x b, ¬links.paths.Adj (pos x) (pos (S.turn b x))
  cut : ∀ x, S.mark x → ∃ y ∈ Q, links.paths.Reachable (pos x) y
  whole : ∀ x, ¬S.mark x → links.paths.Reachable (pos x) (pos (S.link x))

axiom open_cycles :
    ∀ (X C V : Type) [Fintype X] [Fintype C] [Fintype V]
      (S : Positions.System X C) (G : SimpleGraph V) (U Q : Set V),
      Layout S G U Q → ∀ h : ℕ, 8 ≤ h → S.hits h →
      ReturnTree.distinctTurns S → ReturnTree.avoids S (32*h) → S.short h →
      Nonempty (Forest G U Q)

end Lax983985.PathCover
end
