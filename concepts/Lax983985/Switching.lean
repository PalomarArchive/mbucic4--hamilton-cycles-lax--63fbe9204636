import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
---
title: Switches and their exterior paths
type: definition
---
A switch occupies a set of vertices called its site. Two disjoint paths
cover the site. One starts at $a$ and the other at $d$. A binary choice
decides which of the two remaining terminals is reached from $a$, and
the path from $d$ reaches the other one.

The exterior is a fixed subgraph on the same vertex set. It has degree
one at each terminal, zero at other vertices of a site, and two outside
the sites. Every vertex reaches a site by exterior edges. Two sites are
linked if an exterior path joins them, and these links connect the sites.

For a choice of one state at every site, the selected graph is the union
of the exterior and the chosen paths. Connectivity of this graph will
follow from the choice of states.
-/

open SimpleGraph
open scoped Classical
noncomputable section
namespace Lax983985.Switching

variable {V I : Type} {G : SimpleGraph V}

structure Switch (G : SimpleGraph V) where
  site : Set V
  a : V
  d : V
  mid : Bool → V
  left : ∀ b, G.Walk a (mid b)
  right : ∀ b, G.Walk d (mid (!b))
  left_path : ∀ b, (left b).IsPath
  right_path : ∀ b, (right b).IsPath
  left_ne : ∀ b, a ≠ mid b
  right_ne : ∀ b, d ≠ mid (!b)
  separate : ∀ b x, x ∈ (left b).support → x ∈ (right b).support → False
  cover : ∀ b x, x ∈ site ↔ x ∈ (left b).support ∨ x ∈ (right b).support

def Switch.terminal (S : Switch G) (x : V) : Prop :=
  x = S.a ∨ x = S.d ∨ ∃ b, x = S.mid b

def Switch.state (S : Switch G) (b : Bool) :=
  (S.left b).toSubgraph.spanningCoe ⊔ (S.right b).toSubgraph.spanningCoe

def Linked (S : I → Switch G) (E : SimpleGraph V) (i j : I) : Prop :=
  ∃ x ∈ (S i).site, ∃ y ∈ (S j).site, E.Reachable x y

structure Network (G : SimpleGraph V) (I : Type) where
  sw : I → Switch G
  ext : SimpleGraph V
  ext_le : ext ≤ G
  disjoint : ∀ i j x, x ∈ (sw i).site → x ∈ (sw j).site → i = j
  edge_disjoint : ∀ i b x y, ext.Adj x y → ¬ ((sw i).state b).Adj x y
  on_site : ∀ i x, x ∈ (sw i).site →
    (ext.neighborSet x).ncard = if (sw i).terminal x then 1 else 0
  off_site : ∀ x, (∀ i, x ∉ (sw i).site) → (ext.neighborSet x).ncard = 2
  meets : ∀ x, ∃ i, ∃ y ∈ (sw i).site, ext.Reachable x y
  links : ∀ i j, Relation.ReflTransGen (Linked sw ext) i j

def Network.factor (N : Network G I) (s : I → Bool) :=
  N.ext ⊔ ⨆ i, (N.sw i).state (s i)

end Lax983985.Switching
end
