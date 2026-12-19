import Lax983985.Switching

/-!
---
title: The fixed network and the roots of the remaining paths
type: definition
---
A frame consists of disjoint switches, the fixed edges leading to
the switches and joining their exits, and a graph $K$ of allowed
edges for the remaining paths. The unused vertices require two more
edges each, and each root requires one. The fixed edges already
connect the sites by a chain of links.

A cover uses allowed edges with the prescribed degrees and connects
every unused vertex to a root. This excludes a closed component
disjoint from the roots. There is no constraint on which roots are
paired.
-/

open Finset
open scoped Classical
noncomputable section
namespace Lax983985.Roots

open Switching
variable {V : Type}

def need (U Q : Set V) (x : V) : ℕ :=
  if x ∈ U then 2 else if x ∈ Q then 1 else 0

structure Cover (K : SimpleGraph V) (U Q : Set V) where
  paths : SimpleGraph V
  allowed : paths ≤ K
  degree : ∀ x, (paths.neighborSet x).ncard = need U Q x
  escapes : ∀ x ∈ U, ∃ y ∈ Q, paths.Reachable x y

structure Frame (G : SimpleGraph V) (I : Type) where
  sw : I → Switch G
  fixed : SimpleGraph V
  K : SimpleGraph V
  unused : Set V
  roots : Set V
  separate : Disjoint unused roots
  fixed_le : fixed ≤ G
  K_le : K ≤ G
  sites : ∀ i j x, x ∈ (sw i).site → x ∈ (sw j).site → i = j
  avoid : ∀ i b x y, (fixed ⊔ K).Adj x y → ¬ ((sw i).state b).Adj x y
  distinct : ∀ x y, fixed.Adj x y → ¬ K.Adj x y
  on_site : ∀ i x, x ∈ (sw i).site →
    (fixed.neighborSet x).ncard + need unused roots x = if (sw i).terminal x then 1 else 0
  off_site : ∀ x, (∀ i, x ∉ (sw i).site) →
    (fixed.neighborSet x).ncard + need unused roots x = 2
  access : ∀ x, x ∉ unused → ∃ i, ∃ y ∈ (sw i).site, fixed.Reachable x y
  exits : ∀ i j, Relation.ReflTransGen (Linked sw fixed) i j

end Lax983985.Roots
end
