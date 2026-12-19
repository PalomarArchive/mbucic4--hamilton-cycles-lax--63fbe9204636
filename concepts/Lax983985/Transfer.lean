import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Data.Real.Basic

/-!
---
title: Transferring paths through a layer
type: lemma
---
For each source and target prescribe a probability distribution on
possible points of entry and exit in a graph of maximum degree at
most $j$. Scale the target loads by $\lambda\in[0,1]$. Assume the
combined load is at most one half at every vertex. Across any cut,
the excess of source load over scaled target load on one side is at
most the number of crossing edges divided by $2j$.

Then every source can be paired with a distinct target by
vertex-disjoint paths. Each path begins and ends in the prescribed
supports. The pairing itself is free.
-/

open Finset
open scoped Classical
noncomputable section
namespace Lax983985.Transfer

variable {X Y V : Type} [Fintype X] [Fintype Y] [Fintype V]

def boundary (H : SimpleGraph V) (R : Finset V) : ℝ :=
  ∑ v ∈ Rᶜ, ((H.neighborSet v ∩ (R : Set V)).ncard : ℝ)

def load (p : X → V → ℝ) (v : V) := ∑ x, p x v

structure Conditions (H : SimpleGraph V) (p : X → V → ℝ) (q : Y → V → ℝ)
    (j t : ℝ) : Prop where
  positive : 0 < j
  scale : 0 ≤ t ∧ t ≤ 1
  degree : ∀ v, ((H.neighborSet v).ncard : ℝ) ≤ j
  pn : ∀ x v, 0 ≤ p x v
  qn : ∀ y v, 0 ≤ q y v
  pt : ∀ x, ∑ v, p x v = 1
  qt : ∀ y, ∑ v, q y v = 1
  capacity : ∀ v, load p v + t * load q v ≤ 1/2
  cut : ∀ R : Finset V, (∑ v ∈ R, load p v) - (∑ v ∈ R, t * load q v) ≤
    boundary H R / (2*j)

axiom disjoint_paths :
    ∀ (X Y V : Type) [Fintype X] [Fintype Y] [Fintype V]
      (H : SimpleGraph V) (p : X → V → ℝ) (q : Y → V → ℝ) (j t : ℝ),
      Conditions H p q j t →
      ∃ (y : X → Y) (S : X → Set V), Function.Injective y ∧
        (∀ x x', x ≠ x' → Disjoint (S x) (S x')) ∧
        ∀ x, ∃ a b : S x, 0 < p x a ∧ 0 < q (y x) b ∧
          ∃ w : (H.induce (S x)).Walk a b, w.IsPath

end Lax983985.Transfer
end
