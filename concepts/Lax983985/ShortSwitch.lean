import Lax983985.Switching
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
---
title: A short switch in a dense bipartite graph
type: lemma
---
There is an absolute positive integer $k$ such that every nonempty
bipartite graph on $n$ vertices with at least $kn$ edges contains a
switch on at most $1000\log^4(4n)$ vertices.

The bound is used inside small dense subgraphs. The size of a switch
limits how many candidate roots can compete for the same part.
-/

open Finset
open scoped Classical
noncomputable section
namespace Lax983985.ShortSwitch

axiom exists_short :
    ∃ k : ℕ, 0 < k ∧ ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      Nonempty V → G.IsBipartite → k * Fintype.card V ≤ G.edgeSet.ncard →
      ∃ S : Switching.Switch G,
        (S.site.ncard : ℝ) ≤ 1000 * Real.log (4 * (Fintype.card V : ℝ)) ^ 4

end Lax983985.ShortSwitch
end
