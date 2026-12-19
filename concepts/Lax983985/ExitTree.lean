import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card

/-!
---
title: Joining the groups without reusing an exit
type: lemma
---
Each potential path has two exits, and each exit belongs to a group.
The path induces an edge between the corresponding groups. There may
be loops and parallel edges. Suppose the paths can be partitioned
into $20D$ connected spanning families, with $D\geq 1$, and each
exit occurs in at most $4D$ paths.

We can select a spanning tree of the groups using each exit at most
once. Connectivity is tested by two-colourings. A colouring constant
along all selected edges must be constant everywhere. Each tree edge
is indispensable for connecting its own ends.
-/

open Finset
open scoped Classical
noncomputable section
namespace Lax983985.ExitTree

variable {E K X : Type}

def joined (l r : E → K) (A : Finset E) (u v : K) :=
  ∀ b : K → Bool, (∀ e ∈ A, b (l e) = b (r e)) → b u = b v

def connected (l r : E → K) (A : Finset E) := ∀ u v, joined l r A u v

def tree (l r : E → K) (A : Finset E) :=
  connected l r A ∧ ∀ e ∈ A, ¬ joined l r (A.erase e) (l e) (r e)

def ends (l r : E → X) (e : E) : Finset X := {l e, r e}

axiom select :
    ∀ (E X K : Type) [Fintype E] (D : ℕ) (l r : E → X) (g : X → K),
      1 ≤ D → ∀ owner : E → Fin (20*D),
      (∀ i, connected (g ∘ l) (g ∘ r) (univ.filter fun e => owner e = i)) →
      (∀ x, (univ.filter fun e => x ∈ ends l r e).card ≤ 4*D) →
      ∃ A, tree (g ∘ l) (g ∘ r) A ∧ (∀ e ∈ A, l e ≠ r e) ∧
        ∀ e ∈ A, ∀ f ∈ A, e ≠ f → Disjoint (ends l r e) (ends l r f)

end Lax983985.ExitTree
end
