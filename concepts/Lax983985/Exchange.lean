import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card

/-!
---
title: Spanning sets with bounded conflicts
type: lemma
---
Let a finite set carry a matroid closure. Suppose there are $m>0$
pairwise disjoint spanning sets. Some pairs of elements conflict,
with at most $\Delta$ conflicts at each element. If $2\Delta\leq m$,
there is a spanning set containing no conflicting pair.

For the exit paths, elements are labelled edges. Two labels conflict
if the paths they describe would use the same exit.
-/

open Finset
open scoped Classical
noncomputable section
namespace Lax983985.Exchange

structure Closure (E : Type) where
  cl : Finset E → Finset E
  inc : ∀ A, A ⊆ cl A
  absorb : ∀ {A B}, A ⊆ cl B → cl A ⊆ cl B
  swap : ∀ {A e f}, e ∉ cl A → e ∈ cl (insert f A) → f ∈ cl (insert e A)

def spans {E : Type} (L : Closure E) (A : Finset E) := ∀ e, e ∈ L.cl A

axiom select :
    ∀ (E : Type) [Fintype E] (m Δ : ℕ) (L : Closure E)
      (N : E → Finset E) (P : Fin m → Finset E),
      (∀ {e f}, f ∈ N e → e ∈ N f) → (∀ e, e ∉ N e) →
      (∀ e, (N e).card ≤ Δ) → (∀ i, spans L (P i)) →
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) → 0 < m → 2*Δ ≤ m →
      ∃ A, (∀ e ∈ A, ∀ f ∈ A, f ∉ N e) ∧ spans L A

end Lax983985.Exchange
end
