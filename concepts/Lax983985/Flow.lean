import Mathlib.Analysis.SpecialFunctions.Exp

/-!
---
title: Signed flow from cut inequalities
type: lemma
---
Orient the edges of a finite network arbitrarily. An edge $e$ may
carry signed flow of absolute value at most $\delta J_e$. A prescribed
divergence can be realized exactly when its total on each set is
bounded in absolute value by the capacity of the cut.

The test functions are indicators. Testing the whole vertex set gives
the balance condition. In the bipartite layers the two shores have
opposite signs, so correcting a degree becomes a flow problem.
-/

open Finset
open scoped Classical
noncomputable section
namespace Lax983985.Flow

variable {V E : Type} [Fintype E]

def div (s t : E → V) (l : E → ℝ) (v : V) :=
  ∑ e, l e * ((if s e = v then 1 else 0) - (if t e = v then 1 else 0))

def cut (s t : E → V) (J : E → ℝ) (f : V → ℝ) :=
  ∑ e, J e * (f (s e) - f (t e)) ^ 2

axiom cut_criterion :
    ∀ (V E : Type) [Fintype E] [Fintype V] (s t : E → V)
      (h : V → ℝ) (J : E → ℝ) (δ : ℝ), (∀ e, 0 ≤ J e) → 0 ≤ δ →
      ((∃ l, div s t l = h ∧ ∀ e, |l e| ≤ δ * J e) ↔
       ∀ f : V → ℝ, (∀ v, f v = 0 ∨ f v = 1) →
         |∑ v, h v * f v| ≤ δ * cut s t J f)

end Lax983985.Flow
end
