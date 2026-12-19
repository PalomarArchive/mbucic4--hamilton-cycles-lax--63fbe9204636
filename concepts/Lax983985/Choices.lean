import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.Pi

/-!
---
title: Avoiding bad events with independent choices
type: lemma
---
Give each independent choice $i$ a budget $\eta_i \leq 1/2$.
Each bad event depends only on its specified nonempty set of choices.
Charge its probability, multiplied by the exponential of twice the
sum of their budgets, to each of those choices. If no budget is
exceeded, some outcome of positive probability avoids all bad events.

Different choices can have different budgets. This allows the same
estimate to handle the cut tests, the marks and the decisions on cycles.
-/

open Finset
open scoped Classical
noncomputable section
namespace Lax983985.Choices

variable {I : Type} {Q : I → Type}

def reads (S : Finset I) (A : (∀ i, Q i) → Prop) :=
  ∀ x y, (∀ i ∈ S, x i = y i) → (A x ↔ A y)

variable [Fintype I] [∀ i, Fintype (Q i)]

def mass (p : (i : I) → Q i → ℝ) (x : (i : I) → Q i) :=
  ∏ i, p i (x i)

def prob (p : (i : I) → Q i → ℝ) (A : (∀ i, Q i) → Prop) :=
  ∑ x, if A x then mass p x else 0

axiom avoid :
    ∀ (B I : Type) [Fintype B] (Q : I → Type) [Fintype I] [∀ i, Fintype (Q i)]
      (p : (i : I) → Q i → ℝ), (∀ i, (∀ a, 0 ≤ p i a) ∧ ∑ a, p i a = 1) →
      ∀ (bad : B → (∀ i, Q i) → Prop) (uses : B → Finset I),
      (∀ b, reads (uses b) (bad b)) → (∀ b, (uses b).Nonempty) →
      ∀ η : I → ℝ, (∀ i, η i ≤ 1/2) →
      (∀ i, (∑ b : B, if i ∈ uses b then
        prob p (bad b) * Real.exp (2 * ∑ j ∈ uses b, η j) else 0) ≤ η i) →
      ∃ x, 0 < mass p x ∧ ∀ b, ¬ bad b x

end Lax983985.Choices
end
