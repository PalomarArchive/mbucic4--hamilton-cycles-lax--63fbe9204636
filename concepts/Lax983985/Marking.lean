import Lax983985.Choices

/-!
---
title: Marking links without competing for roots
type: lemma
---
A candidate link has a part at each end. Flag links independently
with probability $p$, then keep a flag only if no other flag uses
either part. A kept link will be cut, and its ends will be attached
to roots in those two parts.

Under the bounds below we can hit every prescribed list and still
avoid a second family of bad events. The parameter $H$ bounds the
number of links competing with each link, including itself. The
second family is allowed half the budget at each choice. It accounts
for the signed cut tests needed for the last insertion.
-/

open Finset
open scoped Classical
noncomputable section
namespace Lax983985.Marking

variable {I : Type} [Fintype I]

def touching (b : I → Bool → ℕ) (k : ℕ) := univ.filter fun i => ∃ s, b i s = k

def near (b : I → Bool → ℕ) (i : I) :=
  touching b (b i false) ∪ touching b (b i true)

def marked (b : I → Bool → ℕ) (x : I → Bool) : Set I :=
  {i | (∀ j ∈ ({i} : Finset I), x j = true) ∧
        ∀ j ∈ (near b i).erase i, x j = false}

def toss (p : ℝ) (_ : I) (a : Bool) := if a then p else 1-p

structure Rates (h H : ℕ) (p η : ℝ) : Prop where
  pos : 0 < p
  cap : p ≤ 1
  degree : 0 < H
  rare : p*H ≤ 1/2
  budget : η ≤ 1/2
  active : 0 ≤ η
  penalty : 64*η*H^2 ≤ p
  total : ((H*2^(h+1) : ℕ):ℝ) * (2 * Real.exp (-(2^(h/2):ℝ)*p/(32*H))) ≤ η/2

axiom hit_lists :
    ∀ (I B C : Type) [Fintype I] [Fintype B] [Fintype C]
      (p η : ℝ) (H h : ℕ) (b : I → Bool → ℕ),
      Rates h H p η → (∀ i, (near b i).card ≤ H) →
      (∀ i, b i false ≠ b i true) → ∀ s : B → Finset I,
      (∀ k, 2^(h/2) ≤ (s k).card) →
      (∀ i, (univ.filter fun k => i ∈ s k).card ≤ 2^(h+1)) →
      ∀ (bad : C → (I → Bool) → Prop) (uses : C → Finset I),
      (∀ c, Choices.reads (uses c) (bad c)) → (∀ c, (uses c).Nonempty) →
      (∀ i, (∑ c, if i ∈ uses c then
        Choices.prob (toss p) (bad c) * Real.exp (2*η*(uses c).card) else 0) ≤ η/2) →
      ∃ x : I → Bool, (∀ k, ∃ i ∈ s k, i ∈ marked b x) ∧
        Function.Injective (fun v : marked b x × Bool => b v.1.val v.2) ∧
        ∀ c, ¬ bad c x

end Lax983985.Marking
end
