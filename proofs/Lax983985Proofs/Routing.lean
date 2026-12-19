import Lax983985.Exchange
import Lax983985.ExitTree
import Lax983985.Transfer
import Lax983985.FixedPaths
import Lax983985.Marking
import Lax983985Proofs.Ingredients

open SimpleGraph Lax983985 Finset
open scoped Classical
namespace Lax983985Proofs.Results
noncomputable section

open Lax983985.Exchange in
/--
---
conclusion: Lax983985.Exchange.select
assumptions:
---
Starting from disjoint spanning sets, use the exchange property to
replace conflicting elements while preserving the span. The bound
on the number of conflicts guarantees enough available replacements.
-/
theorem select_spanning :
    ∀ (E : Type) [Fintype E] (m Δ : ℕ) (L : Closure E)
      (N : E → Finset E) (P : Fin m → Finset E),
      (∀ {e f}, f ∈ N e → e ∈ N f) → (∀ e, e ∉ N e) →
      (∀ e, (N e).card ≤ Δ) → (∀ i, spans L (P i)) →
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) → 0 < m → 2*Δ ≤ m →
      ∃ A, (∀ e ∈ A, ∀ f ∈ A, f ∉ N e) ∧ spans L A := by
  intro E ft m Δ L N P symm irrefl deg span dis pos big
  exact Ten.Layers.Exchange.select (L := ⟨L.cl,L.inc,L.absorb,L.swap⟩) (N := N) (P := P)
    ⟨symm,irrefl,deg⟩ ⟨span,dis⟩ pos big

theorem spanning : UseTrees := ⟨by
  intro E m Δ L N P fe conf copies pos many
  exact Lax983985.Exchange.select E m Δ ⟨L.cl,L.inc,L.absorb,L.swap⟩ N P
    conf.symm conf.irrel conf.degree copies.1 copies.2 pos many⟩

open Lax983985.ExitTree in
/--
---
conclusion: Lax983985.ExitTree.select
assumptions:
  - Lax983985.Exchange.select
---
Group the candidate edges by their owner. Two labels conflict if
they use the same exit. Apply the spanning selection lemma to graph
closure and take a minimal connected subset. Each remaining edge is
essential and the tree uses each exit at most once.
-/
theorem exit_tree :
    ∀ (E X K : Type) [Fintype E] (D : ℕ) (l r : E → X) (g : X → K),
      1 ≤ D → ∀ owner : E → Fin (20*D),
      (∀ i, connected (g ∘ l) (g ∘ r) (univ.filter fun e => owner e = i)) →
      (∀ x, (univ.filter fun e => x ∈ ends l r e).card ≤ 4*D) →
      ∃ A, tree (g ∘ l) (g ∘ r) A ∧ (∀ e ∈ A, l e ≠ r e) ∧
        ∀ e ∈ A, ∀ f ∈ A, e ≠ f → Disjoint (ends l r e) (ends l r f) := by
  intro E X K fe D l r g pos owner conn low
  let _ := spanning
  obtain ⟨A,t,u⟩ := Ten.Layers.Exits.select (g := g) (l := l) (r := r) pos owner conn low
  refine ⟨A,⟨fun x y => (t.1 x y).joined,?_⟩,u⟩
  exact fun e he h => t.2 e he (Ten.Layers.Exchange.Labels.Joined.path h)

open Lax983985.Transfer in
/--
---
conclusion: Lax983985.Transfer.disjoint_paths
assumptions:
---
Use the cut inequality to check Hall's condition for the auxiliary
assignment problem. Following the assigned edges yields a path from
each source to a distinct target. The capacity constraint keeps the
paths vertex-disjoint.
-/
theorem through_layer :
    ∀ (X Y V : Type) [Fintype X] [Fintype Y] [Fintype V]
      (H : SimpleGraph V) (p : X → V → ℝ) (q : Y → V → ℝ) (j t : ℝ),
      Conditions H p q j t →
      ∃ (y : X → Y) (S : X → Set V), Function.Injective y ∧
        (∀ x x', x ≠ x' → Disjoint (S x) (S x')) ∧
        ∀ x, ∃ a b : S x, 0 < p x a ∧ 0 < q (y x) b ∧
          ∃ w : (H.induce (S x)).Walk a b, w.IsPath := by
  intro X Y V fx fy fv H p q j t h
  exact Lax983985Proofs.Transfer.transfer (j := j) (l := t) (p := p) (q := q) (H := H)
    ⟨h.positive,h.scale,h.degree,h.pn,h.qn,h.pt,h.qt,h.capacity,h.cut⟩

open Lax983985.FixedPaths in
/--
---
conclusion: Lax983985.FixedPaths.unique_end
assumptions:
---
In the subgraph of fixed edges every vertex has degree at most two.
A component containing a nontrivial path between endpoints is itself
a path. Thus one endpoint determines the other.
-/
theorem fixed_endpoint :
    ∀ (V : Type) [Fintype V] (G H : SimpleGraph V) (A B : Finset V),
      B ⊆ A → (∀ x, (G.neighborSet x).ncard =
        if x ∈ B then 1 else if x ∈ A then 2 else 0) →
      H ≤ G → ∀ x y z, stretch H x y → stretch H x z → y = z := by
  intro V ft G H A B sub deg inc x y z
  exact Ten.Layers.Stretches.unique (Γ := G) (G := G) (H := H)
    (A := A) (B := B) (x := x) (y := y) (z := z) ⟨le_rfl,sub,deg⟩ inc

open Lax983985.Marking in
/--
---
conclusion: Lax983985.Marking.hit_lists
assumptions:
  - Lax983985.Choices.avoid
---
Toss a coin at each position and keep a success only when no
competing position succeeds. Bound the probability of missing each
list and charge these events together with the other forbidden
events to the coordinates they read. Apply the weighted choice lemma.
-/
theorem separated_marks :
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
        ∀ c, ¬ bad c x := by
  intro I B C fi fb fc p η H h b r few opp s len times bad uses dep ne cost
  let _ := independentChoices
  exact Seven.Marks.choose (C := C) (p := p) (η := η) (H := H) (h := h) b
    ⟨r.pos,r.cap,r.degree,r.rare,r.budget,r.active,r.penalty,r.total⟩ few opp s len times
    ⟨bad,uses,dep,ne,cost⟩

theorem exits : UseExits := ⟨by
  intro E X K fe D l r g pos owner conn low
  obtain ⟨A,t,u⟩ := Lax983985.ExitTree.select E X K D l r g pos owner conn low
  refine ⟨A,⟨fun x y => Ten.Layers.Exchange.Labels.Joined.path (t.1 x y),?_⟩,u⟩
  exact fun e he h => t.2 e he h.joined⟩

theorem transferred : UseTransfer := ⟨by
  intro X Y V H p q fx fy fv j t h
  exact Lax983985.Transfer.disjoint_paths X Y V H p q j t
    ⟨h.jpos,h.scale,h.degree,h.pn,h.qn,h.pt,h.qt,h.load,h.cut⟩⟩

theorem fixed : Ten.Layers.Stretches.UseStretches := ⟨by
  intro V G H Γ A B x y z ft pr sub
  exact Lax983985.FixedPaths.unique_end V G H A B pr.roots pr.degree sub x y z⟩

theorem marks : UseMarks := ⟨by
  intro I B C fi fb fc p η H h b r few opp s len times T
  exact Lax983985.Marking.hit_lists I B C p η H h b
    ⟨r.pos,r.cap,r.degree,r.rare,r.budget,r.active,r.penalty,r.total⟩ few opp s len times
    T.bad T.uses T.dep T.ne T.cost⟩

end
end Lax983985Proofs.Results
