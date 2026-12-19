import Lax983985.Flip
import Lax983985.Links
import Lax983985.Joining
import Lax983985.Degree
import Lax983985.TwoFactor
import Lax983985.Hamilton
import Lax983985Proofs.Assembly

open SimpleGraph Lax983985 Finset
open scoped Classical
namespace Lax983985Proofs.Results
noncomputable section

universe u

/--
---
conclusion: Lax983985.Flip.improve
assumptions:
---
Remove the two selected paths at a split switch. Each of the two
cycles leaves a path outside the switch. The opposite state joins
those paths into one cycle and preserves all previous connections.
-/
theorem change_one_switch :
    ∀ (V I : Type) [Finite V] (G : SimpleGraph V) (N : Switching.Network G I)
      (s : I → Bool) (i : I),
      ¬ (N.factor s).Reachable (N.sw i).a (N.sw i).d →
      ∃ t, (N.factor s).Reachable ≤ (N.factor t).Reachable ∧
        (N.factor t).Reachable (N.sw i).a (N.sw i).d := by
  intro V I fv G N s i split
  exact (readNetwork N).improve s i split

/--
---
conclusion: Lax983985.Links.connected
assumptions:
---
At every site the two paths are now in the same component. Follow
the exterior links between sites. Every vertex reaches some site,
so all vertices belong to this component.
-/
theorem use_links :
    ∀ (V I : Type) [Nonempty V] (G : SimpleGraph V) (N : Switching.Network G I)
      (s : I → Bool), (∀ i, (N.factor s).Reachable (N.sw i).a (N.sw i).d) →
      (N.factor s).Connected := by
  intro V I nv G N s joined
  exact (readNetwork N).connected_of_joined s joined

/--
---
conclusion: Lax983985.Joining.connected_state
assumptions:
  - Lax983985.Flip.improve
  - Lax983985.Links.connected
---
Maximize the reachability relation under inclusion. If the paths of a
switch lie in different components, remove both paths and reconnect
the four terminals in the other pairing. This strictly enlarges the
relation. At a maximal choice the two paths of each switch therefore
lie in the same component. The exterior links then give connectivity.
-/
theorem merge_cycles :
    ∀ (V I : Type) [Finite V] [Nonempty V] [Finite I] (G : SimpleGraph V)
      (N : Switching.Network G I), ∃ s : I → Bool, (N.factor s).Connected := by
  intro V I fin nonempty fi G N
  obtain ⟨s, _, maximal⟩ := Set.Finite.exists_maximalFor
    (fun s => (N.factor s).Reachable) Set.univ Set.finite_univ
    ⟨fun _ => false, Set.mem_univ _⟩
  refine ⟨s, Lax983985.Links.connected V I G N s ?_⟩
  intro i
  by_contra split
  obtain ⟨t, larger, join⟩ := Lax983985.Flip.improve V I G N s i split
  exact split (maximal (Set.mem_univ t) larger _ _ join)

/--
---
conclusion: Lax983985.Degree.every_state
assumptions:
---
The exterior supplies both edges outside the sites. A terminal gets
one exterior edge and one selected path edge. All other site vertices
get both edges from their path. Disjointness prevents double counting.
-/
theorem degree_count :
    ∀ (V I : Type) [Finite V] (G : SimpleGraph V)
      (N : Switching.Network G I) (s : I → Bool),
      N.factor s ≤ G ∧ ∀ x, ((N.factor s).neighborSet x).ncard = 2 := by
  intro V I fin G N s
  exact ⟨(readNetwork N).factor_le s,(readNetwork N).regular s⟩

/--
---
conclusion: Lax983985.TwoFactor.cycle_of_factor
assumptions:
---
In a finite 2-regular graph each connected component is a cycle.
Connectivity gives a cycle through all the vertices. Map this cycle
along the inclusion of the spanning subgraph.
-/
theorem extract_cycle :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G H : SimpleGraph V),
      H ≤ G → (∀ x, (H.neighborSet x).ncard = 2) → H.Connected →
      ∃ (v : V) (p : G.Walk v v), p.IsHamiltonianCycle := by
  intro V ft de G H sub deg conn
  exact hasTour_iff.mp (tour_of_connected_two_factor sub deg conn)

/--
---
conclusion: Lax983985.Hamilton.hamilton_cycles
assumptions:
  - Lax983985.Construction.exists_network
  - Lax983985.Degree.every_state
  - Lax983985.Joining.connected_state
  - Lax983985.TwoFactor.cycle_of_factor
---
Relabel the finite graph and use vertex-transitivity to identify
all degrees. Construct the switch network, choose a state with
connected factor and use the degree count for that same state.
The resulting spanning 2-factor supplies a Hamilton cycle, which
transfers back under the relabelling.
-/
theorem via_switches :
    ∃ d₀ : ℕ, ∀ (V : Type u) [Finite V] [DecidableEq V] (G : SimpleGraph V),
      G.Connected → (∀ x y : V, ∃ φ : G ≃g G, φ x = y) →
      (∀ v : V, d₀ ≤ (G.neighborSet v).ncard) →
      ∃ (v : V) (p : G.Walk v v), p.IsHamiltonianCycle := by
  classical
  obtain ⟨d₀,build⟩ := Lax983985.Construction.exists_network
  refine ⟨d₀,?_⟩
  intro V fin dec G conn tr large
  let := Fintype.ofFinite V
  let e := (Fintype.equivFin V).symm
  let H := G.comap e
  let f : H ≃g G := Iso.comap e G
  have hc : H.Connected := f.connected_iff.mpr conn
  have ht : VertexTransitive H := by
    intro x y
    obtain ⟨φ,h⟩ := tr (f x) (f y)
    refine ⟨f.trans (φ.trans f.symm),?_⟩
    change f.symm (φ (f x)) = y
    rw [h,f.symm_apply_apply]
  let _ : Nonempty (Fin (Fintype.card V)) := hc.nonempty
  obtain ⟨x⟩ := hc.nonempty
  have high : d₀ ≤ (H.neighborSet x).ncard := by
    have h := large (f x)
    rw [ncard_neighborSet] at h ⊢
    rwa [f.degree_eq] at h
  obtain ⟨I,fi,⟨N⟩⟩ := build _ H _ hc ht (ht.regular x) high
  obtain ⟨s,linked⟩ := Lax983985.Joining.connected_state _ I H N
  obtain ⟨sub,two⟩ := Lax983985.Degree.every_state _ I H N s
  obtain ⟨v,p,h⟩ := Lax983985.TwoFactor.cycle_of_factor _ H (N.factor s) sub two linked
  exact ⟨f v,p.map f.toHom,h.map f.toEquiv.bijective⟩

/-- A direct proof for an independent audit of the final statement. -/
theorem direct :
    ∃ d₀ : ℕ, ∀ (V : Type u) [Finite V] [DecidableEq V] (G : SimpleGraph V),
      G.Connected → (∀ x y : V, ∃ φ : G ≃g G, φ x = y) →
      (∀ v : V, d₀ ≤ (G.neighborSet v).ncard) →
      ∃ (v : V) (p : G.Walk v v), p.IsHamiltonianCycle :=
  Lax983985Proofs.exists_hamiltonian_cycle.{u}

end
end Lax983985Proofs.Results
