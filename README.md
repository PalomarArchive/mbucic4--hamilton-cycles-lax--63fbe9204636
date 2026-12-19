# Hamilton cycles in vertex-transitive graphs of large degree

**Theorem.** There exists a natural number $d_0$ such that every finite connected simple undirected vertex-transitive graph of minimum degree at least $d_0$ has a Hamilton cycle.

The quantifier on $d_0$ comes before the choice of the vertex set. In particular, the same threshold works for graphs of every order. The proof establishes existence without computing a numerical value.

[Formal statement](concepts/Lax983985/Hamilton.lean) · [Proofs](proofs/Lax983985Proofs/Results.lean) · [Abstract](abstract.md) · [Lax manifest](manifest.yaml)

## Checking the statement

The vertex type may lie in any universe. The hypothesis on automorphisms says that for every $x$ and $y$ there exists a graph isomorphism from the graph to itself carrying $x$ to $y$. The degree of a vertex is the cardinality of its neighbour set. The conclusion supplies a vertex and a closed walk satisfying Mathlib's `SimpleGraph.Walk.IsHamiltonianCycle`.

The Lax convention is to declare the statements as axioms in the concept package and prove the same types as theorems in the proof package. The theorem `Lax983985Proofs.Results.direct` proves the displayed statement using only `propext`, `Classical.choice` and `Quot.sound`. In particular it has no dependency on the axiom declaring the statement.

## Following the proof network

Start at [Hamilton](concepts/Lax983985/Hamilton.lean) and follow its four inputs. The [construction](concepts/Lax983985/Construction.lean) leaves a choice of two pairings at each [switch](concepts/Lax983985/Switching.lean). The [degree count](concepts/Lax983985/Degree.lean) works for every choice. The [joining argument](concepts/Lax983985/Joining.lean) finds a choice giving a connected spanning graph. [Cycle extraction](concepts/Lax983985/TwoFactor.lean) gives a Hamilton cycle.

The five files below contain the 21 proofs displayed by Lax. Each row links to the statements in that part of the argument. The three definitions describe the switches, the positions on the cycles, and the roots of the covering paths.

| Proof file | Statements | Role |
| --- | --- | --- |
| [Ingredients](proofs/Lax983985Proofs/Ingredients.lean) | [Flow](concepts/Lax983985/Flow.lean) · [Choices](concepts/Lax983985/Choices.lean) · [ShortSwitch](concepts/Lax983985/ShortSwitch.lean) · [Weights](concepts/Lax983985/Weights.lean) | Turn cut bounds into flows, control simultaneous choices, find a small switch, and weight the graph using its symmetries. |
| [Routing](proofs/Lax983985Proofs/Routing.lean) | [Exchange](concepts/Lax983985/Exchange.lean) · [ExitTree](concepts/Lax983985/ExitTree.lean) · [Transfer](concepts/Lax983985/Transfer.lean) · [FixedPaths](concepts/Lax983985/FixedPaths.lean) · [Marking](concepts/Lax983985/Marking.lean) | Connect groups using different exits, route disjoint paths, and mark links to be cut. |
| [Cycle opening](proofs/Lax983985Proofs/CycleOpening.lean) | [ReturnTree](concepts/Lax983985/ReturnTree.lean) · [Alternating](concepts/Lax983985/Alternating.lean) · [PathCover](concepts/Lax983985/PathCover.lean) | Exclude short returns, choose an alternating matching for each cycle, and prove that the resulting cover has no cycles. |
| [Assembly](proofs/Lax983985Proofs/Assembly.lean) | [RootedCover](concepts/Lax983985/RootedCover.lean) · [AnyPairing](concepts/Lax983985/AnyPairing.lean) · [Construction](concepts/Lax983985/Construction.lean) | Choose a frame with a rooted cover and complete the exterior regardless of the pairing produced by the cover. |
| [Conclusion](proofs/Lax983985Proofs/Results.lean) | [Flip](concepts/Lax983985/Flip.lean) · [Links](concepts/Lax983985/Links.lean) · [Joining](concepts/Lax983985/Joining.lean) · [Degree](concepts/Lax983985/Degree.lean) · [TwoFactor](concepts/Lax983985/TwoFactor.lean) · [Hamilton](concepts/Lax983985/Hamilton.lean) | Change individual switches to join the components and extract a Hamilton cycle. |

**Why the pairing can be left open.** The [frame](concepts/Lax983985/Roots.lean) supplies a fixed part of the exterior. Every root already has access to a switch. Covering paths fill the missing degrees and bring the remaining vertices into contact with the switches. Which other root a path reaches does not affect either fact.

**Why cycles disappear.** At each [position](concepts/Lax983985/Positions.lean) a bit selects a turn on its cycle. Following the turn and then a link defines a step. A closed component away from the roots would give an unmarked walk repeating a cycle label. The alternating matching choices rule this out.

**Why changing switches works.** Choose the states to maximize reachability under inclusion. If the two paths of some switch lie on different cycles, changing its state joins those cycles and preserves all previous connections. This contradicts maximality. Each site therefore lies in a single component. The exterior links put all sites in the same component, and every other vertex reaches a site.

The declaration `Lax983985Proofs.Results.via_switches` closes the displayed proof. For an independent axiom check, `Lax983985Proofs.Results.direct` specializes the same internal theorems to their Lean proofs. It has no archive annotations and adds no shortcut to the diagram.

## Reading the construction

Start at `network_construction` in [Conclusion](proofs/Lax983985Proofs/Conclusion.lean). The reduction `main_of_stretches` takes a bound on returns as input. The theorem `stretch_step` supplies it. The theorem `frame_construction` leaves the covering paths separate. The theorem `network_construction` incorporates them into the exterior while retaining both choices at every switch.

1. [Estimates](proofs/Lax983985Proofs/Estimates.lean) develops the scale, energy and selection bounds. [Switches](proofs/Lax983985Proofs/Switches.lean) contains the local path arguments, including `Network.regular`, `Network.improve` and `Network.connected_factor`.
2. [Layers](proofs/Lax983985Proofs/Layers.lean), [Transport](proofs/Lax983985Proofs/Transport.lean) and [Access](proofs/Lax983985Proofs/Access.lean) construct the balanced classes, cycle packings and paths to the reserved terminals.
3. [Layout](proofs/Lax983985Proofs/Layout.lean) combines covers of the remaining vertices. [Returns](proofs/Lax983985Proofs/Returns.lean) controls short returns and the marked positions used to cut the cycles.
4. [Enumeration](proofs/Lax983985Proofs/Enumeration.lean) compresses the fixed paths to a partial permutation. Four other moves correspond to the two matching positions and the two possible directions. The bounds on these moves supply the return estimate.

The formal argument retains two sampling regimes from an earlier manuscript. The scale for degree $d$ is $D = \lceil \exp((\log d)^{1/10})\rceil$. Let $a$ be the minimum size of a nonempty vertex set $Z$ satisfying $d|Z| \leq D^{500}|E(G[Z])|$. These parameters are defined by `sizeD` in [Estimates](proofs/Lax983985Proofs/Estimates.lean) and `Six.Least` in [Switches](proofs/Lax983985Proofs/Switches.lean). The argument samples chains in sequence when $\log a \leq D^{3000}$ and together otherwise. The later manuscript's proposed simultaneous construction for all orders is outside the scope of this formalization.

## Local verification

Use the [Lax setup instructions](https://laxarchive.org/contributing.html). Run the following commands in the root of this repository. The first build checks just the public statements. The second builds both packages, runs the inspector and replays the kernel proofs.

```sh
lax build --only concepts --replay .
lax build --replay .
```

After the full build, `lax serve .` previews the archive pages. The two packages use Lean 4.33.0 and the Mathlib revision pinned in the manifest. The generated build output, Lake manifests and caches are excluded from version control.

## License

[Apache License 2.0](LICENSE)
