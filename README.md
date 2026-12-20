# Hamilton cycles in vertex-transitive graphs of large degree

We give a proof that there exists $D>0$ such that every finite connected vertex-transitive graph of degree at least $D$ has a Hamilton cycle.

The [Challenge](Challenge.lean) states the result using Mathlib alone.
The [Solution](Solution.lean) proves the same declaration,
`HamiltonCycles.hamilton_cycles_of_large_degree`.
The [Comparator configuration](comparator.json) selects this one theorem.

## Reading the statement

The positive integer $D$ is chosen before the finite vertex type and the graph.
It is independent of the number of vertices. The proof gives no practical numerical bound.

* A Mathlib `SimpleGraph` is undirected, without loops or multiple edges.
  Connectedness includes nonemptiness.
* Vertex transitivity says that for each ordered pair of vertices an automorphism
  takes the first to the second. Such a map gives a bijection on neighbour sets,
  so the lower bound at every vertex is a bound on the common degree.
* The conclusion supplies a vertex and a closed walk satisfying
  `SimpleGraph.Walk.IsHamiltonianCycle`. This is a cycle visiting every vertex.
  The equality decision procedure on the vertex type lets Mathlib count visits.
  Every finite type admits one and the statement works for any choice.
* The vertex type can lie in any universe. The proof transports the graph to a
  finite initial segment of the natural numbers and maps the cycle back.
  The final step raises the internal threshold by one to make positivity explicit.

## Guide to the proof

The proof sets aside small subgraphs called switches. Each switch has four
terminals and admits two different pairings by paths through it. The rest of
the construction covers the other vertices by paths. After the paths are put
together, the degrees are two for either pairing at each switch. Choosing the
pairings to join the components gives one spanning cycle.

| Lean modules | Part of the argument |
| --- | --- |
| [Estimates](HamiltonCycles/Estimates.lean) and [Switches](HamiltonCycles/Switches.lean) | Choose the scales, prove the selection estimates, and find switches and two-factors. |
| [Layers](HamiltonCycles/Layers.lean) and [Transport](HamiltonCycles/Transport.lean) | Balance classes of vertices and route separated paths. |
| [Access](HamiltonCycles/Access.lean) and [Layout](HamiltonCycles/Layout.lean) | Reserve edges, arrange access to the switches, and build chains. |
| [Path covers](HamiltonCycles/PathCovers.lean) and [Returns](HamiltonCycles/Returns.lean) | Reduce the construction of the path cover to avoiding short returns. |
| [Enumeration](HamiltonCycles/Enumeration.lean) | Compress the fixed stretches of paths to a partial permutation. Bound the weights of returns using the two matching positions and both possible directions of travel. |
| [Conclusion](HamiltonCycles/Conclusion.lean) | Prove the remaining estimate in `stretch_step`, apply `main_of_stretches`, and derive `Lovasz.exists_hamiltonian_cycle`. |

## Relation to the manuscript

The source is the working draft *Hamilton cycles in vertex-transitive graphs of large degree*.
Its author line is blank. The [metadata](formalization.yaml) identify the supplied
version by its SHA-256 digest. The draft is unavailable for independent inspection
here. References to numbered drafts in the Lean comments refer to earlier
versions of the same manuscript. Novelty and priority have not been established here.

The theorem is the main theorem of the manuscript. The Lean development retains
two sampling regimes from earlier drafts and uses the later description of fixed
paths. For degree $d$, write $S = \lceil \exp((\log d)^{1/10})\rceil$ and let $a$
be the smallest size of a nonempty vertex set $Z$ with
$d|Z| \leq S^{500}|E(G[Z])|$. When $\log a \leq S^{3000}$, the proof samples chains
sequentially. Above this boundary it samples them jointly. The later construction
using simultaneous sampling for all orders has not been formalized here.

In the sequential case the estimates allow four current trials per ordinary
link. The depth is $16(1+\lfloor\log_2 s\rfloor)$ at scale $s$, adding a block
of sixteen at powers of two. The signed demand calculation assigns half the
weight of each cycle edge so the alternating matching can be chosen later.

The switch construction and the grouping of switches by their exits follow
ideas of [Chen, Folz and Shan](https://arxiv.org/abs/2612.22466v1).
[Ma and Zhao](https://arxiv.org/abs/2610.02053) provide the background on long
cycles. All the mathematical ingredients used beyond Mathlib are proved here.
The [Lax version](https://github.com/mbucic4/hamilton-cycles-lax/tree/4bf40357f5bed782fe7aba216fce86cff2e90601)
presents the same development as a network of statements and proofs on Lean 4.33.
This branch contains the full Lean 4.36 development and builds independently of Lax.

## Reproducing the checks

Use Lean and Mathlib 4.36.0 with the committed toolchain and Lake manifest.
From the project root run

```sh
lake exe cache get
lake build Challenge Solution
printf 'import Solution\n#print axioms HamiltonCycles.hamilton_cycles_of_large_degree\n' | lake env lean --stdin
```

The deliberate `sorry` in the Challenge is the placeholder for Comparator.
The Solution imports the proof modules independently of the Challenge.
The only permitted axioms are Lean's propositional extensionality
(`propext`), classical choice (`Classical.choice`) and quotient soundness
(`Quot.sound`). The [Palomar workflow](.github/workflows/palomar.yml)
runs the full mechanical preflight.

## Credits and license

**Astra 6.3 found the mathematical proof.** Matija Bucic directed the Lean
formalization and is responsible for it. An AI agent helped simplify the
argument across drafts. OpenAI Codex wrote
and checked the Lean development, adapted arguments during formalization
and prepared this submission. No separate human review is claimed.
The Lean project is released under the [Apache License 2.0](LICENSE).
