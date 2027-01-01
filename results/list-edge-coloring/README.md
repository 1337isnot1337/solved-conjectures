# List Edge-Coloring Conjecture

**Status:** Partial result on an open problem.

**Lean status:** partial. [Lean checks that a kernel-perfect orientation within the budget forces bipartiteness](FORMALIZATION.md). The other statements are not formalized.

A simple regular graph has a kernel-perfect orientation of its line graph at the exact regular outdegree budget if and only if it is bipartite. The proof characterizes the irregular half-degree budget and quantifies slack. This is a limit of the kernel certificate, not a counterexample to list edge-colourability. A separate [absorbing-bands theorem](ABSORBING-BANDS.md) proves exact list edge-colourability under two-sided separation. [Prefix slack](PREFIX-SLACK.md) gives a quadratic lower bound on the total slack for complete graphs.

**Complete graphs.** [Amir Jafari, Theorems 1.1 and 1.2](https://arxiv.org/pdf/2608.22895#page=2) proves that $`K_{p-1}`$ and $`K_{2p}`$ have list and online edge-chromatic indices $`p-2`$ and $`2p-1`$, respectively, for every odd prime $`p`$. This illustrates why an obstruction to a particular orientation certificate does not give a lower bound above the ordinary chromatic index.

[Proof and direct audit](PROOF.md) · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/2233)
