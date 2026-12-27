# Blázsik–Lemons one-intersection conjecture

**Lean status:** partial. The single-type rainbow-block theorem covers every common block size at least two. The [linear rank theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/blazsik-lemons-one-intersection/LINEAR-RANK.md) and the other sufficient conditions for multiple types have written proofs. [Lean source](../../lean/Conjectures/RainbowBlocks.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#rainbowblocks)

Let $k$ be even and positive. Cover the edges of a finite hypergraph by $k$ types, each with no one-point intersections between its edges. All edges have size at least two. A proper weak $k$-coloring exists in each of the following cases.

- The number $`k`$ is sufficiently large and the maximum edge size is at most $`\gamma k`$ for an absolute constant $`\gamma>0`$. This includes every fixed sublinear power of $`k`$ for all sufficiently large even $`k`$.
- In at least one type, deleting at most $`(k-2)/2`$ edges makes the remaining family pairwise intersecting. The other types may be arbitrary.
- In each type, the minimal edges constitute the circuit family of a matroid.
- In at least $k-s$ of the types, a matching can be chosen so that every edge contains a matched pair. The remaining $s$ types are unrestricted. This suffices for $s\le 2$, and more generally for $2^s\le k$.

For even $k\ge 6$, any counterexample to the full bound has at least $3k+1$ vertices. There is also an independent-transversal theorem for a single type. Any partition into equal blocks of size $b\ge 2$ admits a proper weak $b$-coloring that is rainbow on every block.

The original weak-coloring conjecture for an arbitrary even chromatic number of the one-intersection graph remains open. [Blázsik and Lemons, Conjecture 3.1](https://doi.org/10.1016/j.disc.2025.114810)

The separate [counterexample to Problem 3.3](../gyarfas-one-intersection/) has minimum edge size four and odd one-intersection chromatic number. Conjecture 3.1 asks about even chromatic number.

## Proofs

- [Linear rank](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/blazsik-lemons-one-intersection/LINEAR-RANK.md), [weighted estimates](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/blazsik-lemons-one-intersection/COLOR-COST.md) and [source comparison and review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/blazsik-lemons-one-intersection/LINEAR-REVIEW.md)
- [Earlier rank bound](bounded-rank.md) and [the clique reduction](dense-blocks.md)
- [Recoloring one vertex or swapping two colors](reconfiguration.md) and [small-board checks](check_reconfiguration.py)
- [The matroid case and a common independent set lemma](balance.md)
- [Strong colorings with a growing number of unrestricted types](strong-blocks.md)
- [Two unrestricted types](two-unrestricted.md), [projection of a complete graph minus a matching](projection.md) and [matching support from four parts](four-parts.md)
- [Minimum order of a counterexample](two-vertices.md) and [the common partner lemma](hole.md)
- [Partition into independent transversals and the Fano obstruction](PROOF.md)

**Review record.** See the [scope, sources and checks](AUDIT.md). The [linear rank supplement](https://github.com/1337isnot1337/solved-conjectures/commit/733408472fe9629d6d1b112ffebe83cba8ba71b7) has independent written checks within the project. See the [issue receipt](https://github.com/1337isnot1337/solved-conjectures/issues/842#issuecomment-8113971695) for their scope. [Discussion and checks](https://github.com/1337isnot1337/solved-conjectures/issues/842) · [Original research files](https://github.com/1337isnot1337/solved-conjectures/tree/58f2edc4bc4de5ecdf851efa271505b41d2c10c2/research/blazsik-lemons-one-intersection).

If you use these results, please credit the authors of the original problem and the proof you use, and cite [Cinna Davis’s site](https://itsdavis.com/) and the [specific proof you use](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/blazsik-lemons-one-intersection/). When author context helps, link to Cinna Davis on [GitHub](https://github.com/1337isnot1337) or [X](https://x.com/1337isnot1337).

## Prove2Me submissions

- [A proper weak coloring rainbow in every prescribed block](../../integrations/prove2me/missions/blazsik-lemons-one-intersection/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_84/hex_c7/Sol_Prove2MeBlazsikLemonsRainbowBlocks_rainbow_blocks.lean) · [@ichxorya](https://prove2.me/submissions/e59e273b-7429-4929-ae9c-756a37f61699) · 2026-12-16. @ichxorya followed the repository’s written proof and formalized the required case of Blázsik and Lemons’ Theorem 1.4 using a queue-free invariant. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/blazsik-lemons-one-intersection/PROOF.md)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
