# Review and sources for two-colorings of graphs of bounded treewidth

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3323)

## Exact target

- [Problem 28 of the 2026 Barbados Graph Theory Workshop list](https://web.math.princeton.edu/~pds/barbados26/problems2.pdf), "Weak diameter colorings of bounded treewidth graphs", from Michał Pilipczuk: "The proof is an induction on the treewidth and gives an upper bound of $`f(k)\le k^{O(k)}`$. Can we prove a better upper bound, ideally polynomial in $`k`$?"
- [Zdeněk Dvořák and Sergey Norin, *Asymptotic dimension of intersection graphs*](https://arxiv.org/pdf/2202.07293), Lemma 10, is the statement in question.

The [theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/treewidth-weak-diameter/PROOF.md) gives a quadratic upper bound and so answers the question. It does not determine the order of $`f(k)`$.

## Proof review

Claude wrote the proof. Two OpenAI Codex sessions that did not take part in developing it read Sections 1 to 4 in full, with all three theorems, on 27 December 2026. Both read [research commit cdb8740a](https://github.com/1337isnot1337/solved-conjectures/blob/cdb8740a73a28956e0cbb5ba7d55ebedd91ec748/research/treewidth-weak-diameter/PROOF.md), Git blob `f44dbfe0df1ee4c219bdc6cc27839e81299f5aaa`. Neither found a gap, and both confirmed the three bounds. They checked these points.

- Adding the vertices one at a time, with skipped nodes of the tree and vertices that share a highest bag.
- Why a piece of one color has a single label in each bag, also when it leaves the bag and returns.
- Why closing the gaps between labels does not harm the distance estimate, and why the cap on new labels does not matter there.
- The real-valued labels for weighted graphs, including the ends of the intervals and the second color.

One reader suggested two clarifications in Section 4, on the distance modulo 4 and on the second color. They are in Git blob `ed44fadaf227c530846df8b8415c461b437e2a21`. The present text, Git blob `00862e03fed7c2d21b6e76b4cace864620a32c05`, differs from that version in one place: display (4) writes `\lt` for a less-than sign so that GitHub renders it. The argument is unchanged. The readers did not search for earlier work, run a program or check the remarks in Section 5.

There is no external refereeing. A [Lean proof](FORMALIZATION.md) was added later.

## Numerical tests

The proof does not depend on computation. Two [test programs](https://github.com/1337isnot1337/solved-conjectures/tree/84b274d646ecb07a8f6427afd892daca4bb9acf5/research/treewidth-weak-diameter) compute the coloring and compare it with the bounds.

- Theorem 1 held for 5,734 random graphs with up to 400 vertices and $`k\le9`$, and for 26 plain and triangulated grids.
- Theorem 2 held for 5,955 random graphs with $`k\le5`$, and Theorem 3 for 1,985 random weighted graphs with $`k\le8`$.
- The distances that occurred were much smaller than the bounds. On triangulated grids with $`k`$ rows the pieces had weak diameter $`2k-2`$.

## Results used

- The proofs of the three theorems are self-contained.
- The lower bound in Section 5 uses the Hex theorem of Gale.
- The remark on tree covers uses [Theorem 3.1 of Le, Pham, Than and Tran](https://arxiv.org/pdf/2608.13508) as stated there.

## Earlier work

Searches on 27 December 2026 covered arXiv, Crossref, DataCite, the papers that Semantic Scholar lists as citing Dvořák and Norin or Bonamy and coauthors, general web search, several public proof collections, and both branches and the issues of this repository. None of them gave a polynomial bound. The lists of papers citing Distel and Liu could not be loaded.

- [Bonamy and coauthors](https://arxiv.org/abs/2012.02435) proved that graphs of bounded treewidth have asymptotic dimension at most 1. The lemma of Dvořák and Norin is a variation of their argument.
- [Liu](https://arxiv.org/abs/2308.12273) and [Distel](https://arxiv.org/abs/2308.10377) proved that weighted graphs of bounded treewidth have Assouad–Nagata dimension at most 1. We found no explicit dependence on the treewidth there.
- [Filtser](https://arxiv.org/abs/2001.04447) mentions polynomial parameters for graphs of bounded treewidth as a possibility for sparse partitions, a related notion. [Filtser and coauthors](https://arxiv.org/abs/2407.12230) obtained partitions, covers and padded decompositions with polynomial parameters. These do not give two colors.

A result that uses other words for the same question could have been missed.
