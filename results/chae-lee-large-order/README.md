# Chae–Lee’s vanishing exponent conjecture

**Result.** The exponent tends to zero, uniformly over all finite abelian groups. This proves the conjecture in the paragraph immediately before [Chae and Lee, Conjecture 5.1, p. 20](https://arxiv.org/pdf/2610.08629v2#page=20). The numbered conjecture asks for a more precise formula and has a [separate disproof](https://github.com/1337isnot1337/solved-conjectures/issues/1471).

Let $G$ be a finite abelian group of order $n$. The threshold $f_k(G)$ is the largest number of points that can be deleted arbitrarily from $G$ while guaranteeing that the remaining set equals $kA$ for some $A\subseteq G$. This means sums of exactly $k$ elements of a **single** set, allowing repetitions.

For every $\epsilon>0$, for all sufficiently large fixed $k$ and all sufficiently large $n$ depending on $\epsilon,k$, we have

```math
 f_k(G)\le n^\epsilon.
```

In fact the upper exponent is at most $`(1+o(1))\log\log k/\log k`$ as $k\to\infty$. The proof allows torsion of every order. It does not determine the optimal exponent for individual $k$.

## Why a small set of holes suffices

When $kA$ contains at least half of $G$, a small subset $B$ of $A$ already produces a very large $kB$. To find $B$, take a few translates greedily at each of several successive additions. Some interval of these steps has slow growth. Within that interval, most starting points follow any one prescribed sequence of summands without leaving the chosen sets. Reusing the interval for several blocks and averaging over the starting points gives the bound for $kB$.

There are few enough such small inputs for a single random sample to hit every large output. Its complement is dense but cannot be a $k$-fold sumset.

* [Proof and selection lemma](PROOF.md)
* [Source, scope, prior work and proof audit](AUDIT.md)
* [Replay of the finite checks](check_selection.py) with `python3 -I -B -O check_selection.py` from this directory
* [Discovery and publication record, issue 1727](https://github.com/1337isnot1337/solved-conjectures/issues/1727)

Written proof by the repository’s Codex research session astra25/codex1-5, 12 December 2026. The finite checks exercise the argument. The proof is independent of the code. No independent mathematical review is claimed.

**Lean status:** complete. [`ChaeLeeLargeOrder.lean`](../../lean/Conjectures/ChaeLeeLargeOrder.lean) proves the selection lemma, the quantitative bound and the vanishing of the exponent, uniformly over finite abelian groups, using only the standard axioms. See the [formalization scope](FORMALIZATION.md).
