# Plagne’s exact-order bound for additive bases

**Deleting one element from a basis of order at most $`h`$, for $`h\ge2`$, leaves a basis of order at most $`h(h+1)/2+1`$ whenever the remainder is still a basis.** Order here means the least number of summands that suffices to represent every sufficiently large integer with exactly that many summands. Repetition is allowed.

This proves [Alain Plagne’s Conjecture 2](https://aif.centre-mersenne.org/item/10.5802/aif.2064.pdf#page=5) on the Erdős–Graham function $`X(h)`$. The main step proves his [Conjecture 28](https://aif.centre-mersenne.org/item/10.5802/aif.2064.pdf#page=47) on periodicity and representation counts in finite cyclic groups. We treat the two as one result. The exact value of $`X(h)`$ for every $`h`$ remains a separate question.

[Proof](PROOF.md) · [Exact verifier](verify.py) · [Sources and checks](REVIEW.md) · [Issue 1395](https://github.com/1337isnot1337/solved-conjectures/issues/1395)

The key is to pack sets of differences $`iA-jA`$ into the group. A first collision between sums of different lengths forces further collisions in later layers. If the desired conclusion fails, there is very little room for such overlap. This lets us pack many disjoint difference sets. Their combined size exceeds the order of the group for large $`h`$.

**Verification.** The proof is analytic for $`h\ge48`$. It includes an exhaustive integer check for $`7\le h\le47`$ and uses Plagne’s results for smaller orders. Run `python3 verify.py` in this directory. No independent mathematical review has been completed.

**Lean status:** partial. [`PlagneExactOrder.lean`](../../lean/Conjectures/PlagneExactOrder.lean) proves Conjecture 28 for every $`h\ge48`$, including a proof of Kneser’s addition theorem, using only the standard axioms. The orders below 48, the exact enumeration and the transfer to Conjecture 2 are not formalized. See the [formalization scope](FORMALIZATION.md).

If you use this argument, please credit its authors and cite [Cinna Davis’s project](https://itsdavis.com/) and the [proof](PROOF.md). Please also credit [Plagne](https://doi.org/10.5802/aif.2064) for both conjectures and the reduction, and [Erdős and Graham](https://www.renyi.hu/~p_erdos/1980-22.pdf) for the underlying problem.
