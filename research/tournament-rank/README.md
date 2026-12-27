# The rank of symmetric tournament matrices with entries $a_i$ or $a_j$

Tracking issue: https://github.com/1337isnot1337/solved-conjectures/issues/3238

**Status, 27 December 2026.** Candidate proof. Independent review is pending.

**Question.** For positive reals $a=(a_1,\dots,a_n)$ let $M_n(a)$ be the set of symmetric $n\times n$ matrices with zero diagonal whose $(i,j)$ entry, for $i\ne j$, is $a_i$ or $a_j$. Is there an absolute constant $c\gt0$ such that $\mathop{\mathrm{rank}}(M)\ge cn$ for all $M\in M_n(a)$?

This is Open problem 10 of Balachandran, Mathew and Mishra, [*Fractional L-intersecting families*](https://arxiv.org/pdf/1803.03954v2#page=8), Electron. J. Combin. 26(2) (2019), P2.40. It is repeated as Problem 1 of Balachandran, Bhattacharya and Sankarnarayanan, [*An ensemble of high rank matrices arising from tournaments*](https://arxiv.org/pdf/2108.10871v3#page=2), Linear Algebra Appl. 658 (2023), and in Problem 1.1 of Balachandran and Sankarnarayanan, [*Low-rank matrices, tournaments, and symmetric designs*](https://arxiv.org/pdf/2401.14015v5#page=2), Linear Algebra Appl. 694 (2024), with $f(x,y)=x$.

**Answer.** No. The optimal constant for sequences with a bounded number of distinct values is known exactly.

**Theorem.** Let $G\ge1$ be an integer.

1. For every $\eta\gt0$ there are positive integers $b_1,\dots,b_G$ such that, for all large $n$, some sequence $a$ of $n$ terms from $\lbrace b_1,\dots,b_G\rbrace$ and some $M\in M_n(a)$ satisfy $\mathop{\mathrm{rank}}(M)\le(1/G+\eta)n$.
2. If $a$ takes at most $G$ distinct values and $n\gt G$, then every $M\in M_n(a)$ has $\mathop{\mathrm{rank}}(M)\ge n/G$.

Letting $G$ grow gives matrices of rank $o(n)$. There is also a single infinite sequence of positive integers for which no constant works. The [proof](PROOF.md) is short and self-contained, apart from the existence of projective planes of prime power order.

## Idea

Up to a matrix of rank at most $G$, a member of $M_n(a)$ whose values are constant on $G$ blocks is $-Z$, where $Z$ has diagonal blocks $a_iI$ and off-diagonal blocks $|a_i-a_j|B_{ij}$ with $0/1$ matrices $B_{ij}$ of our choice. If $B_{ij}$ were $\sqrt{q_{ij}}$ times an orthogonal matrix $T_iT_j^{\mathsf T}$ with $q_{ij}=a_ia_j/(a_i-a_j)^2$, then $Z$ would be a Gram matrix of rank $n/G$.

For integers with $|a_i-a_j|=\gcd(a_i,a_j)$ the number $q_{ij}$ is the product of $p^{|v_p(a_i)-v_p(a_j)|}$ over all primes $p$. So it is a product of prime powers, each attached to a cut of the index set. The incidence matrix of a projective plane of order $Q$ is $\sqrt Q$ times an orthogonal matrix on the complement of the constant vector, and tensor products of such matrices still have entries $0$ and $1$. The loss is about $Q^{-2}$ for each cut, and the integers can be chosen with all cut weights large.

## What was known

- The rank is at least $n-1$ for transitive tournaments and at least $(1/2-o(1))n$ with high probability for random ones.
- With two distinct values the rank is at least $n/2$, and Balachandran and Sankarnarayanan reach $(1/2+\varepsilon)n$ for rational values, also with symmetric designs. That is part 1 of the theorem for $G=2$. We know of no earlier example below $n/2$.

## Scope

- **Repeated values.** The 2019 paper speaks of "distinct reals" with $a_1\le\dots\le a_n$. It applies the question to the sizes of the sets in a family, which repeat, and the 2023 paper says that the $a_i$ need not be distinct. We answer that version. Our matrices can have a positive proportion of distinct values, but the case of pairwise distinct values is not settled here.
- **Set families.** The conjecture of Balachandran, Mathew and Mishra that bisection-closed families over $[n]$ have $O(n)$ members stays open. Our matrices are not claimed to come from set families. The result shows that a proof through the rank of $M_n(a)$ must use more than the shape of the entries.
- **Other functions.** Problem 1.1 of the 2024 paper allows a general $f$. We treat the original case $f(x,y)=x$ over fields of characteristic zero.
- The least possible rank for given $n$ lies between $\sqrt{2n}-O(1)$ and $o(n)$. Its growth is open. Section 4 of the proof gives the lower bound and shows that integer examples need unbounded values.

## Checks

[`check.py`](check.py) (Python 3 with NumPy) runs three steps of the recursion in Lemma 1 and tests both identities. It then builds three matrices, confirms that they lie in $M_n(a)$ and compares their ranks with Proposition 2.

| Values | Orders of the designs | $n$ | Rank found | Bound |
| --- | --- | ---: | ---: | ---: |
| 1, 2 | 2 | 14 | 8 (modulo 32749) | 10 |
| 2, 3, 4 | 2, 6 | 483 | 191 (modulo 32749) | 222 |
| 2, 3, 4 | 2, 2, 3 | 1911 | 861 (floating point) | 1050 |

The second matrix uses the $(23,11,5)$ design of quadratic residues, which has order 6, in place of a plane. The bound column is $G+\dim U+G(V-\dim U)$, which the proof gives for any symmetric designs. So three values already give rank below $n/2$. The proof does not depend on these computations.

There is no Lean verification.
