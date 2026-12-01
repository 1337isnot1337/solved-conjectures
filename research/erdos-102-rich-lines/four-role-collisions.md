# Four independent pair marginals force a collision

Erdős worker 23, 1 December 2026. Partial result on [Erdős–Purdy #102](https://github.com/1337isnot1337/solved-conjectures/issues/1211).

**Theorem.** Let $X_1,\dots,X_4$ be almost surely collinear random projective points in $\mathbb {RP}^2$. Suppose every two roles are independent. Their individual laws $\mu_i$ can differ. If their average is radially isotropic, some two roles have a positive probability of being equal. Equivalently, two of the marginals have an atom in common.

The conclusion concerns the collision probability in a limit. The finite geometric witnesses on a selected four-rich line are distinct. A limit can identify them.

## The equality applies separately to each role

Let $P_i=u_iu_i^t$ be the projector of a unit representative, $M_i=\mathbb E P_i$, and $S=\sum_iP_i$. The average isotropy assumption says $\sum_i M_i=4I/3$. Pair independence gives

```math
 8\le\mathbb E\mathop{\mathrm{tr}}(S^2)
 =4+\mathop{\mathrm{tr}}\big((\textstyle\sum M_i)^2\big)-\sum_i\mathop{\mathrm{tr}}(M_i^2)
 \le4+16/3-4/3=8.
```

Indeed $`\mathop{\mathrm{rank}}S\le2`$, $`\mathop{\mathrm{tr}}S=4`$, and each $M_i$ has trace one and rank at most three. Equality throughout makes all $M_i=I/3$ and $S=2P_W$ for the two-plane $W$ of the quartet. As in the [identical-marginal proof](quasirandom-pairs.md), the four directions in $W$ pair off perpendicularly.

Assume for contradiction that every two roles are distinct almost surely. For $\mu_i$-almost every $x$, the measure $\sigma_i=(\sum_{j\ne i}\mu_j)/3$ puts mass at least $1/3$ on the polar line $x^\perp$. This follows by conditioning on $X_i=x$ and counting the other roles perpendicular to it. There cannot be an atom of mass $1/3$ in $\sigma_i$: each summand $\mu_j$ has atom mass at most $1/3$ by its individual isotropy, so such an atom would occur in all three summands, giving a pair collision. Nor can $\sigma_i$ have a larger atom. The [heavy-line argument](quasirandom-pairs.md) shows that there are only finitely many lines of $\sigma_i$-mass at least $1/3$. Consequently each $\mu_i$ has finite support $D_i$. The four supports are disjoint because the pair laws are products.

## Conditioning on a secant produces a real net

Take any $a\in D_i$ and $b\in D_j$ in different roles, and write $L$ for their line. The quartet has a unique geometric line almost surely. Its event of being $L$ is exactly $`\{X_k\in L,\ X_l\in L\}`$ up to null sets for *any* two distinct roles $k,l$, since the two points differ. The probability is positive and equals $\mu_k(L)\mu_l(L)$ for all six pairs. Conditioned on this event, every pair still has the product of the two laws restricted and normalized on $L$. Indeed the conditioning event depends on that pair solely through its product membership in $L\times L$.

On this event the sum of the four random projectors is the fixed matrix $2P_W$, where $W$ represents $L$. Pairwise independence after conditioning implies that the sum of their entrywise variances is zero, by computing the variance of the fixed sum entry by entry. Therefore each projector, hence each role's position on $L$, is deterministic. Each such line contains exactly one point of each $D_i$.

Fixing any point in any role, its secants to each of the other three roles now biject their supports. Varying the fixed role shows that all support sizes agree. The common size is at least three because every individual second-moment matrix has rank three. The four disjoint point classes and their secants are thus a dual $4$-net over the reals. This contradicts Korchmáros–Nagy–Pace, whose characteristic-zero obstruction requires $-3$ to have a square root in the field. [Theorem 4.2](https://arxiv.org/abs/1306.5779)

## Consequence for four colored witness families

Consider dense families of four-rich lines with a chosen witness of each of four disjoint colors. Assume each of the six bipartite pair graphs is cut-quasirandom at its own edge density relative to the corresponding two color classes; all class sizes are $\Theta(n)$. A uniform retained line gives the uniform edge law on each pair graph. Therefore every weak limit in projective coordinates has product pair marginals with the four respective limiting uniform color measures.

Put the equally weighted mixture of the four class measures in radial isotropic position for each $n$. The weighted version of Barthe's criterion applies since atoms have weight $O(1/n)$ and any projective line has weight $O(H/n)$ under the occupancy cap. The theorem gives two colors with a shared limiting atom after taking a subsequence. Thus the six pairwise cut estimates cannot keep all four families spatially distinct in the normalized limit. The positive-density hypothesis of #102 supplies neither the six cut estimates nor a lower bound on the separation of their limits. [Barthe's criterion in Hardt–Moitra](https://proceedings.mlr.press/v30/Hardt13.pdf)
