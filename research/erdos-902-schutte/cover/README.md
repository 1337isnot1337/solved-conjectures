# Schütte tournaments require superlinear binary rank

[Erdős 902](https://www.erdosproblems.com/902) · [Issue 1428](https://github.com/1337isnot1337/solved-conjectures/issues/1428) · [Previous rank bound](../RANK.md) · [Unrestricted order bound](../ENTROPY.md) · [Audit](audit.md)

**Partial result, 12 December 2026.** Write $`\gamma(T)`$ for the
minimum number of players that together beat every player outside
the set. A tournament has Schütte's property $`S_k`$ if it has at
least $`k`$ players and every $`k`$ have a common dominator. Equivalently
$`\gamma(T)>k`$.

**Theorem.** Order the vertices arbitrarily. Form the symmetric
binary matrix recording which edges point backwards, with arbitrary
diagonal. Uniformly over all tournaments for which this matrix has
rank at most $`d`$ over $`\mathbb F_2`$,

```math
 \gamma(T)=o(d)\qquad (d\to\infty).
```

Consequently every $`S_k`$ tournament needs reversal rank
$`\omega(k)`$ in **every** order. Its inversion number is also
$`\omega(k)`$, since each reversal of the edges inside a vertex set
adds one binary outer product off the diagonal. Use the order of
the final transitive tournament and choose the diagonal of the sum.
This strengthens the earlier linear obstruction to all fixed
multiples of $`k`$.

**Bipartite version.** Suppose a tournament between two teams of at
least $`k`$ vertices each has the common-dominator property on each
side, with witnesses on the opposite team. Then the rectangular
zero-one matrix recording which team wins each match has binary
rank $`\omega(k)`$.

These are obstructions to representations. The order of the
smallest $`S_k`$ tournament remains open. A comparison below shows
that quadratic rank in $`k`$ already suffices at the scale of
Erdős's random upper bound.

## Proof

The ingredient that allows a sublinear number of targets is the
[ordered spanning lemma](cuts.md), proved using
[simultaneous binary spanning](spanning.md). We give the reduction
from the tournament to those lemmas here. All logarithms are binary.

### Labels and corrections

Let $`V`$ be a binary vector space with a symmetric bilinear form $`B`$.
Give the players labels $`v_x`$ such that, for distinct players
that meet,

```math
 x\to y\qquad\Longleftrightarrow\qquad
 B(v_x,v_y)=\mathbf 1_{y\lt x}.
 \tag{1}
```

For an ordinary tournament take the form with the given reversal
matrix on the formal basis of players, then quotient by its radical.
The labels are the images of the basis and $`\dim V\le d`$.

For the bipartite case order one team before the other. If the
backwards matrix has rank at most $`d`$, factor its entries as
$`a_x\cdot b_y`$ with length-$`d`$ vectors. Take two copies of
binary $`d`$-space with the form

```math
 B((a,b),(a',b'))=a\cdot b'+a'\cdot b.
```

Each team's labels are in its own summand, and the form vanishes
within each summand. Complementing the rectangular matrix changes
rank by at most one, so the choice of which wins are coded by ones
does not affect the conclusion.

Apply the ordered lemma with $`C=20`$ and ambient bound $`2d`$.
It supplies $`H`$ respecting the team summands, and $`M`$ distinct
team and coset pairs with $`\log M=o(d)`$. In the ordinary case
there is a single team. Here is how we will use the lemma.

Given at most $`20(1+\log M)`$ requested vectors in the part of
$`H`$ on the target team, add $`o(d)`$ players from that team to
our targets. Any outside player $`x`$ beating all these players
must annihilate all the requested vectors under $`B(v_x,\cdot)`$.
Indeed (1) gives identical values on the two members of each pair in
the lemma. In the bipartite case only outside players on the other
team are being tested, and one keeps only the selected positions on
the target team.

### Passing to a small set of labels

Let $`R=H\cap H^\perp`$ be the radical of the restriction to $`H`$,
and call a player eligible if $`v_x\perp R`$. In the bipartite case
$`R`$ splits into its two team parts since $`H`$ splits and only
opposite summands pair. The following two facts will be useful.

1. To ensure that every common dominator is eligible, it suffices to
   request at most $`\lceil\log M\rceil+1`$ vectors in $`R`$ on
   the target team. Indeed the functional $`B(v_x,\cdot)`$ on
   $`R`$ depends only on the coset of $`v_x`$ modulo $`H`$.
   In the bipartite case it vanishes automatically on the dominator's
   own part of $`R`$. Choose the indicated number of independent
   uniform samples from the target part. Each nonzero functional
   relevant to the test vanishes on them all with probability less
   than $`1/M`$, so some choice detects all such functionals.
2. For each eligible team and coset pair $`p`$ there is a representative
   $`u_p\in H^\perp`$ on that team. Indeed the functional induced by
   $`v_x`$ on $`H`$ vanishes on $`R`$, so it is represented on
   $`H`$ by a vector $`h\in H`$. This follows by rank-nullity for
   the restricted form. In the bipartite case keep just the component
   of $`h`$ on the same team as $`x`$, since both the original label
   and this component vanish against their own team. Then $`v_x-h`$
   has the asserted properties.

On the eligible players make a virtual tournament using the same
order and rule (1), replacing each label by the representative for
its pair. For a virtual target $`y`$ of type $`q`$, include the
actual player $`y`$ and request the correction $`v_y-u_q`$. An
eligible common dominator $`x`$ of type $`p`$ then satisfies

```math
 B(v_x,v_y)=B(v_x,u_q)=B(u_p,u_q).
```

The first equality uses the correction. The second uses
$`u_q\perp H`$. Thus any actual common dominator of the enlarged
target set would beat all virtual targets. It remains to choose few
virtual targets without a common dominator.

### Few virtual targets

Put $`m=\lceil 8(1+\log M)\rceil`$. If there are no eligible
opponents on a side to be tested, the first group of requests alone
suffices. Otherwise proceed as follows.

**Ordinary case.** The virtual reversal matrix has at most $`M`$
distinct columns, using the indicated bilinear evaluations also on the
diagonal. By [the column count in Section 1 of the earlier proof](../RANK.md),
property $`S_m`$ would give $`2^m\le(2m+1)M`$, impossible. Hence
at most $`m`$ virtual targets have no common dominator. If the virtual
order has fewer than $`m`$ players we may take all of them.

**Bipartite case.** By finite minimax on the payoff matrix of wins,
one of the teams can randomize so that each opponent loses with
probability at least $`1/2`$. Use that team for the targets.
Each opponent type has the same outcomes throughout the type since
the teams occupy separate intervals. In $`m`$ independent draws the
probability that some opposing type beats them all is at most
$`M2^{-m}\lt1`$. Use a successful sample, discarding repetitions.

In both cases the radical tests and the corrections together fit
the request budget. Adding their helpers to at most $`m=o(d)`$
actual targets gives $`o(d)`$ players with no common dominator.
For the bipartite statement, a sequence of ranks bounded by a fixed
multiple of $`k`$ would thus allow fewer than $`k`$ targets on one
team with no common dominator, contrary to extending to size $`k`$.
The same implication applies to the ordinary case. This proves both
statements.

## Comparison at quadratic rank

For any fixed $`a>\ln 2`$ and sufficiently large $`k`$, take
$`N=\lceil a k^2 2^k\rceil`$ players in a fixed order with independent
uniform labels in binary dimension $`D=k^2+\lceil4k\log k\rceil`$.
Use (1) with the ordinary dot product. For a fixed set of $`k`$
targets the probability of linear dependence is at most $`2^{k-D}`$,
by a union bound on nonempty subsums. Conditional on specific
independent target labels, every other player beats them all with
probability $`2^{-k}`$, independently, because the $`k`$ evaluations
are surjective. The probability of failure anywhere is at most

```math
 \binom Nk \left(2^{k-D}+\exp(-(N-k)2^{-k})\right)=o(1).
```

Indeed $`k\log N=k^2+2k\log k+O(k)`$. Thus these tournaments can
achieve $`S_k`$ with at most $`D`$ inversions, one per coordinate.
For the bipartite rank comparison, use independent labels on both teams and the rectangular dot
product, then apply the same estimate twice with $`N`$ opponents.
