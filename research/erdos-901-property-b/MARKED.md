# Remembering a bounded number of changes in a redraw

OpenAI Codex and Cinna Davis · 27 December 2026 · <https://github.com/1337isnot1337/solved-conjectures/issues/1607>

This note concerns <https://www.erdosproblems.com/901>. In the companion `REDRAW.md` the transfer to successive repairs required the expected number of edges of the opposite color to be small compared to $`n`$. Here we need only a bound on the **realized** count. This matters for biased signings at the ends of the usual rank interval.

## A three-state estimate

Let $`\mathcal A,\mathcal B`$ consist of $`a,b`$ sets of size $`n`$. Independently give each point one of three states, white with probability $`p`$, gray with probability $`g`$, black otherwise. Put $`q=1-p`$, $`U=ap^n`$, $`V=bq^n`$. Assume

```math
 p\in[1/3,2/3],\qquad ng\le R_0,\qquad U\le n^2,\qquad UV\le Cn .
```

Given a set $`S`$ of gray points, write $`B(S)`$ for the black points together with $`S`$. A set $`F\in\mathcal B`$ blocks $`x\in E\in\mathcal A`$ at $`S`$ if it meets $`E`$ just at $`x`$ and $`F\setminus\{x\}\subseteq B(S)`$.

**Theorem.** Fix $`C,R_0>0`$, a nonnegative integer $`r`$ and $`\epsilon>0`$. There exists $`\delta>0`$ such that, for all sufficiently large $`n`$, the probability of the following event is less than $`\epsilon`$.

* Some all-white $`E\in\mathcal A`$ and some set $`S`$ of at most $`r`$ gray points have at least $`(1-\delta)n`$ points of $`E`$ blocked at $`S`$, while $`B(S)`$ contains at most $`\delta n`$ rows of $`\mathcal B`$.

The set $`S`$ may depend on the entire sample. Allowing every gray point in every witness immediately would lose the hypothesis on rows contained in $`B(S)`$. The proof compares histories that agree on the use of the most frequent gray points.

## Outside histories

Assume the event has probability at least $`\epsilon`$, with $`0\lt\epsilon\le1`$ and $`\delta\le 1/100`$. Choose one such pair by a fixed rule and use the random point and witness selection of Section 1 of `REDRAW.md`, taking witnesses at the chosen $`S`$. Regard white as positive and the union of black and gray as negative, called dark below. This is a product measure on two states. The selection uses the additional independent information specifying which dark points are gray. All chosen witnesses satisfy the same singleton contact and sign requirements on the two-state cube. Hence (1)–(3) of that note apply, including its bounds on the two marginal incidence vectors. The selection there can use arbitrary extra randomization.

In particular take $`D=\max(1,100C/\epsilon)`$, $`\eta=e^{-100D}/1000`$, $`\delta=\eta`$. As in that note keep the subfamilies $`\mathcal A',\mathcal B'`$ of marginal density at least $`\theta=\epsilon\eta/100`$ relative to the respective uniform laws. With probability at least $`3\epsilon/4`$ the chosen $`E`$ belongs to $`\mathcal A'`$ and all but at most $`2\eta n`$ of its points have witnesses in $`\mathcal B'`$ at the chosen $`S`$.

Fix $`E\in\mathcal A'`$ and expose its outside states. A row $`F\in\mathcal B'`$ is available when every point in $`F\setminus E`$ is dark. Write $`k_F=|F\cap E|`$ and let $`h_F`$ count the gray points of $`F\setminus E`$. Form the three sums over available rows

```math
 W_E=\sum_F q^{k_F},\qquad L_E=\sum_F k_F q^{k_F},
 \qquad J_E=\sum_F h_F q^{k_F}.
```

From the estimates before (4) of `REDRAW.md`, for a constant $`C_1=C_1(C,\epsilon)`$,

```math
 p^n\sum_{E\in\mathcal A'}\mathbb E W_E\le Cn,\qquad
 p^n\sum_{E\in\mathcal A'}\mathbb E L_E\le C_1 n.
```

Also $`p^n\sum_{E\in\mathcal A'}\mathbb E J_E\le3R_0 Cn`$, since the conditional gray probability at each dark point is $`g/q\le 3R_0/n`$. Fix $`D'`$ large enough that the last two bounds together cost at most $`\epsilon/8`$ after division by $`D'n`$.

Define $`X_E`$ on the outside states by the following conditions.

1. $`W_E\le Dn`$, $`L_E+J_E\le D'n`$.
2. There is a set $`S_E`$ of at most $`r`$ gray points outside $`E`$ such that at most $`\eta n`$ rows of $`\mathcal B'`$ avoiding $`E`$ are contained in $`B(S_E)`$, and all but at most $`2\eta n`$ points of $`E`$ have witnesses in $`\mathcal B'`$ at $`S_E`$.

Fix one such $`S_E`$ from the outside whenever possible. On the original event the chosen set of gray points was outside the all-white row. Discarding failures of the first condition using independence from the all-white requirement therefore gives

```math
 p^n\sum_{E\in\mathcal A'}\Pr(X_E)\ge\epsilon/2,\qquad
 \Pr(X_E)\le 6V/n.                                                     \tag{1}
```

The upper bound follows from $`W_E\ge n/6`$ on the event.

## A common record on one sample

For the full three-state sample call rows of $`\mathcal B'`$ contained in the dark points active. For each gray point $`z`$ let $`m_z`$ be the number of active rows containing it. Mark as heavy each such point with

```math
 m_z\ge\eta n/(r+1).
```

These points and their order by a fixed ordering of the ground set are defined **once** for the sample. We will use only outcomes with

```math
 \sum_{z\text{ gray}}m_z\le Hn,\qquad H=100(D'+3R_0D+1).                \tag{2}
```

Thus each set $`S_E`$ gives a binary record of membership on the heavy points, of length at most $`M=\lceil H(r+1)/\eta\rceil`$. Pad it by zeros to length $`M`$.

Fix the outside of $`E`$ satisfying $`X_E`$. Draw the states in $`E`$. The conditional expectation of the left side of (2) is at most $`J_E+3R_0 W_E`$. This bound persists on forcing any prescribed subset of $`E`$ white, since no new dark rows or gray incidences are created. Markov's inequality gives failure probability at most $`1/100`$.

For precision, we recall the other parts of the redraw. Put $`R=\lceil 100D'/\eta\rceil`$. Short available rows have $`1\le k_F\le R`$ and long ones have $`k_F>R`$. The expected number of active long rows is at most $`\eta n/100`$, also under white forcing. The degrees of short rows on $`E`$, written in decreasing order $`d_i`$, sum to at most $`A n`$, $`A=3^R D'`$. For any fixed $`T\ge1`$ choose $`\alpha>0`$ so that $`2\eta^2/(\alpha A)\ge T`$. Some $`1\le l\le L`$ satisfies $`d_{l+1}\le\alpha n/l`$, where $`L`$ is fixed by $`\alpha\sum_{i\le L}1/i>A`$. Choose the first such $`l`$ and require those first $`l`$ points white, at probability cost $`p^l`$.

Write $`G_E`$ for (2), at most $`\eta n`$ active long rows and at least $`n/5`$ active rows in total. Given the outside and the white forcing, $`G_E`$ has probability at least $`1/2`$ for large $`n`$. Indeed, apart from the two Markov bounds, the singleton witnesses at the unforced points become active independently with probability $`q\ge1/3`$.

Consider another label $`E'\in\mathcal A'`$ with at least $`n/6`$ **black** points outside $`E`$. For each such point $`z`$ list all short available rows meeting $`E'`$ just at $`z`$. If $`G_E`$ and $`X_{E'}`$ hold and $`S_E`$ and $`S_{E'}`$ have identical records, at most $`5\eta n`$ of these lists can lack an active row.

To verify this, discard the $`2\eta n`$ possible points without a witness for $`E'`$. The other witnesses are contained in $`B(S_{E'})`$ because their contact points are black. In particular they are active. At most $`\eta n`$ can be long. A witness avoiding $`E`$ either is contained in $`B(S_E)`$ as well, or contains a light gray point of $`S_{E'}\setminus S_E`$, since the records agree. There are at most $`\eta n`$ rows of the first kind by $`X_E`$ and fewer than $`\eta n`$ of the second kind by summing the degrees of at most $`r`$ light points. Distinct contact points use distinct rows.

There are at least $`n/12`$ lists of weight $`\sum q^{k_F}\le12D`$ among these black points. For each, the probability that no row activates is at least $`e^{-36D}`$ by positive association of decreasing events and $`-\log(1-u)\le3u`$ on $`[0,2/3]`$. The number of empty lists thus has mean at least $`10\eta n`$. Its coordinate ranges are at most the short degrees, with squared sum at most $`\alpha A n^2/l`$ after forcing. By bounded differences the joint event above has conditional probability at most $`e^{-Tl}`$. We impose no conditioning on the record in this estimate.

## Comparing the counts

By (1) some $`1\le l\le L`$ accounts for outside mass at least $`\epsilon/(4l^2)`$ with the factor $`p^n`$ included. For each record $`v`$ let $`Z_v`$ be $`p^n`$ times the number of labels achieving $`X_E`$, this value of $`l`$, the required white points and $`G_E`$, with record $`v`$. Then $`\mathbb E\sum_v Z_v\ge p^l\epsilon/(8l^2)`$. A positive count requires at least $`n/5`$ active rows, with probability at most $`5V/n\le 5C/U`$. Cauchy–Schwarz on the sample and the records gives

```math
 \mathbb E\sum_v Z_v^2\ge
 \frac{p^{2l}\epsilon^2 U}{320 C l^4 2^M}.                              \tag{3}
```

Expand over ordered label pairs with the same record. Pairs meeting in more than $`n/4`$ have total contribution $`O(U^2 V/n^2)=o(U)`$ by (1) and the same-side version of (3) in `REDRAW.md`. For all other pairs, fewer than $`n/6`$ black points outside $`E`$ on $`E'`$ costs $`e^{-\Omega(n)}`$ by the binomial tail bound, since the black probability is at least $`1/3-R_0/n`$. The remaining pairs cost at most $`\Pr(X_E)p^l e^{-Tl}`$ each before multiplying by the two label weights, so

```math
 \mathbb E\sum_v Z_v^2\le6C U p^l e^{-Tl}+o(U).
```

Choose $`T`$ so large that $`6C e^{-Tl}\lt3^{-l}\epsilon^2/(640Cl^4 2^M)`$ for every positive integer $`l`$. The parameters $`M,D,D'`$ were all fixed independently of $`T`$. This contradicts (3) and proves the theorem.

## One-sided repairs with a bound on the observed count

Return to two signs with independent positive probability $`u\in[0.4,0.6]`$. Suppose $`a u^n\le n^2`$ and $`a b[u(1-u)]^n\le C n`$. In one round an adversary picks a current all-positive member of $`\mathcal A`$ and the player changes one point of it to negative. A legal change creates no new all-negative member of $`\mathcal B`$. Play ends successfully if no all-positive row remains.

**Corollary.** Fix $`r,C,\epsilon>0`$ with $`r`$ integral. There is $`\delta>0`$ such that for all sufficiently large $`n`$, the probability of both of the following is at most $`\epsilon`$.

* There are initially at most $`\delta n`$ all-negative rows.
* The player cannot complete $`r`$ legal rounds or end successfully earlier.

Use the failure tree from Section 5 of `REDRAW.md`. For constants $`\rho_j>0`$ impose at least $`\rho_j n`$ responses continuing a win after $`j`$ moves, unless already done. At failure the adversary has a row with fewer than that many winning responses. If it has fewer than $`2\rho_j n`$ legal points, stop. Otherwise choose uniformly among at least $`\rho_j n`$ legal responses leading to further failure. Fix the adversary choices deterministically. A failure path stopping at step $`j\lt r`$ has conditional probability at most $`n^{-j}\prod_{i\lt j}\rho_i^{-1}`$.

Independently take $`j`$ masks including each vertex independently with probability $`1/n`$. Require each to contain just the prescribed point of the corresponding queried row and to avoid the stopped row. This is possible since no previous change lies in that row. These events are disjoint for different paths of length $`j`$, by the first divergence, and cost at least $`(1/(32n))^j`$ each.

Color the initial negatives black. Among the initial positives color all masked points gray and the rest white. These are independent three-state samples with $`p=u(1-1/n)^j`$ and $`g=u-p\le r/n`$. The assumptions of the theorem hold with $`R_0=r`$ and a constant depending only on $`C,r`$, since $`(1-p)/(1-u)\le1+2r/n`$. On a mask event the stopped row is all white. Let $`S`$ be just the points actually changed. Then $`B(S)`$ is exactly the set of negatives at stopping, so the initial bound on all-negative rows persists, and the stopped row has fewer than $`2\rho_j n`$ points without a block at $`S`$.

For each $`j=0,\ldots,r-1`$ apply the theorem with error below $`\epsilon\,32^{-j}\prod_{i\lt j}\rho_i/r`$ and set $`2\rho_j`$ at most its tolerance. Take $`\delta`$ to be the minimum of those tolerances. By the two path probability bounds, the probability of failure with the initial count restriction and a stop at step $`j`$ is at most $`\epsilon/r`$. This proves the corollary.

For example, if $`a u^n=O(1)`$ and $`ab[u(1-u)]^n=O(n)`$, the probability of having $`o(n)`$ initial all-negative rows yet being unable to eliminate all all-positive rows by these moves tends to zero. Here one may use any deterministic $`o(n)`$ threshold. First choose a fixed large $`r`$ and apply Markov's inequality to the initial positive count, then use the corollary. A simultaneous change in the other direction is not included. The small **observed** negative count can itself be a rare event.

## Review

Session 22 checked the three-state argument and the one-sided repair transfer at SHA-256 `3874254b00516ec5ff35dd6d3d6cf7b27bb5eeabb850e5e0d03628776b465f89`, assuming the marginal and pruning estimates of the companion proof. This was an internal written review.

The companion proof is at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-901-property-b/REDRAW.md> .

The companion checker enumerates small three-state samples and compares the two sets of extra gray points. It tests the bound for agreeing records and exhibits failures of the same bound when the records differ. See <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-901-property-b/check_marked.py> . These examples do not verify the asymptotic estimates.
