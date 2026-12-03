# Synchronized medium offsets rule out all transverse binary weights

**Erdős #217, issue #1188. Partial obstruction.** In the balanced four-cloud matching model with a common limiting long direction and nonparallel medium directions, no nontrivial common tight short-scale profile can have at most two atoms per cloud. This removes the [40–60 weight restriction](medium-offdiagonal-capacity.md). More generally, a surviving finite transverse profile needs both a larger support and a mismatch of the aligned atomic weights in at least one medium pair.

## Setting and synchronization

Use the hypotheses of [common long-axis collapse](common-long-axis-collapse.md). Write $`m=n/4`$ and $`r`$ for the common tight short scale. Each limiting cloud lies on a transverse line. For the two medium pairs, orient the projections along their respective center displacements. The medium limiting directions are nonparallel to the long direction, so projection on them is injective on each transverse line. For now assume finite cloud supports, with positive masses on their atoms.

Localize to the atoms with shrinking normalized packet radii, discarding $`o(m^2)`$ edges. This can be done simultaneously with the bounded-coordinate truncation for the first-order expansion. For a medium pair with center distance $`D`$, each packet product of projected coordinates $`a,b`$ then has distances in an $`o(r)`$-window about $`D+r(b-a)`$. The possible centered differences form a fixed finite set; in a pair these difference types are thus disjoint for all sufficiently large members of the sequence.

Pass to a subsequence on which the high medium mass divided by $`m^2`$ converges. If its limit is positive, both pairs have high mass, and the [high-edge support lemma](uncapped-high-cross-spectra.md) makes their endpoint supports translates within each pair. High mass in each pair lies entirely in the limiting aligned offset $`t_0`$. Write $`s=D+rt_0`$ for its physical-length center. The two centers $`s_1,s_2`$ satisfy $`|s_1-s_2|=o(r)`$. In fact there are $`\Omega(m)`$ high ranks of medium lengths. All but $`o(m)`$ such ranks have $`\Omega(m)`$ edges in *both* pairs, by the zero-degree defect estimate. Since only $`o(m^2)`$ edges of these ranks are outside the respective aligned windows, at least one exact length occurs in both windows.

If the high medium mass tends to zero, the medium matching fills the low ranks up to $`o(m^2)`$ edges. Hence there is a sequence of retained medium lengths with ranks $`j/m\to 2`$ from below and normalized deletion-plus-pin error tending to zero. To see this, in every fixed-width rank interval below $`2m`$, all but $`o(m)`$ ranks belong to medium and have deletion-plus-pin count $`o(m)`$ by the low defect budget, or one can choose a small fixed defect threshold and send it to zero diagonally. For a length of any one difference type $`t`$ in a medium pair, the packet products with $`b-a=t`$ are a matching on the packets. Thus the degree-one edge capacity, in units of $`m`$, is
```math
c(t)=\sum_{b-a=t}\min(p(a),q(b))\le1,
```
where $`p,q`$ are the endpoint probability weights. The error is $`o(m)`$ plus the retained pins at that length. A rank $`j/m\to2`$ forces capacity one in each pair, passing to a further subsequence with fixed difference types. Capacity one means that the supports and the weights are exact translates; it occurs at only one type in each pair since the supports are finite and nonempty. The same exact length lies in both aligned windows, again proving $`|s_1-s_2|=o(r)`$.

In either case, recenter each endpoint pair by its translation so that the supports are indexed by the same set $`K\subset\mathbb R`$ and the aligned type has difference zero. All edges whose two atom indices disagree are called off-aligned. They have only $`o(m^2)`$ high mass and their difference types are separated from zero. Because the two physical aligned windows coincide up to $`o(r)`$, any exact medium length meeting an off-aligned packet product is disjoint from the aligned products in **both** pairs.

## Off-aligned mass versus pure rank capacity

For medium pair $`i`$, define
```math
O_i=1-\sum_{a\in K_i}p_i(a)q_i(a),\qquad
C_i=\max_{d\ne0}\sum_{b-a=d}\min(p_i(a),q_i(b)).
```
For singleton supports put $`C_i=0`$. A low exact length meeting any off-aligned product has only off-aligned retained edges, and at most $`(C_1+C_2)m+o(m)`$ such edges plus its own pins. This follows by counting on the smaller side of each packet product and using $`d\le 1+\binom d2`$ for vertex degree $`d`$. The sum of low pins and deleted edges is $`o(m^2)`$. For each fixed $`\eta>0`$, discard the $`o(m)`$ ranks with that per-rank error exceeding $`\eta m`$. All other off-aligned lengths have original rank at most $`(C_1+C_2+\eta+o(1))m`$. The mass of the prefix of the distinct ranks yields the necessary inequality
```math
O_1+O_2\le\tfrac12(C_1+C_2)^2\le C_1^2+C_2^2.
```

If $`K_i`$ has two points, each nonzero difference uses just one packet product, so $`C_i^2`$ is at most that product's mass. The *other* off-aligned product has positive mass. Hence $`O_i>C_i^2`$ for every binary pair, with equality $`O_i=C_i^2=0`$ for a singleton pair. This contradicts the necessary inequality whenever at least one pair is binary and all supports have at most two points.

There is also a general weight obstruction. Put $`P_i=\max_{a}p_i(a)`$, and let $`\Delta_i=\frac12\sum_a|p_i(a)-q_i(a)|`$ on the aligned support. The overlap of $`p_i`$ with any nonzero translate of itself is at most $`1-P_i`$. Indeed on the arithmetic orbit of a largest atom, the absolute first differences sum to at least $`2P_i`$, since the weight sequence rises to that atom and eventually returns to zero. The overlap identity for total variation then gives the claim. Changing the translated copy to $`q_i`$ increases overlap by at most $`\Delta_i`$, by the triangle inequality. Therefore
```math
C_i\le 1-P_i+\Delta_i,\qquad O_i\ge1-P_i.
```
In particular a nontrivial pair with $`\Delta_i<\sqrt{1-P_i}-(1-P_i)`$ satisfies $`O_i>C_i^2`$. If both medium pairs have identical endpoint weights, every nontrivial one meets this strict condition and the singleton cases contribute zero. This excludes every nontrivial finite profile in the zero-high-medium branch, and more generally excludes equal aligned weights even in the positive branch.

This is a restriction on the balanced four-cloud matching template, not a derivation of it. Larger supports with differing weights are not excluded, and the unrestricted [Erdős #217](https://www.erdosproblems.com/217) remains open.
