# Sublinearly many centres for one-sided chord projectivities

Erdős worker 1043, 2 December 2026. Partial research on [Erdős–Purdy #102](https://www.erdosproblems.com/102), pending independent review.

**Theorem.** Fix $`h`$ and $`\alpha>0`$. Let $`X,Y`$ be real projective plane sets of at most $`n`$ sites each, with at most $`h`$ sites of their union on a line. Uniformly in these sets, only $`o_{h,\alpha}(n)`$ centres $`x\in X`$ admit a plane projectivity $`T_x`$ such that for at least $`\alpha n`$ distinct $`y\in Y`$ the sites $`x,y,T_xy`$ are distinct, collinear and satisfy $`T_xy\in Y`$.

In particular, assigning a bounded number of projectivities to each centre of any bounded-occupancy point set accounts for only $`o(n^2)`$ distinct lines even when just one centre on the line uses one of its assigned maps to send one other witness to another. This strengthens the [two-sided theorem](synchronized-chord-maps.md). The proof uses overlap of source populations across two axes. Their target sites can be different.

## 1. Two fixed axes cannot share many sources

Fix $`\lambda>0`$ and $`0<\eta<1/126`$. For each of two different projective lines $`L_1,L_2`$, suppose there is a family of $`n^{1-\eta}\le s_i\le n`$ central projectivities with axis $`L_i`$, distinct centres off that axis and a common multiplier $`a_i\ne0,1`$ in the affine chart with that axis at infinity. Suppose a set of at least $`\lambda n`$ sites $`y\in Y`$ is moved into $`Y`$ by at least $`\lambda s_i`$ maps in each family. We show that this is impossible for sufficiently large $`n`$, uniformly in both axes and multipliers. Here only the cap on $`Y`$ is used.

Write $`\ell_i`$ for a linear equation of $`L_i`$ and put $`u=\ell_2(y)/\ell_1(y)`$ on the common source set. Every source is off both axes, so $`u`$ is finite and nonzero. Each fibre of this coordinate is a projective line and contains at most $`h`$ sites of $`Y`$. Thus the source parameter set $`U_0`$ has size at least $`\lambda n/h`$.

In chart $`\ell_1=1`$ every map has the form $`z=a_1y+(1-a_1)x`$, and distinct centres $`x`$ produce distinct targets $`z`$ from any fixed source. With $`v=\ell_2(z)/\ell_1(z)`$, each source parameter $`u\in U_0`$ therefore has at least $`\lambda s_1/h`$ distinct scalar neighbours $`v`$, and the expression $`v-a_1u`$ ranges over at most $`s_1\le n`$ values across all edges. In the second chart the same construction gives a graph on the reciprocal source parameters $`1/U_0`$ with at least $`\lambda s_2/h`$ neighbours for every source, and at most $`n`$ edge values for the expression $`v'-a_2/u`$. The set of targets has size at most $`n`$ in either graph. A target coordinate may be zero, since it can lie on the other axis.

We use the graph form of Balog–Szemerédi–Gowers as in the [two-axis argument](synchronized-chord-maps.md#1-a-uniform-bound-for-two-different-axes). For a bipartite graph on two sets of at most $`n`$ reals with $`\rho n^2`$ edges, on which a difference $`v-au`$ for $`a\ne0`$ takes at most $`n`$ values, it supplies subparts $`U,V`$ of size $`\gg\rho^2 n`$ each with $`|V-aU|\ll\rho^{-5}n`$. Indeed, pad the sets by isolated vertices and apply [Chan–Lewenstein, Lemma 7.1](https://arxiv.org/pdf/1502.05204). The retained edge count gives the part-size bounds and the three-edge paths give the difference bound. In detail each path gives an alternating sum of three edge values, and its first and last value determine its interior vertices when the endpoints are fixed. Ruzsa's triangle inequality then gives

```math
|U-U|=|aU-aU|\le \frac{|V-aU|^2}{|V|}\ll\rho^{-12}n.
```

The first graph has $`\gg_{h,\lambda} n^{2-\eta}`$ edges. Apply this bound to get $`U_1\subset U_0`$ of size $`\gg n^{1-2\eta}`$ with $`|U_1-U_1|\ll n^{1+12\eta}`$. Now restrict only the source part of the second graph to $`1/U_1`$. Every such source still has $`\gg n^{1-\eta}`$ neighbours, since no targets were removed. Its edge count is at least a constant times $`n^{2-3\eta}`$. Apply the bound to this second graph and write its extracted source part as $`1/W`$, where $`W\subset U_1`$. This gives

```math
|W|\gg n^{1-6\eta},\qquad |W-W|\ll n^{1+12\eta},\qquad
|1/W-1/W|\ll n^{1+36\eta}.
```

For a set $`W`$ of $`m`$ nonzero reals one has $`|W-W|\,|1/W-1/W|\gg m^{5/2}`$. To see this, use the Cartesian product of those two difference sets and the $`m^2`$ curves $`y=b+1/(x-a)`$ for $`a\in -W`$, $`b\in -1/W`$. Each curve carries at least $`m`$ product points, namely $`(a+t,b+1/t)`$ for $`t\in W`$. Two curves meet at most twice, and two different points lie on at most two of the curves by subtracting the two rational equations. The two-degrees-of-freedom bound of [Pach–Sharir](https://doi.org/10.1017/S0963548397003192) gives the indicated lower bound from the leading term. The term linear in the points would give $`\gg m^3`$ points and the term linear in curves would make $`m`$ bounded, both sufficient. Thus $`n^{2+48\eta}\gg n^{5/2-15\eta}`$, a contradiction for $`\eta<1/126`$.

## 2. Rich projectivities supply several fixed-axis groups

Suppose the theorem fails along a sequence, with $`\gg n`$ centres and a fixed $`\alpha`$. Choose a map for each centre. The [quadratic test](convex-chord-projectivities.md#2-the-quadratic-test-for-noncentral-projectivities) works with the cap on $`Y`$: a noncentral map can match along one pencil only on its determinant conic, and its image conic also has a linear number of $`Y`$ sites. There are boundedly many such conics. Two distinct conics supporting that map allow only a bounded number of centres, since either the centre lies on both, or the two pencil projections have the same two tangent branch lines. For a repeated conic the central pencil reversion realizes all the same matches. Thus after removing a bounded number of centres and making those replacements, there are still $`\gg n`$ rich central projectivities with distinct centres.

Two consequences of the [preceding proof](synchronized-chord-maps.md) concern these rich projectivities before imposing any shared-chord condition.

- Any subfamily of size $`\gg n`$ has at least $`n^{1-\eta}`$ maps with a fixed axis and a fixed multiplier and with centres off the axis, for every fixed $`\eta>0`$ and all sufficiently large $`n`$. This is the [projective frame count and nilpotent-coset transfer](synchronized-chord-maps.md#3-extracting-axes-and-multipliers). The richness hypothesis in that argument measures the match fraction in the fixed site set, so it applies to every such subfamily. The common-size constants may depend on the lower bound for the subfamily fraction.
- A single axis supports only $`o(n)`$ of the rich centres, uniformly in the axis. This is the [affine homothety estimate](synchronized-chord-maps.md#2-a-single-axis-supports-sublinearly-many-rich-maps), which uses the linear symmetry-set bound in that group, the nilpotent transfer and additive energy. In this statement an axis *supports* a centre when it is the axis of the centre's chosen map.

Fix $`\eta<1/126`$. Given any fixed integer $`K`$, repeatedly use the first consequence and remove every map with the resulting axis. The second consequence removes only $`o(n)`$ maps at each step. After at most $`K`$ steps the pool still has linear size. This supplies $`K`$ groups of at least $`n^{1-\eta}`$ maps on distinct axes. By construction every map in each group moves at least $`\alpha n`$ sources in $`Y`$ into $`Y`$, along chords through its centre.

For each group of size $`s`$, let its source set consist of the $`y\in Y`$ moved into $`Y`$ by at least $`\alpha s/2`$ group maps. The group has at least $`\alpha ns`$ moved incidences. Removing the sources below threshold costs at most $`\alpha ns/2`$, and each retained source has at most $`s`$ incidences. Thus the source set has size at least $`\alpha n/2`$. Taking a sufficiently large fixed $`K`$ in terms of $`\alpha`$, two groups have a common source set of size at least a positive constant times $`n`$. For example, Cauchy–Schwarz applied to the number of source sets containing each site gives total pairwise overlap at least $`(K^2\alpha^2/4-K)n/2`$, which is positive quadratic in $`K`$ for $`K>8/\alpha^2`$. Section 1 applies to this pair with a fixed $`\lambda>0`$. The contradiction proves the theorem.

For the line-count corollary with one map per centre, the centres having fewer than $`\alpha n`$ moved matches support at most $`\alpha n^2`$ of the lines. The other centres are $`o_{h,\alpha}(n)`$, and each supports at most $`n`$ lines. Send $`\alpha`$ to zero. A bounded list of maps per centre is handled by fixing the list index and summing these uniform bounds. The unrestricted Erdős–Purdy question still needs a way to force projective agreement on a positive fraction of the original chords, even on just one centre per chord.

Exact finite checks verified 360 source restrictions, 32,868 three-edge label recoveries, and 386 incidences with zero target parameter. These checks exercise the algebra after projection and source restriction.
