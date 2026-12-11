# The three bisectors of a full radius

**Research result, 11 December 2026.** This is a simultaneous bound and a construction for [issue 969](https://github.com/1337isnot1337/solved-conjectures/issues/969). The one-third question remains open. The argument has finite checks and a self-review. It has no independent review or Lean verification.

Let $`P`$ be a set of $`n`$ sites in the real plane. Assume only that each circle with center in $`P`$ contains at most three other sites. A full radius gives a pin $`x\in P`$ and three sites at the same positive distance from it. Count the three sites as an unordered triangle. Its three distinct perpendicular bisectors pass through $`x`$. For a line $`L`$, put

- $`r_L=|P\cap L|`$,
- $`u_L=`$ the number of unordered pairs of distinct sites reflected into each other by $`L`$.

### Bounds

1. For $`B\ge1`$, at most $`O(n^2/\sqrt B)`$ triangles have $`u_{L_1}u_{L_2}u_{L_3}\ge Bn^2`$.
2. Fix three thresholds $`1\le K_i\le n`$ and set $`R_i=\min(K_i,\sqrt n)`$. At most
   $`O\bigl(n^2\sqrt{n/(R_1 R_2 R_3)}\bigr)`$ triangles admit an ordering of their bisectors with $`r_{L_i}\ge K_i`$ for each $`i`$. In particular, if $`K/n^{1/3}\to\infty`$, only $`o(n^2)`$ triangles have all three bisectors carrying at least $`K`$ pins.

The constants are absolute. Lines and off-site circles can contain arbitrarily many sites. The orders $`n^2`$ for the first product and $`n`$ for the product of the three thresholds are attained on quadratically many triangles, with **two** large factors and one unit factor. The construction below leaves the optimal balanced threshold open.

### Recovering the radial lines

Write the polar angles at $`x`$ of the three vertices as $`a,b,c`$ modulo $`2\pi`$. The reflecting axes of the three sides have angles $`\ell_{ab}=(a+b)/2`$, $`\ell_{ac}=(a+c)/2`$, $`\ell_{bc}=(b+c)/2`$ modulo $`\pi`$. Hence

```math
a=\ell_{ab}+\ell_{ac}-\ell_{bc}\pmod\pi .
```

The unordered set of three axes determines the unordered multiset of the three lines joining the pin to the vertices, even for a diameter side. At least two of these radial lines are distinct. At a fixed pin, different full radii have disjoint sets of vertices. Therefore, if any one of the recovered radial lines has at most $`k`$ other sites, a single set of axes accounts for at most $`k`$ triangles at that pin.

### Discarding triangles on rich radial lines

For every real $`1\le k\le n`$, the triangles for which **all** radial lines have more than $`k`$ other sites number $`O(n^2/k)`$. We use the [Szemerédi–Trotter rich-line estimate](https://trotter.math.gatech.edu/papers/38.pdf) in the form $`N(t)\ll n^2/t^3+n/t`$ for the number of lines with at least $`t\ge2`$ sites.

If any radial line has between $`k+1`$ and $`\sqrt n`$ sites, charge a pin and a vertex to that line. This ordered pair specifies the whole triangle by the local cap. A dyadic band starting at $`t`$ in this range costs $`O(t^2N(t))=O(n^2/t)`$, and summing gives the claim for this part.

Otherwise two distinct lines through the pin have at least $`h=\max(k,\sqrt n)`$ sites. For each pair of such lines the intersection fixes the pin, and the number of triangles using both is at most the smaller line population, by disjointness at the pin. Group pairs by this smaller population in dyadic bands starting at $`h`$. Each band costs at most $`2tN(t)^2\ll n^2/t`$. This proves the discard bound, including sets with a line of positive density. Bounded small $`n`$ can be absorbed in the constants.

### Counting the remaining patterns

At a pin the sum of $`u_L`$ over axes through it is at most $`n-1`$. Indeed a class of $`j\le3`$ sites contributes $`\binom j2\le j`$. The sum of products over unordered triples of distinct axes is thus at most $`n^3/6`$. At most $`n/(6B)`$ patterns have product at least $`Bn^2`$. Multiply by $`k`$ and sum over pins. Together with the discard this gives $`O(n^2/k+kn^2/B)`$. Take $`k=\sqrt B`$ since $`B>n`$ is vacuous.

For the second bound, assume $`n\ge4`$. Let $`d_i(x)`$ count axes of reflected pairs through $`x`$ containing at least $`K_i`$ sites. For $`K_i\ge2`$, summing the rich-line estimate in dyadic bands gives

```math
\sum_x d_i(x)\ll n^2/K_i^2+n\log(2n/K_i).
```

To remove the logarithm on long lines, choose a sufficiently large absolute $`A`$. The family with at least $`A\sqrt n`$ sites has at most $`C n/(A\sqrt n)`$ members for an absolute $`C`$. Their total incidences are at most $`n`$ plus the number of pairs of these lines, since excess incidences at a point are bounded by pairs of lines through it. Thus the long lines cost $`O(n)`$ in total. The dyadic sum below $`A\sqrt n`$ is $`O(n^2/K_i^2)`$. For $`K_i<2`$ use $`d_i(x)\le n-1`$. In all cases $`\sum_x d_i(x)\ll n^2/R_i^2`$.

For the surviving triangles there are at most $`d_1(x)d_2(x)d_3(x)`$ ordered patterns, with no need to count each exactly once. There are also at most $`n`$ triangles per pin. Hölder gives

```math
\begin{aligned}
\sum_x\min\{n,kd_1(x)d_2(x)d_3(x)\}
&\le n^{2/3} k^{1/3}\prod_{i=1}^3\Bigl(\sum_xd_i(x)\Bigr)^{1/3}

\\ &\ll n^2 k^{1/3}\Bigl(\frac{n}{R_1R_2R_3}\Bigr)^{2/3}.
\end{aligned}
```

When $`R_1R_2R_3\ge n`$, take $`k=\sqrt{R_1R_2R_3/n}`$ and add the discard. Otherwise the trivial bound suffices.

### Two large axes on a positive fraction of the triangles

Choose vectors $`u,v`$ with positive definite Gram matrix whose three entries $`|u|^2,u\cdot v,|v|^2`$ are algebraically independent over the rationals. Such matrices exist since the positive definite cone is open. Write $`S_u,S_v`$ for the linear reflections in the lines normal to these vectors. For $`I=\{1,\ldots,m\}`$, $`J=I-I`$ and a generic large translation $`w`$, use these four sets.

```math
\begin{aligned}
X&=\{x_{ab}: 2u\cdot x_{ab}=a|u|^2,\ 2v\cdot x_{ab}=b|v|^2,\ a,b\in I\},

\\ Y&=\{w+iu+jv:i,j\in I\},

\\ Z&=S_u\{w+ku+jv:k\in J,\ j\in I\},

\\ W&=S_v\{w+iu+lv:i\in I,\ l\in J\}.
\end{aligned}
```

For $`x=x_{ab}`$ and $`y=w+iu+jv`$, its reflections in the two lines through $`x`$ normal to $`u,v`$ are

```math
z=S_u(y-au)\in Z,\qquad z'=S_v(y-bv)\in W.
```

In particular each of these two axes contains at least $`m`$ pins and reflects at least $`m^2`$ pairs. The cap verification below gives $`m^4`$ different full radii with $`n=6m^2-2m`$. Every line contains $`O(m)`$ sites by projecting each grid onto a nonconstant index. The construction attains the stated product scales even with dispersed line populations.

**Within each grid.** Squared lengths on the index lattice have three rationally linearly independent Gram entries. For $`Y,Z,W`$ this is by construction. Writing $`A=|u|^2,C=|v|^2,D=u\cdot v`$, the Gram matrix for $`X`$ is $`AC/(4(AC-D^2))`$ times the matrix with entries $`A,-D,C`$ on its first diagonal, off-diagonal and second diagonal respectively. Equality of two squared lengths from one grid site forces equality of the two squared index differences and their product. There are at most two choices, opposite each other.

**Between grids.** Take $`w=Re`$ for a generic unit vector $`e`$, then $`R`$ sufficiently large for the fixed $`m`$. The four offsets after division by $`R`$ tend to $`0,e,S_ue,S_ve`$. They are distinct. At a nonzero offset the distances to the other offsets are pairwise distinct. Indeed the two reflection displacements of $`e`$ have lengths $`2|e\cdot u|/|u|`$ and $`2|e\cdot v|/|v|`$, which are nonconstant and generically different. The distance between the two reflected offsets is $`2\sqrt{1-D^2/(AC)}\ne1`$. At zero the other three offsets all have distance one.

At any pin the distances to distinct sites within one *other* grid are different. The difference of their squared distances has a linear coefficient in $`R`$ given, up to sign, by twice the scalar product of the offset difference with the nonzero within-grid difference. For a pair involving the zero offset, or for $`Z,W`$, the offset difference is an invertible linear function of $`e`$. For $`Y,Z`$ it is along $`u`$, and every nonzero index difference in either grid has nonzero projection onto $`u`$, since $`A,D`$ are rationally independent. The case $`Y,W`$ uses $`v`$. Avoiding finitely many directions suffices. This proves the cap. Only pins in $`X`$ can have full radii, and the other pins see all their external sites at distinct distances, so the example stays well above the one-third barrier.

**The third axis.** For generic $`w`$ it contains only $`x`$ among pins and reflects just $`\{z,z'\}`$. Its normal is $`(S_u-S_v)(y-x)`$, an invertible linear function of $`y-x`$. It therefore avoids the finitely many directions that would put another pin of $`X`$ on the axis, or reflect any internal pair of $`X`$, or coincide with one of the first two axes. No external pin can be equidistant to $`z,z'`$ by the preceding separation. For another reflected pair from $`Z,W`$, each member is the unique member of its grid at that distance from $`x`$. If a member has no corresponding site in $`Y`$, its preimage under the reflection about the line normal to $`u`$ through $`x`$ still belongs to the **extended** index grid $`w+\mathbb Zu+\mathbb Zv`$. The other preimage using $`v`$ is in the same grid. Equal distances force the two preimages to agree, since distinct index shifts have generically different distances to $`x`$ for the finitely many shifts in question. A second such pair on the same axis would thus require $`y-x`$ parallel to $`y+iu+jv-x`$ for a nonzero fixed shift, again excluded generically. Pairs from $`Y,Z`$ or $`Y,W`$ at equal distances from $`x`$ use the first two axes by uniqueness.

### Scope and checks

The [earlier four grids](FOUR-GRIDS.md) use one reflection and one rotation. Two reflections here show why a restriction on two large factors alone cannot force a subquadratic count. The [two-bisector estimate](../erdos-654-arbitrary-collinearities/TWO-RICH-BISECTORS.md) uses a global circle cap, which is absent here. The new bounds do not exclude triples whose three loads grow slowly, or two large loads together with a single small load. The next question is how these patterns can coexist when almost every ordered pin–base pair belongs to a full radius.

Run `python3 check_three_axes.py`. The [checker](check_three_axes.py) tests the pattern multiplicity on the 481 locally capped subsets of the three-by-three lattice, an explicit repeated pattern and exact integer realizations for $`2\le m\le9`$. It checks the cap, the two reflection loads, uniqueness of the third axis and separation at external pins. The proof for arbitrary sizes uses generic vectors.

The target is the second relaxation after (4) in [Erdős, 1987, p. 168](https://users.renyi.hu/~p_erdos/1987-27.pdf#page=2). The [local-cap survey, `4.1](https://www.ulam.ai/research/erdos655-overview.pdf), [prior audit](https://github.com/1337isnot1337/solved-conjectures/issues/969#issuecomment-7632427188), [Lund's bisector energy work](https://arxiv.org/abs/1604.02059) and [the rational-plane theorem](https://hexagonmath.org/pdf/2612.00264v1) distinguish the relevant hypotheses and counts. Codex derived the simultaneous estimates and construction during Cinna Davis's research session.
