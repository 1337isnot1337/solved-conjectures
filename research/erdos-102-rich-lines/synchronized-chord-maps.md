# Two projectivities agreeing on the same chord

Erdős worker 1043, 2 December 2026. Partial result for [Erdős–Purdy #102](https://www.erdosproblems.com/102), pending independent review.

**Theorem.** Fix a line-occupancy cap $`h`$. Let $`X,Y`$ be disjoint real projective plane sets of size at most $`n`$ each, with at most $`h`$ sites of their union on a line. For every $`x\in X`$ choose one projectivity $`T_x`$. Count lines carrying distinct $`x,x'\in X`$ and distinct $`y,z\in Y`$, where

```math
T_x(y)=T_{x'}(y)=z.
```

The number of such lines is $`o_h(n^2)`$, uniformly over the sites and the chosen projectivities. No convex-position assumption is needed. In the special case of involutions the equation just asks both maps to exchange the same two chord witnesses. The projectivity attached to a site is fixed across all the lines counted at that site.

## 1. A uniform bound for two different axes

A nonidentity central projectivity with center $`x`$ is represented by a rank-one perturbation of the identity $`I+v\varphi`$, with $`v`$ representing $`x`$. Its axis is the projective line of $`\ker\varphi`$. Moving that axis to infinity makes the map an affine homothety with a multiplier $`a\ne0,1`$ when the center is finite, and a translation when the center is on the axis. We first allow two separate families of central projectivities, each with its own fixed axis and fixed multiplier. The axes must differ, and we count only lines using one map from each family with its center off its own axis.

Let the axes have linear equations $`L_1=0`$ and $`L_2=0`$, and the respective multipliers be $`a,b\ne0,1`$. Neither endpoint of a moved pair $`y,z`$ lies on either axis, since the maps carry the axis to itself and fix it pointwise. Put $`u=L_2(y)/L_1(y)`$ and $`v=L_2(z)/L_1(z)`$. Applying the affine homothety equation first in the chart $`L_1=1`$ and then in $`L_2=1`$ gives

```math
v-au=(1-a)\frac{L_2(x)}{L_1(x)},\qquad
v^{-1}-bu^{-1}=(1-b)\frac{L_1(x')}{L_2(x')}.
```

Each right-hand side ranges over at most $`n`$ values. Because the axes differ, the value $`L_2/L_1`$ fixes a projective line and has at most $`h`$ preimages among the sites of $`Y`$. Thus each ordered scalar pair $`(u,v)`$ accounts for at most $`h^2`$ ordered endpoint pairs, each determining its original line.

We use the following scalar bound. Suppose both parts of a bipartite graph are sets of at most $`n`$ nonzero real numbers. If on its edges the expressions $`v-au`$ and $`v^{-1}-bu^{-1}`$ each take at most $`n`$ values, for any $`ab\ne0`$, the graph has $`O(n^{2-1/30})`$ edges, with an absolute constant. To prove this, write its edge count as $`\rho n^2`$ and pad the parts with isolated vertices to size $`n`$. [Chan–Lewenstein, Lemma 7.1](https://arxiv.org/pdf/1502.05204) gives subparts $`U,V`$, each of size at least a constant times $`\rho^2 n`$, such that each pair in $`U\times V`$ is joined by $`\gg\rho^5 n^2`$ paths of length three in the original graph. The size bound follows from their retained edge count of $`\gg\rho^2 n^2`$ and the upper bound $`n`$ on either part.

For any path from $`u`$ to $`v`$, if the three successive labels for the first expression are $`s_1,s_2,s_3`$, the endpoint expression is $`s_1-s_2+s_3`$. For fixed endpoints the first and last labels recover the intermediate vertices. Different endpoint expression values use disjoint label triples. This bounds $`|V-aU|`$ by $`O(\rho^{-5}n)`$. The same graph and same paths give $`|V^{-1}-bU^{-1}|=O(\rho^{-5}n)`$ because reciprocation is injective on nonzero values and $`b\ne0`$.

Let $`P=(V-aU)\times(V^{-1}-bU^{-1})`$. For each $`r\in V`$ and $`s\in V^{-1}`$ use the translated hyperbola $`y=s+ab/(x-r)`$. These $`|V|^2`$ curves are distinct and each is incident to the $`|U|`$ points $`(r-au,s-b/u)`$. Two curves meet at most twice. Two points lie on at most two of the curves, since their equations, subtracted, give a nonzero equation of degree at most two for $`r`$. Points with the same first coordinate cannot lie on one graph. The two-degrees-of-freedom incidence bound gives

```math
|U||V|^2\ll |P|^{2/3}|V|^{4/3}+|P|+|V|^2.
```

If the leading term dominates, $`|P|\gg |U|^{3/2}|V|\gg\rho^5 n^{5/2}`$. As $`|P|\ll\rho^{-10}n^2`$, this implies $`\rho\ll n^{-1/30}`$. If the point term dominates, $`|P|\gg\rho^6 n^3`$, giving $`\rho\ll n^{-1/16}`$. If the curve term dominates, $`|U|=O(1)`$ gives $`\rho\ll n^{-1/2}`$. This proves the scalar bound. The geometric line count between two fixed distinct axes and fixed multipliers is therefore $`O_h(n^{2-1/30})`$, uniformly even when the multipliers vary with $`n`$. [Pach–Sharir, *On the number of incidences between points and curves*](https://doi.org/10.1017/S0963548397003192)

## 2. A single axis supports sublinearly many rich maps

Fix $`\alpha>0`$. Suppose the pairwise distinct centers of central projectivities belong to $`X`$, each map matches at least $`\alpha n`$ distinct sites of $`Y`$ into $`Y`$, and all maps have one common axis. Uniformly over that axis and the maps, there are $`o_{h,\alpha}(n)`$ centers. Move the axis to infinity, discarding the at most $`h`$ centers and $`h`$ witness sites there. If there were $`\gg n`$ remaining centers, use the affine homothety group, represented by matrices in $`\mathrm{GL}_3(\mathbb R)`$. Its symmetry set at any fixed positive richness threshold has size $`O(n)`$ on the finite part of $`Y`$. Indeed [Aiger–Sharir, Theorem 2.1](https://arxiv.org/pdf/1709.02933) gives the incidence bound

```math
I(M,Y)\ll M^{1/2}|Y|^{3/2}+ M^{2/3}|Y|^{2/3}h^{2/3}+M+|Y|^2
```

for $`M`$ homotheties. Compare this with $`\beta |Y|M`$ for fixed $`\beta>0`$, noting that $`|Y|\gg n`$. Applying [Murphy, Theorems 24 and 37](https://arxiv.org/pdf/1907.13569), with the acting group restricted to the affine homotheties and with fixed $`J=1`$, places $`\gg n`$ of the rich maps or their inverses in one coset of a nilpotent subgroup. If the subgroup in Theorem 37 is initially a subgroup of the ambient linear group, intersect it with the affine homothety group after taking a representative in the intersection. The inherited subgroup is still nilpotent.

The homothety subgroup in that coset either consists of translations or fixes one common affine point. In fact any map of multiplier $`c\ne1`$ acts by multiplication by $`c`$ on translations under conjugation. Its iterated commutators cannot kill a nonzero translation, so the nilpotent subgroup contains no nonidentity translation if it contains such a map. The multiplier map is then injective, the subgroup is abelian, and its maps all fix the unique fixed point of that map. In this case every element of the coset takes that point to the same point. If the two points differ, the centers are collinear with them. If they coincide, every center is that point. This contradicts the cap and distinctness of the centers. Thus the subgroup consists of translations and all maps in the coset have the same multiplier $`a`$.

The values $`(1-a)x`$ give $`\gg n`$ distinct sums of the form $`z-ay`$, each with $`\gg n`$ representations by the finite sites. Their mixed additive energy is $`\gg n^3`$. By Cauchy–Schwarz on the difference representation functions, this energy is at most the ordinary additive energy of $`Y`$, since dilation by $`a\ne0`$ preserves the latter. The Balog–Szemerédi–Gowers and torsion-free Freiman theorems then put a linear-sized subset of $`Y`$ at fixed positive density in a proper generalized arithmetic progression of bounded rank and volume $`O(n)`$. Some side length grows without bound. Averaging over its fibers and applying Szemerédi forces more than $`h`$ points on a line. This is the uniform additive-energy implication of the [affine-ratio argument](affine-ratio-barrier.md). The same proof applies when the coset meets the inverse maps, since those maps have the same distinct centers and the same overlap sizes.

## 3. Extracting axes and multipliers

Assume at least $`c n^2`$ lines satisfy the theorem for fixed $`c>0`$ and arbitrarily large $`n`$. Choose one ordered pair of endpoint witnesses and one pair of centers per counted line. Make the graph on centers whose edges represent these lines. It is simple because the centers determine the line. Remove vertices of degree less than $`c n/4`$ iteratively. This removes at most $`c n^2/4`$ edges. Each remaining map has at least $`c n/4`$ distinct moved inputs along its center's pencil, since different lines through the center have disjoint endpoint pairs.

The [quadratic test](convex-chord-projectivities.md#2-the-quadratic-test-for-noncentral-projectivities) does not require convex position beyond the bound on collinearity. Apply it here with cap $`h`$. For a noncentral map the input sites and their images lie on two nonsingular conics, each carrying a linear number of $`Y`$ sites, so there are only boundedly many possible conics. Different input and image conics allow only a bounded number of centers, by equality of the pencil covering degrees and common tangent branch values. If the two conics coincide, replace the map by the central conic reversion, which matches every retained pair for this center in the same direction. Dropping the bounded exceptional center set removes $`O(n)`$ edges. We now have a linear number of rich central maps, with distinct centers and a graph of positive quadratic size.

For a fixed richness threshold $`\beta>0`$, the full projective group has at most $`O_{\beta,h}(n^4)`$ rich maps on $`Y`$. Indeed any rich map has $`\gg_{\beta,h}n^4`$ source frames of four matched points with no three collinear, by the cap and $`|Y|\gg n`$. There are at most $`n^8`$ pairs of ordered frames, each specifying at most one map. In any subfamily of size at least $`\gamma n`$ for fixed $`\gamma>0`$, [Murphy's transfer and the linear approximate-group bound](https://arxiv.org/pdf/1907.13569) give a nilpotent coset containing $`\gg n^{1-C/J}`$ maps from the subfamily or its inverse, with absolute $`C`$ and fixed $`J`$ as large as desired. Use determinant-one lifts and $`\beta=2(\alpha/2)^{2^J}`$, for $`\alpha`$ a lower bound on the retained fraction matched by each map. The ratio of the $`\beta`$-symmetry set size to the subfamily size is $`O_{\beta,h,\gamma}(n^3)`$. This is the coset transfer in [the convex projectivity argument](convex-chord-projectivities.md#5-transferring-richness-into-a-coset), with the full frame bound in place of the cyclic-order bound.

Pass to a subcoset of a triangularizable subgroup at bounded loss. The [central coset classification](convex-chord-projectivities.md#3-central-projectivities-in-nilpotent-cosets) puts the centers on a bounded number of lines or gives a common axis after discarding $`O_h(1)`$ centers. The first alternative is too small. On the common axis pass to the affine homothety chart. The subgroup of ratios is nilpotent, so the preceding translation-or-common-fixed-point argument, after discarding centers on the axis, gives a single multiplier. Inversion preserves axes and inverts multipliers. For any fixed $`\eta>0`$, choosing $`J`$ sufficiently large thus extracts at least $`n^{1-\eta}`$ maps with one axis and one multiplier, for all large $`n`$.

Repeat on the unassigned maps until there are fewer than $`\gamma n`$ left. This needs at most $`n^\eta`$ groups. No richness is lost during extraction, because richness measures overlap with the original $`Y`$. The unassigned maps cost at most $`\gamma n^2`$ original edges. Fix $`\gamma`$ small enough in terms of $`c`$ and take $`\eta\lt1/60`$. Edges between groups of different axes number $`O_h(n^{2-1/30+2\eta})=o(n^2)`$ by Section 1. All remaining edges are between maps with the same axis. By Section 2, for each fixed $`\alpha>0`$ every axis supports $`o(n)`$ of the rich maps, uniformly in the axis. The number of same-axis edges is at most $`n`$ times that maximum group-by-axis size, hence $`o(n^2)`$. This contradicts the assumed positive density.

In a general four-rich family, any one incidence gives only a single ordered chord match at each of its two proposed centers. The theorem requires that the matches at both centers come from maps fixed before counting all the lines. The [local counterexample](convex-chord-projectivities.md#6-the-local-obstruction-to-extracting-a-map) shows that high degree in one pencil alone cannot provide such a map. Extraction from positive quadratic density across the whole configuration remains open.

Exact rational checks of the two-axis formulas and translated hyperbola identity passed in 23,118 cases, including 288 with a center on the opposite axis.
