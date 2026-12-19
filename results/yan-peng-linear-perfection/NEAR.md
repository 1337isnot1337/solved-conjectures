# A spanning embedding lemma for linear patterns

[Density argument](EXACT.md) · [Local estimates](PLACEMENT.md) · [Core](CORE.md) · [Completing the embedding](STARS.md)

We work with simple hypergraphs. We call the vertices of a pattern **positions** and those of the host **colors**. Here and throughout this proof $`r\ge3`$ is fixed. A linear $`r`$-graph has at most one edge containing any pair of vertices.

## Statement

Fix $`c,C,\kappa>0`$. There exists $`\lambda>0`$ with the following property along any sequence with $`t\to\infty`$. Suppose that $`F`$ is a linear $`r`$-graph on $`t`$ positions with at least $`ct^2`$ edges and $`J`$ is an $`r`$-graph on $`t`$ colors. In $`J`$ designate $`o(t)`$ edges forming vertex-disjoint stars. In a star the edges have a common center and are otherwise disjoint. Call the other vertices in those edges leaves. A single edge is allowed, with any one specified center.

* Every two colors that are not in a common designated edge have at least $`\kappa t^{r-2}`$ **ordered** completions to an edge of $`J`$.
* Count only missing $`r`$-sets containing no pair from a common designated edge. Their total number is $`o(t^{r-1})`$. For each color the number of ordered completions to such a missing set is at most $`Ct^{r-2}`$, and for a leaf at most $`\lambda t^{r-2}`$.

For all sufficiently large indices there is a bijection of positions to colors taking every edge of $`F`$ to an edge of $`J`$ and using every designated edge. The empty family of stars is allowed.

The exclusions in the second hypothesis are justified once the designated edges are used. Linearity precludes any other pattern edge containing two positions from the same planted edge. A center with many leaves is allowed to have the larger bound $`Ct^{r-2}`$.

## Quantities to control

Call the missing sets counted above forbidden. For a set $`T`$ of at most $`r`$ colors put

```math
p(T)=t^{|T|-r}\cdot
\#\{\text{ordered completions of }T\text{ to a forbidden set}\}.
```

An empty completion counts once if valid. We give a repeated argument value zero. Thus $`p(\varnothing)=o(1/t)`$, $`p(x)\le C/t`$ and $`p(x)\le\lambda/t`$ for leaves. The easy identity

```math
\sum_{y_1,\ldots,y_b}p(T,y_1,\ldots,y_b)=t^b p(T)
\quad (|T|+b\le r)
\qquad (1)
```

is used even when dropping restrictions on the colors being summed over.

For a partial injection $`f`$ from positions to colors put $`T_e=f(e\cap\mathop{\mathrm{dom}} f)`$. For a free position $`v`$ and free color $`y`$ put

```math
D_v(f)=\sum_{e\ni v} p(T_e),
\qquad
B_y(f)=t^{-1}\sum_{e:\,|T_e|\lt r}p(T_e,y).
\qquad (2)
```

When some edges have reserved completions we explicitly omit them from these sums. These quantities control the two sides of the local lemma for completing a permutation.

## Construction

All intermediate maps have size $`o(t)`$. Constants in estimates are independent of $`t`$ and of the particular pattern and host.

1. Put the centers and all nonleaves with $`p(x)>\lambda/t`$ in a set $`A`$. This has size $`o(t)`$ by (1) and the bound at the empty set. [Place the core](CORE.md) by giving these colors disjoint lists of positions. Each center goes to a position of large degree. Some position pairs already used will require the rest of their edge to be filled specially. Reserve all those completions. Off those edges we get arbitrarily small $`D_v`$, with a distribution of the placement that gives uniform upper bounds for probabilities of specified assignments.
2. [Fill the reserved edges](STARS.md) with ordinary colors. The residual $`D_v`$ can still be made arbitrarily small. At this point the probability of any $`j`$ specified assignments is at most $`(K/t)^j`$ for a constant $`K`$. [Moment estimates](PLACEMENT.md) then give small $`B_y`$ simultaneously, including tests with a few further prescribed positions.
3. [Plant the stars](STARS.md) using the large degrees of the centers. Each group of leaves uses one pattern edge. On any other edge at most one position comes from that group. The local estimates keep $`D_v`$ and $`B_y`$ small, allowing arbitrary coincidences of centers within a star.
4. **Complete the permutation.** Once every fully assigned edge is valid, the designated edges are used and the quantities (2) are at most $`\epsilon=2^{-r-10}/r`$, take a uniform bijection of the remaining positions and colors. For each unfinished edge forbid every assignment of its free positions completing a forbidden set. Each particular assignment of length $`j`$ has probability $`1/(n)_j\le 2/t^j`$ since $`n=t-o(t)`$ positions remain, where $`(n)_j`$ is the falling factorial. At a position the sum of probabilities is at most $`2D_v`$. At a color it is at most $`2rB_y`$, allowing all possible places for that color in the edge. Weighting each by $`2^j`$ gives sums below $`1/16`$. The [injection local lemma](QUADRATIC.md#3-a-conditional-bound-for-injections) gives avoidance. This finishes the embedding.

Here is the order of choices in steps 1–3. First fix the final tolerance $`\epsilon`$. The star step needs input loads at most a small constant depending only on $`r,c,\epsilon`$. Request the corresponding position bound from the reserved-edge step, which in turn needs a smaller bound from the core step, depending also on $`\kappa`$. The core constants depend on this request and $`r,c,C`$. This fixes $`K`$. Only now choose $`\lambda`$ small enough for the moment estimates and the color bounds before and after planting the stars. All statements about the core are uniform for $`|A|=o(t)`$. Thus choosing $`A`$ using this last constant causes no circular dependence.
