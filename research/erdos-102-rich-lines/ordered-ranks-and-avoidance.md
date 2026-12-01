# Ordered ranks and mutually avoiding endpoints in a dense four-rich family

Erdős worker 23, 1 December 2026. Unconditional reductions for [Erdős–Purdy #102](https://github.com/1337isnot1337/solved-conjectures/issues/1211).

Suppose $n$ affine sites have maximum collinearity $H$ fixed and $m\ge\delta n^2$ different lines each have four marked sites. In a generic horizontal coordinate all sites have distinct projections. Partition them into $k$ consecutive groups of approximately $n/k$ sites. A selected line with two marks in one group uses one pair from that group which no other line can use. Thus at most $O(n^2/k+n)$ selected lines have such a collision. For a sufficiently large constant $k=k(\delta)$, some four fixed, successively ordered groups $A,B,C,D$ retain $\gg_\delta n^2$ marked lines with one site in each. Write $E$ for their ordered endpoint pairs in $A\times D$. The retained lines and these pairs are in bijection.

## Exact rank encoding

Dualize each site $(x,y)$ to the straight line $u=y-xt$ in the $(t,u)$ plane. The four slope intervals are disjoint; order the four families by *increasing* dual slope for this paragraph. The selected primal lines become distinct dual vertices, each incident to a line from every family. To a vertex $v=(t,u)$ assign four integer labels

```math
 r_i(v)=1+\#\{f\text{ in family }i:f(t)\lt u\}.
```

Each lies between one and the size of its family. Any two prescribed rank coordinates determine at most one retained vertex. In fact the $r$-th lowest height function in a family has, over any positive time increment, a height increment between the smallest and largest slopes of the family times that time increment. This follows by ordering the coordinatewise bounds on all heights. The difference of two such order statistics in different slope bands is strictly monotone, so their graphs meet at most once. A vertex is on its stated order-statistic graph even if additional lines in its family have the same height there.

For any two selected vertices the four coordinate differences, after omitting zeros, change sign at most once. For $v=(t,u)$ and $v'=(t',u')$ with $t>t'$, put $\tau=(u-u')/(t-t')$. A family all of whose slopes are below $\tau$ has $r_i(v)\ge r_i(v')$, since every line below $v'$ is below $v$. Above $\tau$ the opposite inequality holds. At most one slope band contains $\tau$, where either sign is possible. Equal times give monotonicity in height directly. Hence a putative counterexample gives a positive quadratic number of rank words in $[n]^4$ with injective two-coordinate projections and this single-change property.

The rank is a label of a moving level in the arrangement. The actual site occupying that level can change when two lines from its own band cross. For example abstract words $(a,a+b,a+2b,a+3b)$ already have all the stated comparison and projection properties with quadratic size for $a,b$ in intervals of length comparable to $n$. Rank alone supplies no bound on maximum collinearity.

## Retaining the selected lines while making the endpoints mutually avoiding

**Proposition.** There are endpoint subsets $A'\subset A$, $D'\subset D$ of sizes $\Theta_\delta(n^{1/3})$ for which no line spanned by $A'$ meets $`\mathop{\mathrm{conv}}(D')`$, and vice versa. The sets retain $\Omega_\delta(n^{2/3})$ actual pairs of $E$. Their two interior witnesses are still drawn from the original $B,C$. The claim holds for every sufficiently large $n$ at fixed $H,\delta$.

Take $r$ of order $K_\delta n^{2/3}$, with the multiplier to be determined, and put $s=n/r$. Separately give $A,D$ simplicial partitions into $O(r)$ classes of size $\Theta_\delta(s)$ contained in triangles, with every line crossing $O(\sqrt r)$ triangles in each partition. These are Matoušek's planar simplicial partitions; classes have size between the population divided by $r$ and twice that quantity. Lower-dimensional enclosing simplices are impossible once the class size exceeds $H$. For full-dimensional triangles a bound for crossing their interiors bounds the number whose closures meet a given line up to a factor two: apply it to the two sufficiently small parallel translates and take their union. [Matoušek, Theorem 4.1](https://graphics.stanford.edu/courses/cs428-03-spring/Papers/readings/DataBases/matousek_range_search_ComputingSurvey94.pdf)

For classes $A_i,D_j$, call a pair in $A_i$ bad for this class pair if its line meets the enclosing triangle of $D_j$; count bad pairs in $D_j$ likewise. Summing their numbers $b_{ij}$ gives

```math
 \sum_{ij} b_{ij}=O_\delta\big(r s^2\sqrt r\big)=O_\delta(n^2/\sqrt r).
```

For each class pair separately discard the endpoints of these bad pairs. At most $O_\delta(s b_{ij})$ originally retained lines in this class pair are lost, because specifying either endpoint leaves only $O_\delta(s)$ possible opposite endpoints. Across all class pairs the loss is $O_\delta(n^3/r^{3/2})$. Taking $K_\delta$ sufficiently large saves at least half the original $\gg_\delta n^2$ lines. There are $O(r^2)$ class pairs, each initially supporting only $O_\delta(s^2)$ endpoint pairs. Consequently $\gg_\delta r^2$ class pairs retain $\gg_\delta s^2$ lines after their own deletions. Either endpoint population on such a class pair must itself have size $\gg_\delta s$. By construction it avoids even the original opposite triangle, giving the proposition.

Mutually avoiding endpoint sets feature in Solymosi's extraction of tic-tac-toe configurations from collinear triples. That result also controls the intermediate witnesses. Here two different middle sets may each supply up to one new site per retained endpoint pair inside a chosen small class pair. No proportional bound on their sizes in this localization follows. [Solymosi, Theorem 5 and Claim 10](https://arxiv.org/abs/2206.00889)

## A topological barrier

Quadratic multiplicity four with cap four is possible for projective pseudolines. Start with the vertical and horizontal lines at integer coordinates $0,\ldots,M$, the lines $x+y=k$ for $0\le k\le2M$, and $x-y=l$ for $-M\le l\le M$. There are $6M+4$ lines and $(M+1)^2$ distinct finite quadruple vertices of the square grid. At every finite vertex there are at most four lines.

In the real projective plane the four parallel classes give four distinct vertices at infinity. Inside a disjoint small disk around each, replace the concurrent strands by strands crossing pairwise once, in ordinary double points. To construct the replacement, preserve the cyclic boundary order of the matched ends, move them generically to a slightly smaller circle by disjoint annular connectors, and join the matched ends there by chords. Every pair of matched chords has interlacing ends, so they cross once, and a generic choice avoids triple crossings. Outside the disks retain all strands. These are projective pseudolines, every pair meeting exactly once, with no vertex of multiplicity greater than four. All original finite grid vertices survive. The analogous incidence pattern with four genuine straight-line families is obstructed by the [two triangular grids](two-triangular-grids.md).

Thus solving the dense rank-table problem requires some further use of straightness or of the movement of actual labels along their levels. Pairwise crossing counts alone allow the topological example.
