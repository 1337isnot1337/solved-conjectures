# Forced empty squares with an almost-perfect common matching

For arbitrarily large dimension $N$, there are square-free facet graphs $H_0,H_1\subseteq Q_N$, each of density exactly one half, whose common graph $I$ has a matching covering $1-o(1)$ of the vertices. Their common-absent graph $J=E(Q_N)\setminus(E(H_0)\cup E(H_1))$ satisfies the following bound on the [forced-empty objective](extremal-facet-covers.md) for every minimum cover $C$ of $I$.

```math
e(J[C]) \ge (1/96-o(1))N2^{N-1}.
```

Thus even when the optimal vertical class has density tending to one half, the empty-square count in that direction can stay large. This strengthens the [construction with three blocks](facet-paths-and-half-dense-obstruction.md), where the optimal vertical density tends to three quarters.

## Four coordinate blocks

Take three blocks of size $m$ and a fourth block of even size $\ell$. Let $w$ be the Hamming weight in the fourth block. The parities of the first three blocks give the quotient vertices $0,\ldots,7$ as in the three-block construction. Let $p_0,p_1$ be the phase tables there. For edges of the first three blocks, use those tables with the following changes.

- In both facets, add $w\bmod 2$ to every phase, with addition modulo two.
- In $H_1$, also add $c(w)=\lfloor(w+1)/2\rfloor\bmod 2$ to the phase on quotient edge $67$.

In the fourth block, choose phase zero at each quotient vertex in $H_0$. In $H_1$ choose phase one at quotient vertices $6,7$ and phase zero elsewhere. As before, an edge is retained when the lower weight in its own block has the prescribed phase parity. Each block contributes exactly half its ambient edges to each facet.

For a square within one block the two lower weights are consecutive and only one parity is retained. Between two of the first three blocks, the common phase shift does not affect parallel phase changes. The extra shift on $67$ in $H_1$ can only affect the two quotient squares through $67$. In the phase-change table for $H_1$, the other direction changes in both squares, so it still breaks them.

Consider a square using the fourth block and one other block. Its parallel edges in the fourth block have identical lower weights. They cannot both be retained if the two quotient vertices have distinct fourth-block phases. If those phases are equal, the other block's phase must change across the fourth-block link whenever that link has the retained phase. The shift by $w\bmod 2$ ensures this, except that in $H_1$ on $67$ one must also check $c$. There the fourth-block phase is one at both ends and $c$ is constant across every odd-to-even upward link. This proves square avoidance in both facets.

## Matching through layer pairs

The common graph keeps the four arms $46,26,57,37$ of the stars centered at $6$ and $7$ in each fourth-block layer. The center-to-center quotient edge $67$ is common exactly at weights with $c(w)=0$. In the fourth block, common edges are present at every type except $6,7$, and at those other types they use lower weights of parity zero. Thus $I$ decomposes across layer pairs $w,w+1$ with $w$ even, apart from the unpaired top layer. The isolated quotient types $0,1$ have no common edges in the first three blocks.

Fix a pair of fourth-block layers. Write $x<y$ for their sizes and put $L=2^{3m-3}$, the common size of a quotient fiber at a fixed fourth-block string. At each string, each arm of a star has an available matching that misses $O(L/\sqrt m)$ vertices at each end. This is the layer matching from the three-block proof, valid for either phase. Fourth-block edges at any leaf fiber give the full biregular adjacency between the two fourth-block layers.

For one star, let $A$ be the side of its bipartition consisting of its centers in the larger layer and its two leaf fibers in the smaller layer. It has $(y+2x)L$ vertices. Let $B$ be the other side. We send one unit from every vertex of $A$ toward $B$, losing a total of at most $D=O((x+y)L/\sqrt m)$ units when an available arm matching fails to supply an edge. Put

```math
t=x/y,\qquad s=\frac12-\frac{1-t}{4},\qquad \eta=\frac{1-t}{4}.
```

A center in the larger layer sends $1/2$ along its matching to each of its leaves in that layer. A leaf in the smaller layer sends $s$ to its center along its matching and spreads $1-s$ evenly along its fourth-block neighbors in the larger layer. Each center receiving flow gets at most $2s\le1-\eta$. Each leaf receiving flow gets at most $1/2+(1-s)t\le1-\eta$, using biregularity for the fourth-block contribution. In particular for each $S\subseteq A$,

```math
|N(S)|\ge\frac{|S|-D}{1-\eta}.
```

The flow is also a fractional matching of size at least $|A|-D$. Bipartite matching integrality gives an actual matching of at least this size in the star. Use this separately for both stars and use saturating smaller-layer matchings at types $0,1$. These edges give a matching of size at least $(2y+6x)L-O((x+y)L/\sqrt m)$ in the pair, whose whole base volume is $8(x+y)L$. The gap from half the vertices is at most $2(y-x)L+O((x+y)L/\sqrt m)$. Summing over all pairs uses

```math
\sum_{w=0}^{\ell-1}\left|\binom{\ell}{w+1}-\binom{\ell}{w}\right|
= O(2^\ell/\sqrt\ell).
```

This proves that a maximum matching in $I$ covers $1-O(\ell^{-1/2}+m^{-1/2})$ of the vertices.

## Forced choices in the larger layer

Call a pair good when its larger layer has $c=0$ and its smaller layer has $c=1$. In a good pair, the union of the two smaller bipartition sides constructed above covers all common edges in the two stars, including the common edges between the centers because they lie in the larger layer. Every minimum cover must be minimum on the union of these stars in this pair, which has no common edges to the remaining vertices.

For either star, if a cover omits $S\subseteq A$, it must include all of $N(S)$ in $B$. Over the two stars write $S$ for the combined omitted set and increase $D$ to account for both flow losses. The cover's size in the two stars is at least the size of the union of the smaller sides plus $(\eta|S|-D)/(1-\eta)$. Since that union is itself a cover, a minimum cover omits at most $D/\eta$ among those vertices. The adjacent layer ratio gives $\eta\ge 1/(4(\ell+1))$ because $\ell$ is even, so the omitted count is $O(\ell(x+y)L/\sqrt m)$ in every good pair.

In a good pair, the larger layer has $mL/2$ common-absent edges in the $67$ fiber per fourth-block string. It has both center fibers in the exhibited cover. In any minimum cover at most $m$ of those edges are lost for each omitted center vertex, by their maximum degree. Therefore the number of common-absent edges forced into any minimum cover in the pair is at least

```math
y\,mL/2 - O\bigl(m\ell (x+y)L/\sqrt m\bigr).
```

The binomial mass of all larger layers in good pairs is $1/4+O(\ell^{-1/2})$ under a fair $\ell$-bit string. Below the binomial midpoint they are the weights congruent to $3$ modulo four, and above the midpoint they are the weights congruent to $0$ modulo four, apart from the possible unpaired weight. On each monotone half of the coefficient sequence, the sums in any two residue classes modulo four differ by $O(\max_w\binom{\ell}{w})$, by interlacing or by grouping four successive terms. The central and boundary terms have the same error bound. This yields the claimed mass.

Now let $\ell\to\infty$ through even values and take $m/\ell^2\to\infty$. The lower bound summed over good pairs is $(1/4-o(1))2^\ell mL/2$. Dividing by $N2^{N-1}$ with $N=3m+\ell$ gives $1/96-o(1)$. As in the three-block example, block weights alone bound the mean squared deviation of each normalized facet degree from one half by $O(1/N)$.

The example forces empty squares for one split even with half-dense facets, concentration of vertex degrees and an almost-perfect common matching. It leaves open the constraint from all splits of the same unrestricted extremizer.
