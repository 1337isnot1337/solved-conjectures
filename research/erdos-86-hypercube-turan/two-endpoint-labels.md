# Edge rules on two endpoint labels

Let $`f:Q_n\to\{0,1\}`$ be an arbitrary vertex labeling. For each direction $i$, choose a set $R_i$ of allowed pairs of labels. Retain the edge in direction $i$ exactly when its labels, read from the endpoint with bit $i$ equal to zero to the endpoint with bit $i$ equal to one, belong to $R_i$.

**Proposition.** If the resulting graph is square-free, its edge density is at most $1/2+6/\sqrt n$. Thus a single arbitrary Boolean vertex function and direction-specific endpoint rules cannot give a counterexample to Erdős #86.

## Common rules on a coordinate block

First, suppose all $k$ directions of a cube use one rule $R$. We show that the density is at most $1/2+3/(2\sqrt k)$. The claim is immediate for $k\le2$.

A uniformly sampled square contains four edges with uniform aggregate distribution over the cube edges, so four times the edge density equals the expected number of retained edges in a square. A square-free graph retains at most three edges per square.

- If $R$ allows only equal-label pairs, three retained edges would force all four labels equal and the fourth edge retained. If $R$ allows both unequal-label pairs and no equal-label pair, every square has an even number of retained edges. With just one unequal-label pair and no equal-label pair, neither directed two-edge path up the square can be fully retained. In each case there are at most two retained edges.
- If $R$ allows one equal-label pair and one unequal-label pair, all retained edges have a fixed label at their lower endpoints or all have a fixed label at their upper endpoints. Complementing the cube bits reduces the second case to the first. Let $A$ be the set of vertices with that label. Every vertex $x\in A$ has at most one immediate successor in $A$, since two such successors would give a full square above $x$. A square with three retained edges must have bottom $x\in A$ and include the direction toward that unique successor. The number of such squares is at most $\sum_x(k-\lvert x\rvert)=k2^{k-1}$, where $\lvert x\rvert$ is Hamming weight. Dividing by the number of squares gives a density at most $1/2+1/(k-1)$.
- If $R$ allows one equal-label pair and both unequal-label pairs, one equal-label pair is omitted. Let $A$ be the vertices with the label of the allowed equal-label pair. No two vertices of $A$ have Hamming distance two. Otherwise they occupy opposite corners of a square and all four edges meet $A$, hence are retained. The cube neighborhoods of vertices in $A$ are therefore disjoint, giving $k\lvert A\rvert\le2^k$. Every retained edge meets $A$, so the density is at most $2/k$.
- The rule allowing all four pairs is impossible in dimension at least two. The remaining case allows both equal-label pairs and one unequal-label pair.

## Both equal-label pairs and one unequal-label pair

Exchange the names of the labels if necessary so the rule is $0\to0$, $0\to1$, $1\to1$. Write $u,w$ for the bottom and top vertices of a square. If $f(u)=0$ and $f(w)=1$, both two-edge paths from $u$ to $w$ are allowed irrespective of their middle labels. Thus $f(u)\ge f(w)$ on every square.

Let $q$ be the probability that the bottom and top labels differ on a uniform square. By the preceding inequality, $q=\mathbb E[f(u)-f(w)]$. Let $X$ be uniform in the $k$-cube and let $S=\lvert X\rvert$. A vertex of weight $s$ is the bottom of $\binom{k-s}{2}$ squares and the top of $\binom{s}{2}$ squares. Subtracting these counts gives
```math
q=\frac4k\,\mathbb E[f(X)(k-2S)]
\le\frac4k\,\mathbb E[(k-2S)_+]
\le\frac2{\sqrt k}.
```
The last inequality uses symmetry and the variance $k$ of $k-2S$.

The probability that the two middle labels differ is at most $2q$. To see this, sample the two free directions $i,j$ in order and choose a uniform third direction $h$ among the fixed directions. If the fixed bit at $h$ is one, use the common lower vertex obtained from the bottom by removing this bit. It is two ranks below each middle. If it is zero, use the common upper vertex obtained from the top by adding this bit. It is two ranks above each middle. In either case, if the middle labels differ, some middle label differs from the common vertex. For a specified middle, this two-rank comparison has the law of the bottom and top of a uniform square. Indeed, in the lower comparison its two free directions are $i,h$ for the middle reached via $i$, and the extra fixed direction $j$ has bit zero. In the upper comparison the free directions are $j,h$, and the extra fixed direction $i$ has bit one. In both branches the free pair and the extra direction are uniform, and the choice between the two branches has probability one half. All other fixed bits are uniform. The comparison fails with probability $q$, and a union bound over the two middles proves the claim.

Except on at most $3q$ of squares, the bottom matches the top and the two middles match each other. In that event all four equal is impossible by square avoidance, so exactly two edges are retained. On the exceptional squares at most three edges are retained. Consequently the density is at most $1/2+3q/4\le1/2+3/(2\sqrt k)$.

## Direction-specific rules

Partition the directions by their rule $R_i$. There are at most 16 nonempty blocks. For a block of size $k$, each assignment outside that block gives a $k$-cube on which the labeling is still arbitrary and the rule is common. Since the fraction of cube edges contributed by a block is $k/n$, summing the single-rule bound and applying Cauchy–Schwarz gives
```math
\frac{e(H)}{n2^{n-1}}
\le \frac12+\frac{3}{2n}\sum_{B}\sqrt{\lvert B\rvert}
\le \frac12+\frac6{\sqrt n}.
```

This argument uses the two-label hypothesis in the classification of the sixteen possible rules. For larger label sets, the next case to address is a common rule that allows selected directed two-edge paths without imposing a monotone two-rank comparison on every face.

The comparison sampling law was checked by enumerating all ordered triples of free and witness directions and all fixed bits in dimensions 3 through 8. Independently, all 4,096 labeling/rule pairs in dimension 3 and all 1,048,576 pairs in dimension 4 were classified by direct square enumeration. These checks support the two-label argument. The dimension-uniform bound follows from the proof.
