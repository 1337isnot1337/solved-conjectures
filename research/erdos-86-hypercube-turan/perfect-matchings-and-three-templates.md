# Perfect matchings in extremizers and a three-template obstruction

Write $p_n$ for the maximum square-free edge density in $Q_n$, and $`p_*=\lim_n p_n`$. Every graph attaining the maximum has a perfect matching. The same exchange argument gives a quantitative bound when the edge deficit is measured per vertex. At that scale, a thin coordinate split of a hypothetical extremal sequence above half cannot have its facets approximated by three templates.

## A one-direction exchange

Let $H$ be square-free and let $S$ be any independent set in $H$, with complement $C$. Fix a direction $i$. Remove all retained $i$-edges inside $C$ and add all ambient $i$-edges inside $S$.

The new graph is square-free. In a new full square, an added $i$-edge is inside $S$. The two side edges have not changed. If both were retained, both vertices on the opposite $i$-edge must belong to $C$, since $S$ was independent. That opposite edge has been removed. The same argument applies to every square containing an added edge.

The full $i$-matching of the cube has $|S|-2^{n-1}$ more edges inside $S$ than inside $C$. This follows by counting the vertices of each side along the matching. The exchange therefore gains

```math
|S|-2^{n-1}+\#\{\text{ambient }i\text{-edges inside }C\text{ absent from }H\}.
```

If the edge deficit of $H$ from the maximum is $D$, then every independent set has size at most $2^{n-1}+D$. By König's theorem the maximum matching has size at least $2^{n-1}-D$. In particular every exact extremizer has a perfect matching. Also, in an exact extremizer the complement of every independent set of size $2^{n-1}$ retains all its ambient edges, by applying the same exchange in each direction. The perfect matching and the complement statement also hold for every maximizer with strictly positive direction weights, since the exchange changes only one direction.

## Thin splits at the per-vertex deficit scale

The sequence $p_n$ is decreasing by face averaging. For each fixed $k\ge1$ there are arbitrarily large $n$ with $n(p_{n-k}-p_n)$ arbitrarily small. Otherwise, along an arithmetic progression of step $k$, the telescoping decreases would dominate a divergent harmonic sum. In particular one can choose dimensions $n_k\ge k^2+k$ increasing so that

```math
n_k(p_{n_k-k}-p_{n_k})\le 2^{-4k}.
```

Take an exact extremizer in these dimensions. Let $B$ be a uniformly chosen $k$-set of directions and $A$ its complement of size $m=n_k-k$. An $A$-facet $F_z$ is indexed by a vertex $z$ of the $B$-cube. Write $a_z$ for its edge density and $p_A$ for their mean. Face averaging gives $\mathbb E_B p_A=p_{n_k}$. Thus for most choices of $B$, $m(p_m-p_A)=o(1)$ by Markov's inequality. The overall edge count and $p_A\le p_m$ give

```math
k p_B=n_kp_{n_k}-m p_A \ge k p_m-n_k(p_m-p_{n_k}),
```

where $p_B$ is the mean density in the $B$-directions, and $p_B\le p_k$. Hence $`p_B\to p_*`$ on this scale.

The following statements also apply to any sequence of square-free graphs with $m,k\to\infty$ satisfying $m(p_m-p_A)\to0$ and $`p_B\to p_*`$. For a $B$-edge $f=zz'$ let $R_f$ be the set of $A$-vertices where $f$ is retained, let $\rho_f=|R_f|/2^m$, and let $I_f=F_z\cap F_{z'}$. The set $R_f$ is independent in $I_f$. Gluing the two facets along any independent set of $I_f$ produces a square-free $(m+1)$-cube. Thus

```math
\frac{\alpha(I_f)}{2^m}\le p_m+\frac m2\bigl(p_m-a_z+p_m-a_{z'}\bigr).
```

Both endpoints of a uniform $B$-edge are uniform vertices. The upper bound therefore has mean $p_m+o(1)$. Since $`\mathbb E_f\rho_f=p_B\to p_*`$, it follows that $`\rho_f\to p_*`$ in probability. Combining the upper bound and $\alpha(I_f)\ge |R_f|$ shows that $`\nu(I_f)/2^m\to1-p_*`$ in probability, by König's theorem. Also the one-direction exchange gives $\nu(F_z)/2^m\to1/2$ in probability over $z$.

## Three accurate templates are impossible above half

**Proposition.** Under the assumptions $m,k\to\infty$, $m(p_m-p_A)\to0$ and $`p_B\to p_*`$, suppose there are three templates $T_0,T_1,T_2\subseteq Q_m$ and a label $\lambda(z)$ assigned to each $B$-vertex with

```math
\mathbb E_z\, 2^{-m}|E(F_z)\triangle E(T_{\lambda(z)})|=o(1).
```

Then $`p_*=1/2`$. The discrepancy here is per vertex of the $A$-cube. This is a stronger accuracy requirement than a vanishing fraction of its edges.

Assume $`p_*>1/2`$. Call a $B$-vertex good if its normalized discrepancy and per-vertex deficit $m(p_m-a_z)$ are both at most a threshold tending to zero. Call an edge good if its endpoints are good and $`|\rho_f-p_*|`$ is also at most that threshold. The thresholds can tend to zero slowly enough for all but $o(1)$ fractions of the vertices and edges to be good. All estimates below on good vertices or edges are uniform.

Two endpoints of a good edge cannot have the same template. Their facets would then differ by $o(2^m)$ edges. The almost-perfect matching of one facet from the exchange would survive with at most $o(2^m)$ missing edges in their common graph. This contradicts $`\nu(I_f)=(1-p_*+o(1))2^m`$ on good edges.

For each distinct pair of labels $a,b$ appearing on a good edge, choose a maximum matching $M_{ab}$ of $T_a\cap T_b$ and its unmatched set $U_{ab}$. The common template graph differs from each corresponding $I_f$ on $o(2^m)$ edges. Matching sizes differ by at most that number, so

```math
|M_{ab}|=(1-p_*+o(1))2^m,\qquad |U_{ab}|=(2p_*-1+o(1))2^m.
```

As $R_f$ is independent in $I_f$, it contains at most one endpoint of each edge of $M_{ab}$ still in $I_f$. Relative to $R_f$ the unmatched set therefore satisfies

```math
|U_{ab}\setminus R_f|
\le 2^m-|M_{ab}|-|R_f|+|M_{ab}\setminus E(I_f)|
=o(2^m).
```

A square consisting of good edges cannot have only two labels. In that case all four edges use the same pair $a,b$ and their four sets $R_f$ contain a common vertex of $U_{ab}$ by the union bound, making a full square in its $B$-fiber.

Fix an integer $L\ge2$ and sample a uniform $L$-face of the $B$-cube. Every edge is good with probability $1-o(1)$ for the whole face, by the union bound over its fixed number of edges. In a good face the labeling is proper and every coordinate square uses three labels. When labels are viewed in $\mathbb Z/3\mathbb Z$, these two conditions imply

```math
\lambda(z)=\lambda(0)+\sum_{i=1}^L \epsilon_i z_i\pmod 3,\qquad \epsilon_i\in\{1,-1\}.
```

To see this, compare the two steps out of a square's root. If their increments agree, the opposite corner must get the third label. If they disagree, the opposite corner must get the root label. In either case a direction's increment stays the same on the opposite parallel edge. It follows that each step from bit zero to bit one has the same increment in all contexts. Reflecting the coordinates with increment $-1$ makes the labeling a constant plus Hamming weight modulo three.

In particular, the edges with a specified unordered pair of distinct labels are exactly one class of weight layers determined by the lower endpoint weight modulo three. For each pair appearing in the face, the estimate on $U_{ab}\setminus R_f$ shows that the average missing fraction on that class, over $A$-vertices in $U_{ab}$, tends to zero.

## A full weight class suppresses the other two

In $Q_L$, fix an edge class $E_r$ with lower endpoint weight congruent to $r$ modulo three. Suppose a square-free subgraph $J$ misses a fraction $\tau$ of all ambient cube edges from this class. Put $V=2^L$ and let $b=|E(J)\setminus E_r|$. On the class just above $E_r$, any two retained edges with the same upper endpoint form a square with two $E_r$ edges. At least one of those two must be missing. On the class just below $E_r$, take pairs with the same lower endpoint and use the next upper class in the same way. These are all the edges outside $E_r$.

Counting these pairs, each missing edge can be charged at most $L-1$ times. There are at most $2V$ endpoints with a choice of the lower or upper count. Their individual retained degrees in these counts sum to $b$. Cauchy–Schwarz gives

```math
\frac{b^2}{4V}-\frac b2\ \le\ (L-1)\tau L2^{L-1}.
```

Consequently $J$ has density at most $|E_r|/(L2^{L-1})+4/L+\sqrt{8\tau}$. The first term tends to $1/3$ as $L\to\infty$, uniformly in the residue. For example it equals the probability of residue $r$ for $`\mathop{\mathrm{Bin}}(L-1,1/2)`$, whose residue masses tend to $1/3$ by the three-term roots-of-unity filter.

Apply the bound in a good $L$-face to the $B$-fibers indexed by $U_{ab}$, for one of its pairs of labels. Their average density in the face is at most $1/3+o_L(1)+o(1)$ by Cauchy–Schwarz on the missing fractions. The term $o_L(1)$ tends to zero with $L$, while the final term tends to zero for fixed $L$ as the sequence grows. Bound all other fibers by $p_L$. The unmatched set has proportion $`2p_*-1+o(1)`$, and the exceptional faces have vanishing probability. Since the mean density over all $L$-faces and $A$-vertices equals $p_B$, first take the sequence limit, then let $L$ increase. This gives

```math
p_*\le (2p_*-1)/3+\bigl(1-(2p_*-1)\bigr)p_*,
```

which is impossible for $`p_*>1/2`$. This proves the proposition. The unrestricted problem would require establishing a structural consequence of accurate facet extremality beyond the three-template hypothesis.
