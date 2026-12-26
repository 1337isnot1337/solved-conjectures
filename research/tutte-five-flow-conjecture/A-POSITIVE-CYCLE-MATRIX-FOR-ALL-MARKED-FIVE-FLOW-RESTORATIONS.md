# A positive cycle matrix for all marked five-flow restorations

Fix an oriented edge $f$ of a connected loopless cubic graph $K$. For every simple cycle $C$ through $f$, choose either orientation, write $v_C$ for its signed edge vector, and contract all of $C$ to one vertex. Form the integer matrix
```math
L_f=\sum_{C\ni f}T_{K/C}(0,1)\,v_Cv_C^{\mathsf T},
```
where $T$ is the Tutte polynomial. The orientation chosen for each cycle cancels in its outer product. Reversing an edge orientation changes the respective row and column signs.

**If column $g$ of $L_f$ has any entry nonzero modulo five, then subdividing $f,g$ and joining their new vertices gives a nowhere-zero five-flow**, for any $g\ne f$. This is a test on $K$ and its marked edges using only cycles and ordinary forest counts. A missing flow forces column $g$ of $L_f$ and column $f$ of $L_g$ both to vanish modulo five. On the Petersen graph the criterion proves restoration of every pair of vertex-disjoint edges.

## Reducing the three-current count modulo five

Let $\ell_e$ denote edge evaluation on the modulo-five cycle space $Z$ of $K$. For $u,v$ in its dual define
```math
B_f(u,v)=\sum_{x\text{ nowhere-zero five-flow of }K} x_f^2 u(x)v(x)\quad\text{in }\mathbb F_5.
```
The [three-current count identity](A-THIRD-EDGE-CURRENT-CAN-FORCE-TWO-MARKED-SUBDIVISIONS-TO-RECONNECT.md) gives a complex integer moment for each third edge $h$. Use the multiplicative character $\psi$ of the four nonzero residues with $\psi(2)=i$ and set $\lambda=\psi^2$. Failure of restoration forces
```math
\sum_x\lambda(x_f)\psi(x_g)\psi(x_h)=0 .
```
Reducing Gaussian integers at $2-i$ sends $i$ to two and $\psi(a)$ to $a$. The resulting residue is $B_f(\ell_g,\ell_h)$. For $h=f,g$ it also vanishes under failure, because failure forces uniform counts on the sixteen ordered nonzero current pairs at $f,g$. The corresponding sums contain a factor $\sum_{a\ne0}a^j=0$ for some $1\le j\le3$. The coordinate functionals span the entire dual of $Z$. Hence a failed $g$ lies in the radical of $B_f$ through its coordinate functional.

## Recovering the integer matrix from forests

Write $m=|E(K)|$, $n=|V(K)|$ and $b=m-n+1$. Expand the nowhere-zero restrictions by inclusion–exclusion. A term indexed by $S\subseteq E(K)$ sums the homogeneous quartic $x_f^2u(x)v(x)$ on the entire cycle space of $K-S$ and carries the sign $(-1)^{|S|}$. If this space has dimension at least two, each degree-four monomial sums to zero. In a free coordinate the sum of the constant is five, and the sum of a positive power vanishes unless its exponent is a multiple of four. A total degree of four cannot give positive multiples of four to two coordinates. The zero-dimensional term also vanishes. A one-dimensional space has one simple cycle $C$, and the field sum along its line is
```math
-\ell_f(v_C)^2u(v_C)v(v_C).
```

For given $C$, the graphs $K-S$ with that unique cycle are exactly $C$ together with a forest of $K/C$. Loops of the contracted graph cannot enter the forest. Its rank is $n-|C|$. The signed sum over forests is the forest expansion of $T_{K/C}(0,1)$. In detail, for a forest $A$ we have $|S|=m-|C|-|A|$, whereas its sign in the Tutte evaluation is $(-1)^{n-|C|-|A|}$. The leading minus sign from the line sum gives
```math
 B_f(\ell_g,\ell_h)=(-1)^b (L_f)_{gh}\pmod5 .
```
In particular a nonzero column modulo five is a genuine circulation on $K$ and has at least the girth of $K$ many nonzero positions.

## Positivity and the number of untested marks

For a bridgeless graph $K$, every weight in $L_f$ is positive. Contraction preserves bridgelessness. For a bridgeless graph the evaluation $T(0,1)$ counts spanning trees with no internally active edge in the ordinary activity expansion. To see positivity, order all nontree edges before the edges of a chosen spanning tree. Every tree edge has another edge in its fundamental cut, necessarily earlier, so that tree is counted. This covers the one-vertex graph using its empty tree.

If $K$ is two-vertex-connected with at least three vertices, the simple cycles containing $f$ span the whole real cycle space. Start an open ear decomposition with a cycle through $f$. In the already constructed two-connected graph there is a simple path between the ends of the next ear containing $f$. Add a temporary edge between the ends and use the fact that any two edges in a two-connected graph lie on a common cycle. The new path and ear give a cycle through $f$ with an edge unused in the preceding cycles. Each added ear increases cycle rank by one. These cycles therefore form a basis. It follows that $L_f$ has real rank $b$ and is positive definite on the real cycle space. Rank can drop upon reduction modulo five.

In a three-edge-connected $K$ put $r_f=b-\mathop{\mathrm{rank}}_{\mathbb F_5} L_f$. At most $\max(r_f,3r_f-3)$ physical edges can have zero column. Indeed these edges form a set $S$ of dual evaluations of rank at most $r_f$. Its rank on the cycle space equals $|S|+1-c(K-S)$, by subtracting the cycle ranks, where $c$ counts components. If $K-S$ is connected the rank is $|S|$. Otherwise every component has boundary at least three and hence $3c(K-S)\le2|S|$, so $|S|\le3r_f-3$. Full modular rank therefore certifies all partners of $f$ at once. A universal exclusion of two mutually vanishing columns on the marked edges of a minimum is still needed.

[Exact computation of the graph matrices and their native current residues](verify_restoration_cycle_gram.py).
