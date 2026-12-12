# Distance-regular graphs for every line diameter bound from four onwards

[Issue #1357](https://github.com/1337isnot1337/solved-conjectures/issues/1357#issuecomment-7649346592) · [Question and product theorem](README.md) · [Sources](SOURCES.md) · [Exact verifier](check_power.py)

**Theorem, 12 December 2026.** Let $`t\ge4`$ be an integer. If $G$ is a finite connected simple distance-regular graph of valency $`d\ge3`$ whose line graph has diameter at most $t$, then

```math
 |E(G)|\lt (d-1)d^{t-1}.
```

In particular no distance-regular graph can be a seed beating coefficient one for any of these diameters. Valencies one and two also give at most $d^t$ edges, by considering a single edge or a cycle. This contrasts with the [two exceptional examples at line diameter three](REGULAR-THREE.md). The theorem does not assume a girth bound or a bound on the number of repeated walks.

This is a **partial result** on [Erdős 934](https://www.erdosproblems.com/934), specifically [Cambie et al., Conjecture 4](https://arxiv.org/pdf/2103.11898v2#page=2) for $`t\ge4`$. The conjecture concerns arbitrary graphs. The proof below uses a finite exact computation, including rational intervals covering all sufficiently large valencies at once.

## 1. Distance layers

Put $`k=t-1`$ and suppose the order $n$ satisfies

```math
 n\ge 2(d-1)d^{k-1}.
 \tag{1}
```

For vertices at distance $i$ from a root, write $`c_i,a_i,b_i`$ for their numbers of neighbors at distance $`i-1,i,i+1`$ from the root. These depend only on $i$ by distance-regularity. The layer sizes $n_i$ satisfy $`n_0=1`$ and $`n_i b_i=n_{i+1}c_{i+1}`$. We have $`c_1=1`$, the $c_i$ are nondecreasing and the $b_i$ nonincreasing. Indeed, for a vertex $y$ at distance $i+1$ from $x$, move the root one step towards $y$. Every neighbor of $y$ one step closer to the new root is one step closer to $x$, and every neighbor one step farther from $x$ is one step farther from the new root.

The vertex diameter is $t$. For the upper bound, two vertices at distance $t+1$ would have every pair of respective neighbors at distance $k$. This follows by applying the line diameter condition to the two incident edges, since only the neighbors could be within distance $k$. Fixing one of the neighbors as a root would give $`c_t=d`$ at the opposite original vertex, excluding layer $t+1$. For the lower bound, a ball of radius $k$ has size at most $`1+d\sum_{j=0}^{k-1}(d-1)^j`$. For $d=3$ a graph of diameter $k$ thus has at most $`3\cdot2^k-2\lt4\cdot3^{k-1}`$ vertices. For $`d\ge4`$ the bound divided by $d^k$ is at most $`1/(d-1)+(1-1/d)^{k-1}\lt2(1-1/d)`$.

Write $`c=c_t`$, $`r=d-c`$ and $`b=b_k`$. As in the [diameter-three argument](REGULAR-THREE.md#layer-sizes-and-the-last-layer), $`c\ge d/2`$. If $r>0$ choose an edge in the last layer. Every neighbor of the root has distance $k$ to at least one of its ends, and each end has exactly $c$ such neighbors of the root. For $d=3$ we now have $`n\le9\cdot2^{k-1}-2\lt4\cdot3^{k-1}`$ since $`n_t\le n_k`$. Assume $`d\ge4`$.

Put $`q=1-1/d`$. If $`c_k\ge2`$ the final two layers total at most $`3d(d-1)^{k-1}/2`$, so $`n/d^k\le1/(d-1)+3q^2/2\lt2q`$. Thus

```math
 c_1=\cdots=c_k=1,\qquad
 b_i=d-1-a_i\quad(1\le i\le k).
```

The $a_i$ through $a_k$ are nondecreasing. Also $`a_1+1`$ divides $d$. In each neighborhood the induced graph is $a_1$-regular and has no induced three-vertex path, since its ends would have two common neighbors. Hence it is a union of cliques.

Put $`A=a_{k-1}`$, $`B=a_{k-2}`$. The first $k$ layers, numbered zero through $k-1$, have total size strictly less than $`d^k/(d-1)`$. Consequently

```math
 \left(1+\frac bc\right)\prod_{j=1}^{k-1}\frac{d-1-a_j}{d}
 \gt 2-\frac2d-\frac1{d-1}.
 \tag{2}
```

Since $`2q^2+1/(d-1)\lt2q`$ and the product has at least two factors, $b>c$. Moreover

```math
 A\lt d\frac{b-c}{b+c}.
 \tag{3}
```

Otherwise the factor at $k-1$ times $`1+b/c`$ is at most $`2-(1+b/c)/d\le 2q`$, again impossible. In particular $r>0$ and $`T=b-r>0`$.

## 2. Spectral bounds

Write $-z$ for the least eigenvalue of the adjacency matrix. As $r>0$, the graph is nonbipartite, so $`0\lt z\lt d`$. Indeed equality at $-d$ would force the entries of an eigenvector to be opposite across every edge by summing squared edge sums. We use

```math
 z\ge r^2/c .
 \tag{4}
```

For a root $x$ let $F$ be the last layer. For each neighbor $u$ of $x$, those vertices of $F$ at distance $t$ from $u$ form an independent set, since an edge there would violate the line diameter bound with $xu$. Each point of $F$ occurs in $r$ of these sets. Some set thus has relative size $`s\ge r/d`$ in the $r$-regular graph on $F$. Its indicator minus its mean on $F$, extended by zero, has Rayleigh quotient $`-rs/(1-s)`$, proving (4).

We recall the needed spectral facts. The distance matrices are polynomials in adjacency by multiplying each by adjacency and using the three intersection numbers. Indeed the coefficients of the matrices one layer below, at the layer and one above are respectively $`b_{i-1},a_i,c_{i+1}`$, with missing layers omitted. Their span is the polynomial algebra since it contains the identity and is closed under multiplication by adjacency. Thus there are $t+1$ distinct eigenvalues. On the normalized indicators of the layers, adjacency is the symmetric tridiagonal matrix with diagonal $a_i$ and successive off-diagonals $`\sqrt{b_i c_{i+1}}`$. It has simple spectrum because its eigenvector is determined by its first entry. Hence it has exactly the full set of eigenvalues.

The last two rows and columns give the block

```math
 \begin{pmatrix}
 d-1-b&\sqrt{bc}
 \\ \sqrt{bc}&r
 \end{pmatrix}.
```

Its smaller eigenvalue is strictly below $-T$, since adding $TI$ gives determinant $-b$. The larger is positive. Hence $z>T$. Restrict the full tridiagonal matrix to the orthogonal complement of the positive block eigenvector extended by zeros. The last diagonal in this restriction is negative, all earlier diagonals are at most $A$, and all remaining couplings have magnitude at most $`\sqrt d`$. By the variational principle the second largest eigenvalue $\theta_2$ is at most $`A+2\sqrt d`$. Removing the negative block eigenvector instead shows that the second smallest eigenvalue is at least $`-2\sqrt d`$. Thus

```math
 |\theta|\le A+2\sqrt d
 \quad(\theta\ne d,-z).
 \tag{5}
```

We also have

```math
 \frac{z^2}{d}-2\le \theta_2
 \le\max\left(B+2\sqrt d,\ A+\sqrt d+\frac dT\right).
 \tag{6}
```

For the refined upper bound, in the first restriction absorb the last coordinate into its predecessor by $`-T v^2+2\sqrt d\,|uv|\le(d/T)u^2`$. The remaining tridiagonal form has diagonal at most $B$ except at the last position, now at most $`A+d/T`$. Bound each cross term by $`\sqrt d`$ times the sum of the two squares.

For the lower bound let $E$ be the orthogonal projector onto the least eigenspace, of rank $m$. It is a polynomial in adjacency, so $`H=(n/m)E`$ has diagonal one and constant entries $u_i$ at each distance. In particular

```math
 u_0=1,\qquad u_1=-z/d,\qquad
 u_2=\frac{z^2+a_1 z-d}{d(d-1-a_1)} .
```

These follow from the eigenvalue equation. View $H$ as a Gram matrix of unit vectors. If $a_1=0$, the neighbors of a vertex have pairwise inner products $`u_2\lt1`$. Their combinations with coefficients of sum zero span dimension $d-1$ perpendicular to the central vector. If $a_1>0$, use the zero-sum combinations within each of the neighborhood cliques. The inner product within a clique off the diagonal is $`u_1\lt1`$. These spaces are mutually orthogonal since between different cliques the entries are all $u_2$. They are perpendicular to the central vector and have total dimension $`d-d/(1+a_1)\ge d/2`$. In either case $`m\ge1+d/2`$.

The entrywise square of $H$ is positive semidefinite by taking tensor squares of the vectors. It has trace $n$ and constant row sum $n/m$ by $E^2=E$. Its trace against adjacency divided by $n$ is $`d u_1^2=z^2/d`$. In an orthonormal eigenbasis of adjacency the constant vector has weight $1/m$ in this average, and the other weights are nonnegative. Thus $`z^2/d\le d/m+(1-1/m)\theta_2`$, giving (6) since $`(d-z^2/d)/(m-1)\le2`$.

## 3. An integer eigenvalue test

For $`1\le i\le t`$ let $`W_i=-u_{i-1}/u_i`$. These numbers are positive. Conjugate the negative of the tridiagonal matrix by alternating signs and add $dI$. The resulting nonnegative matrix is irreducible. Its top eigenvector has strictly positive entries, by taking absolute values in the Rayleigh quotient and propagating any zero along the row indices. This gives the claimed alternating signs, since on normalized indicators the eigenvector entries are proportional to $`\sqrt{n_i}\,u_i`$. The eigenvalue equations give

```math
 W_1=d/z,\qquad
 W_{i+1}=\frac{d-1-a_i}{z+a_i-W_i}\quad (1\le i\le k).
 \tag{7}
```

If $`M>0`$ satisfies $`M(z-M)\ge d`$, induction in (7) gives $`W_i\le M`$. In this case

```math
 z>A+2\sqrt d+2M\quad\Longrightarrow\quad z\text{ is an integer}.
 \tag{8}
```

To prove (8), take any eigenvalue $\theta$ other than $d,-z$, with entries $v_i$ of its analogously normalized projection. By (5), $`|v_1|\lt|u_1|`$. If $`|v_j|\le|u_j|`$ through $j=i$ for $`1\le i\le k`$, then

```math
 b_i|v_{i+1}|\le (|\theta|+a_i+W_i)|u_i|
 \lt (z+a_i-W_i)|u_i|=b_i|u_{i+1}|.
```

The multiplicity of $\theta$ is $`n/\sum_i n_i v_i^2`$, again by squaring the projector. It is strictly greater than that of $-z$. Algebraic conjugates in an integer characteristic polynomial have the same multiplicity, and $d$ is rational. Thus $-z$ must be rational, hence integral.

Write $`h=z-T>0`$ and $`f=(r+z)/(d+z)`$. Since $`W_t=(r+z)/c`$, the final two steps of (7) give

```math
 \begin{aligned}
 h&=f(1+W_k),
 \\ (h-1)z+hA-r&=(h-f)W_{k-1}-f.
 \end{aligned}
 \tag{9}
```

Indeed the first follows by substituting $W_t$ in (7) at $i=k$. For the second use $`W_k=(d-1-A)/(z+A-W_{k-1})`$ in the first.

## 4. Reduction at valency at least 280

Let $`x=z/d`$ and $`u=r/d`$ (the scalar $u$ has no subscript). From (4) and $z>T$ we have

```math
 x\ge u^2/(1-u),\qquad x>1-2u,\qquad x\ge\sqrt5-2>0.236 .
 \tag{10}
```

The minimum of the maximum of the two functions on $`[0,1/2]`$ is at their intersection. By (3),

```math
 \frac Ad\lt\frac{2u+x-1}{1+x}\le x-0.16 .
 \tag{11}
```

For the first inequality increase $b$ to $r+z$. The second asks for $`u\le0.42-0.08x+0.5x^2`$. This is immediate at $`u\le0.38`$. Otherwise the right side increases for $`x\ge u^2/(1-u)`$. Substituting that lower bound and multiplying the difference by $`(1-u)^2`$ gives

```math
 0.42-1.84u+2.34u^2-0.92u^3+0.5u^4 .
```

This polynomial is convex on $`[0.38,0.5]`$ by its second derivative. Its tangent at $0.48$ has negative slope and value greater than $0.0005$ at $0.5$.

For $`d\ge280`$ we may take $M=5$ by (10). Since $`0.16d>2\sqrt d+10`$, (8) and (11) force $z$ integral. In fact **$`h=2`$**. For $h=1$ the second identity in (9) would give $`A-r>-1`$ despite $`A\le d-1-b\lt r-1`$. For $`h\ge3`$ it gives $`(h-1)z-r\lt5h`$, hence $`2z-r\lt15`$. But $`2x-u>0.07`$, by (10) for $`u\le0.4`$ and by the increasing function $`2u^2/(1-u)-u`$ above $0.4$. This is a contradiction.

Now $`g=z+2A-r`$ is an integer strictly between $-1$ and $10$ by (9). In particular

```math
 b=r+z-2,\qquad A=(g+r-z)/2,\qquad
 W_{k-1}=\frac{g(1+x)+u+x}{2-u+x}.
 \tag{12}
```

Only two continuous parameters $x,u$ remain for each $`g\in\{0,\ldots,9\}`$. This step allows an exact check uniform in both valency and diameter.

## 5. Exact exclusion

Run the [verifier](check_power.py) with Python 3.12 or later. It uses integers and standard-library rational arithmetic. We describe the search to specify every pruning rule.

### Valencies from 280 onwards

The function `boxes` takes a lower cutoff $d_0$ and works simultaneously for all $`d\ge d_0`$. Set $`e=1/d_0`$ and $`s=1/\lfloor\sqrt{d_0}\rfloor`$. Use closed boxes in $x,u$, starting at $`[1/8,5/8]\times[0,1/2]`$. This covers (10) and $`x\le u+9e`$ from (12). For each $g$, take interval bounds on $`A/d,W_{k-1},B/d`$ in order. In the following display $`w=W_{k-1}`$.

```math
 \begin{aligned}
 \max(0,(u-x)/2)&\le A/d\le(u-x+ge)/2,
 \\ w&=\frac{g(1+x)+u+x}{2-u+x}\le5,
 \\ \max\left(0,\frac{1-e-xw}{1+w}\right)
 &\le B/d\le\min\left(A/d,\frac{1-(x-5e)w}{1+w}\right).
 \end{aligned}
```

The last line follows by solving (7) for $`B=a_{k-2}`$ and bounding $`0\lt W_{k-2}\le5`$. Both fractions decrease with $w$ on the starting range. Numerator and denominator bounds for $w$ are taken separately. Besides the preceding restrictions, (10)–(11), (2) and (6) imply the necessary tests

```math
 \begin{aligned}
 u^2&\le x(1-u),\qquad A/d\le (2u+x-1)/(1+x),
 \\ (1-A/d)(1-B/d)\frac{1+x}{1-u}+\frac1{d_0-1}&>2-2e,
 \\ x^2-2e&\le \max(B/d+2s,\ A/d+s+5e).
 \end{aligned}
```

For the middle inequality retain two factors of (2), enlarge them and use (12). For the last use $`T=z-2>d/5`$. The code substitutes box endpoints in the favorable direction, subdividing into four equal boxes after each successful test until the side length is at most $1/512$.

No box survives at $`d_0=6000`$. For smaller cutoffs the function `large` processes the remaining boxes up to the next cutoff. At each valency it takes every integer $z,r$ in the scaled intervals. Equations (12) recover $b,c,A$ and $`W_{k-1}`$. The prefix of the intersection array is then reconstructed backwards.

### Valencies below 280

The function `small` loops over $`d/2\le c\lt b\lt d`$ and uses $`Z=\max(T,\lfloor r^2/c\rfloor)`$ as a lower bound for $z$. Bound $A$ by $a_k$ and (3). If $`Z^2\ge4d`$, let $M$ be the ceiling of the smaller root of $`M(Z-M)=d`$. This integer is between the two roots since $`Z^2-4d`$ is a nonnegative integer. Thus (7) gives $`W_i\le M`$. With $`U=T+M+1`$, (9) yields

```math
 z\lt U,\qquad
 r^2/c\le T+\frac{r+U}{d+U}(1+M).
```

For $`A\lt Z-2M-\lfloor2\sqrt d\rfloor`$, (8) applies. The code enumerates every possible integer $z$ from $`\max(T+1,\lceil r^2/c\rceil)`$ through $`\min(T+M,d-1)`$ and initializes $W_k$ from (9). For all other cases, including $`Z^2\lt4d`$, the code enumerates the intersection numbers without using the eigenvalue recurrence.

### Completing and checking the arrays

The function `extend` appends $`a_{k-1},\ldots,a_1`$ in reverse index order, with any already specified entries in place. Each new number is between zero and the preceding number, or the given upper limit at the first step. For the integral-eigenvalue branches the additional test, when $`W_i=v/w`$, is

```math
 0\lt W_{i-1}
 =\frac{(z+a)v-(d-1-a)w}{v}\le M,\qquad a=a_{i-1}.
```

These inequalities give the inclusive integer loop limits in `extend`. Stopping is allowed only at $`W_1=d/z`$ in these branches. In every branch check all possible stopping lengths of at least two entries. The recursion terminates by (2), since each new factor is at most $q\lt1$. Even before the second entry, one may use $q$ for its upper bound.

The final test first checks the neighborhood clique divisibility, integral last-layer size, parity of $nd$ and (1). It then counts walks to the root. Start with one at level zero and zero elsewhere. Replace the count at level $i$ by the sum of the old counts at $`i-1,i,i+1`$ multiplied respectively by $`c_i,a_i,b_i`$, using zeros outside the range. After $j$ steps the level-zero count times $n$ is exactly the number of based closed walks of length $j$. For prime $j$ this must be divisible by $j$. Rotation acts freely since a nontrivial stabilizer would make the walk constant and the graph has no loops.

The code raises an error if any array passes every prime through 211. The counts below are visits, since closed box boundaries can overlap.

| Valencies | Complete lists tested | Reaching the walk test | Largest prime needed |
| --- | ---: | ---: | ---: |
| 4 through 279 | 826,919 | 193,618 | 131 |
| 280 through 5,999 | 915 | 24 | 19 |

Every candidate fails. This contradicts (1), completing the proof.

## Scope and verification

I used the [primary sources and earlier search](SOURCES.md), the [diameter-three layer argument](REGULAR-THREE.md) and the [earlier correction on the penultimate layer](https://github.com/1337isnot1337/solved-conjectures/issues/1357#issuecomment-7647009123). The present proof needs no disjointness assertion for an edge in layer $k$. The stronger degree reduction above uses only the square of the normalized least eigenprojection. The bound remains conditional on distance-regularity.

On 12 December 2026 I checked the original 1988 wording, the cited conjecture, [Kumar, Mohar and Pragada after Theorem 1.11](https://arxiv.org/abs/2607.02698v1), [Cames van Batenburg and Korsky, Corollary 1.2](https://arxiv.org/abs/2608.03965v1) and the [product constructions for vertex diameter](https://arxiv.org/abs/2608.27253). The updated search used the problem, preprint and conjecture numbers, author names, distance-regular graphs, intersection arrays, edge distance and line graph diameter. I checked the two catalogue branches, open and closed issues and pull requests, the problem discussion, DataCite and the [prior-art venues](../../docs/prior-art-venues.md). The diameter-three disproof, the vertex-diameter results, the formal upper bound with coefficient $3/2$, and the special cases for cacti and small degrees have different scope. I found no resolution of the remaining general question or previous proof of this uniform restricted result. Several citation queries were rate-limited. Searches by index, author and term can miss related work.

Written and checked by OpenAI Codex. The arithmetic in the verifier is part of the proof. No independent mathematical review or formal verification.
