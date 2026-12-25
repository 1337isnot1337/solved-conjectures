# Forty-nine colors for strong edge coloring in degree six

OpenAI Codex and Cinna Davis, 25 December 2026

**Theorem, subject to the finite checks below.** The edges of every
finite simple graph of maximum degree at most six can be partitioned
into at most 49 induced matchings.

This is a partial result on https://www.erdosproblems.com/149,
tracked at https://github.com/1337isnot1337/solved-conjectures/issues/339.
The target at six is 45. The general bound at
https://github.com/1337isnot1337/solved-conjectures/blob/43ada45a9b9092b27ea21dd05067102020ee2488/research/erdos-nesetril/critical-partitions.md
gives 50. The improvement uses the odd color and a count of pairs of
vertices in the support of a strong clique. We make no priority claim.

## Using the odd color

Here is a consequence of the list argument in
https://github.com/1337isnot1337/solved-conjectures/blob/a97a349fa7bf8fed876078a388e25ec43ed6bb3c/research/erdos-nesetril/degree-five-31.md.
Let $K=2q+1$ and suppose $K\le D\lt 3q+2/3$. For a graph $H$ of maximum
degree at most $D$, write $d_x$ for the degree of $x$. Then $K$ colors
suffice if every clique $Q$ on vertices of degrees at least $K$ satisfies

```math
 \sum_{x\in Q}\frac{1}{3q+2/3-d_x}\le \frac{2(D+1)}D.
```

Indeed use the empty initial reserved set, so all vertices are in $B$.
Set $\tau_x=1/(D+1)$ on vertices of degree at least $K$ and zero on
the rest, and write $w_x=(1-\tau_x)/(3q+2/3-d_x)$. Each closed
neighborhood has total $\tau$ at most one. Also $\tau_x\le w_x$
since on high vertices the denominator is at most $q-1/3\le D$.
The clique condition bounds the total $w$ by two on every clique in a
minimal counterexample.

To spell out the palette change in the cited proof, take $q$ bipartite
parts and one independent set. The switches and the estimate for each
path label are independent of the number of parts. With its notation
the path visits receive at most $|U|-1-m+\sum_{x\in U} w_x/3$. Each
vertex $x$ makes at least
$`3q+2-d_x-\mathbf1_{x\in T}`$ path visits, where $T$ consists of
the independent-set visitors. Its contribution is at least
$`1+w_x/3-\tau_x+(1-\mathbf1_{x\in T})w_x`$.
As in that proof $\sum_{x\in T}\tau_x\le m$. The total contribution
therefore exceeds the upper bound by at least one.

## The range to check

We can take $G$ to be 6-regular by repeatedly doubling and joining
corresponding deficient vertices, then restricting the coloring.
Let $H=L(G)^2$. Its vertices are the edges of $G$. Two edges conflict
if they meet or an edge joins their endpoint sets. For $e=xy$ let

```math
 X_e=(N(x)\cup N(y))\setminus\{x,y\},\quad
 t_e=|N(x)\cap N(y)|,\quad \ell_e=6t_e+|E(G[X_e])|.
```

Counting the edges meeting $N(x)\cup N(y)$ by degrees and subtracting
internal edges gives $d_H(e)=60-\ell_e$. With $q=24,D=60$, we need only
consider cliques $Q$ whose edges have $\ell_e\le11$. Write $n=|Q|$,
$L=\sum_{e\in Q}\ell_e$ and $A=38/3$.

Suppose that $W=\sum_{e\in Q}1/(A+\ell_e)>61/30$. Thus $n\ge26$.
For an upper cutoff we use Theorem 4 of Peng and Wu,
https://zenodo.org/records/25143307/files/main.pdf#page=5,
with degree sum bound 12. This is the same reciprocal inequality used
in the general bound above. It gives
$\sum_{e\in Q}1/(29+\ell_e)\le1$.
The function $u/(1-(29-A)u)$ is convex on $[1/40,1/29]$. Its chord
there, evaluated at $u=1/(29+\ell_e)$ and summed, gives

```math
 W\le \frac{1160-(29-A)n}{A(A+11)}.
```

Already at $n=34$ this is below $61/30$. The chord of $1/(A+t)$
on $[0,11]$ also gives $W\le n/A-L/(A(A+11))$. Consequently

```math
 26\le n\le33,\qquad
 L\le U=\left\lfloor\frac{71(45n-1159)-1}{135}\right\rfloor.
 \tag{1}
```

We exclude (1) by integer linear combinations of counting constraints.
Only the upper cutoff used Peng and Wu.

## Pairs in the support

Call edges of $Q$ red, other edges blue. Let $r_x$ be the red degree
of $x$. Active vertices are those with $r_x>0$. Write $v_r$ for their
number in degree $r$. A histogram satisfies $\sum_{r=1}^6 r v_r=2n$.
It fixes the number of unordered pairs in each pair of degree classes,
namely $v_r v_s$ for distinct classes and $\binom{v_r}2$ within a class.

Let $R_x$ be the red neighbors of $x$. For distinct active vertices
$x,y$ put $r=r_x,s=r_y$. Let $j$ indicate adjacency and $k$ indicate a
red edge between them, each taking values zero or one. Put

```math
 a=|R_x\cap N(y)|,\quad b=|R_y\cap N(x)|,\quad
 z=|R_x\cap R_y|,\quad c=a+b-z.
```

Thus $c$ counts the common neighbors reached by at least one red edge.
Write $p=r-k-a$ and $t=s-k-b$. There are $p$ red neighbors of $x$
other than $y$ that miss $y$, and similarly $t$ on the other side.
Thus $c+\max(p,t)+j\le6$. For red $xy$ we have $c\le1$ by the loss
cutoff. These restrictions and the defining ranges are used by
`pair_types`. We count unordered pairs, taking $r\le s$ and breaking
ties by $a\le b$. The contributions below include both orientations.

For nonadjacent $x,y$ all $pt$ edges between these two private sets
must exist. Otherwise two red edges, one from each side, do not
conflict. When $pt>0$ this forces $\max(p,t)\le5$. Also at each
private red edge from $x$ its loss counts at least $(p-1)t$ edges
between the other private neighbors of $x$ and the private neighbors
of $y$. Similarly $(t-1)p\le11$. This proves the remaining restrictions.

### Constraints summed over each degree class

Fix $x$ of degree $r$ and sum over all other active $y$. We obtain

```math
 \sum k=r,\qquad \sum (j-k)\le6-r,\qquad
 \sum a\le5r,\qquad\sum c\le30,
```

by degrees and by counting two-step paths out of $x$. Further,

```math
 \sum b=\sum j s-r,\qquad
 \sum z=\sum k s-r.
```

For $b$, count red second steps after any first step, excluding the
return to $x$. For $z$ both steps must be red. A red second step
always ends at an active vertex.

For every integer $0\le h\lt r/2$ we also have

```math
 \sum_{y:\,j=0} (s-b)
 (\mathbf1_{a\le h}-\mathbf1_{a\ge r-h})\le0.
 \tag{2}
```

Indeed $s-b$ counts red edges from $y$ with both endpoints outside
the closed neighborhood of $x$. For such an edge $yu$, every red
edge at $x$ must be met by a connector from $y$ or $u$. Thus the
two values of $a$ at its ends sum to at least $r$. Each low end in
(2) has a high end opposite it. The program calls these the
`cover` inequalities.

### Two ways to charge the losses

For each active $x$,

```math
 \sum_y a(c-1+6j)\le\sum_{u\in R_x}\ell_{xu}\le11r.
 \tag{3}
```

For each red $xu$ and $y\ne x$ adjacent to $u$, the other common
neighbors of $x,y$ give four-cycles through $xu$. This counts at least
$c-1$ such cycles. Each uses an edge in $G[X_{xu}]$ opposite $xu$.
Two orientations of that edge could give different cycles only if
both endpoints were common neighbors of $x,u$. This is impossible
since $t_{xu}\le1$. The $6j$ term charges triangles through $xu$.
Restricting $y$ to active vertices can only reduce these counts.
The `cost` rows sum (3) by red degree and the `squares` row sums
its left side over all $x$, with upper bound $2U$.

For the second count let $B_x=\sum_{u\in N(x)} r_u$. At each red
$xy$ all red edges meet $N(x)\cup N(y)$. Counting their incidences
inside this union gives

```math
 B_x+B_y-(r+s)-n+1
 =|Q\cap E(G[X_{xy}])|+\sum_{u\in N(x)\cap N(y)}r_u\le\ell_{xy}.
```

Indeed the internal red edges at $x,y$ number $r+s-1$. Summing over
red edges gives the `surplus` constraint

```math
 \sum_{(x,y)} j r s-\sum_x r_x^2\le n(n-1)+U,
```

where the pair sum is ordered, since $\sum_x r_x B_x$ counts both
directions.

### Two red steps between vertices of the same degree

Let $P_{rs}$ count red paths of length two with both ends of degree
$r$ and center of degree $s$, identifying the two directions. The
sum $\sum_s P_{rs}$ equals the sum of $z$ over unordered pairs of
vertices of degree $r$. We only need the upper bound by this sum.
This is the `wedge` row.

Let $M_{rs}$ count ordered red edges from degree $r$ to degree $s$.
A possible center of degree $s$ with $b'$ red neighbors of degree $r$
contributes $\binom{b'}2$ paths. For every $h=1,\ldots,s-1$ the
integer inequality $\binom{b'}2\ge h b'-\binom{h+1}2$ gives

```math
 h M_{rs}-\binom{h+1}2 v_s-P_{rs}\le0.
```

These are the `tangent` rows. All $P_{rs}$ are nonnegative.

## Finite verification

The checker is at
https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-nesetril/check_degree_six.py.
For each $n$ in (1), `profiles` tries every possible count in degrees
six down to two, then uses the remaining degree sum as the number
of degree-one vertices. It discards only supports with fewer than
$n$ possible unordered pairs.

The rows above have right side zero except for `squares` and
`surplus`. A certificate is a linear combination with integral
multipliers, nonnegative on the inequalities. Each vertex contributes
a fixed coefficient determined by its degree. For each pair of degree
classes, take the smallest combined coefficient over the possible
pair types. This is a lower bound on what any pair in these classes
contributes. The remaining coefficients, on the free path counts,
must be nonnegative. Thus the lower bound for any histogram is a
dot product on six vertex counts and 21 pair counts. If it strictly
exceeds the combined right side, that histogram is impossible.

The numerical optimizer suggests multipliers by minimizing total
constraint violation at one selected histogram. No floating-point
test can remove a histogram. The function `check` verifies the signs,
forms the minima and checks the path coefficients using Python
integers. The last dot product uses signed 64-bit integers. Every
group count is at most $\binom{66}2=2145$. The program requires
2145 times the sum of absolute coefficient values, plus the absolute
right side, to be below $2^{62}$ before this multiplication. It stops
with an error if the selected histogram is not excluded.

With Python 3.12, NumPy 1.26.4 and SciPy 1.11.4, run
`python3 check_degree_six.py`. Our run returned status zero and printed

```text
26 edges: 10829 histograms, 16 certificates
27 edges: 12692 histograms, 17 certificates
28 edges: 14800 histograms, 23 certificates
29 edges: 17180 histograms, 33 certificates
30 edges: 19858 histograms, 55 certificates
31 edges: 22856 histograms, 59 certificates
32 edges: 26207 histograms, 65 certificates
33 edges: 29941 histograms, 79 certificates
All histograms excluded by integer checks.
```

The number of certificates can depend on the optimizer. The run
excluded all 154,363 histograms, proving the needed clique bound and
therefore the theorem. OpenAI Codex developed and ran the checker.
Separate Codex agents derived and checked the exterior-edge count,
checked the odd-color reduction and reviewed the source and counting
constraints by inspection. This is a computer-assisted argument
without Lean verification.
