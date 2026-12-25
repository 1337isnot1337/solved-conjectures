# Strong edge coloring by counting visits to odd cycles

OpenAI Codex and Cinna Davis, 25 December 2026

This is partial progress on Erdős 149, https://www.erdosproblems.com/149,
tracked at https://github.com/1337isnot1337/solved-conjectures/issues/339.
The parity-refined question is rank 447 in the December 23 ProofAtlas list,
https://www.proofatlas.ai/open-problems/#problem-erdos-nesetril-strong-edge-coloring-conjecture.
It asks whether every finite simple graph of maximum degree $d$ admits
a partition of its edges into at most $d^2+\lfloor d/2\rfloor^2$ induced
matchings. The conjecture remains open here.

**Bound.** For $d\ge 5$, let $K$ be the least integer satisfying

```math
2\left\lfloor\frac{3K}{2}\right\rfloor
 \ge \left\lfloor\frac{9d^2}{2}\right\rfloor-2d.
```

Then $K$ induced matchings suffice. This gives 34, 50, 69, 91, 116 and
144 colors for maximum degrees five through ten. The conjectured values
start at 29 and 45. The point of this bound is the range of finite
degrees. Cheng and Wang prove the sharp bound for $d\ge1275$ in
https://arxiv.org/abs/2612.29989. Liu, Wang and Shao prove it for degree
four in https://arxiv.org/abs/2612.33441.

The proof combines the switching construction in the latter paper with
a new way to sum the weights on its tree. For the application we use a
reciprocal inequality of Peng and Wu. We use both preprints as stated.

## A coloring criterion

Write $d_x$ for the degree of $x$ in a finite simple graph $H$. For
an integer $K\ge2$ put

```math
 s=\left\lfloor 3K/2\right\rfloor-1/3.
```

**Lemma.** Suppose $\Delta(H)<s$. If every clique $Q$ of vertices
of degree at least $K$ satisfies

```math
 \sum_{x\in Q}\frac{1}{s-d_x}\le 2,
```

then $H$ is $K$-colorable.

For odd $K$, delete a maximal independent set. Each surviving degree
drops by at least one and $s$ drops by one on replacing $K$ by $K-1$.
The hypotheses therefore pass to the remaining graph with the smaller
palette. Give the deleted set its own color. We can now take $K=2q$.

Suppose the conclusion fails. Take a smallest induced subgraph $F$ of
chromatic number greater than $2q$. Every vertex in it has degree at
least $2q$ in $F$. Set $w_x=1/(3q-d_x-1/3)$, using degrees in $H$.

### The switching tree

We use the construction and Claims 1 and 2 from the proof of Theorem 1
in Liu, Wang and Shao, pages 3–6 of https://arxiv.org/pdf/2612.33441v1.
Here are the facts needed before their numerical estimates begin.

* Omit one vertex of $F$ and partition the rest into $q$ bipartite
  parts. Such partitions exist by minimality. Maximize the total number
  of odd-order components in the parts, then minimize the total number
  of edges within parts. Each part contains at least two neighbors of
  the omitted vertex. In a part with exactly two, adding that vertex
  closes an even-order path component into an induced odd cycle. Omitting
  any other cycle vertex instead preserves both optima.
* Label the initial even-order path components. Start the tree at
  the initial omitted vertex. Retain one partition for each vertex $x$
  reached with $x$ omitted. At $x$, record a visit to each label whose
  part contains exactly two neighbors of $x$ and whose path they close.
  At the first visit to a label $S$ add it as a child of the visitor,
  then add as its children the other vertices of the cycle, one switch
  per child. A later visit adds no nodes. Write $U$ for the vertex nodes.
  If a label has $k$ children, its cycle has length $k+1$. In particular
  the sum of the child counts over labels is $|U|-1$.
* Index the cycle from 0 through $k$ in cyclic order, starting with the
  first visitor. A visitor belongs to $D_i$ if its retained path for
  this label omits cycle vertex $i$. By Claim 1, these classes partition
  the visitors, and for $i>0$ all of $D_i$ lies in the subtree of child
  $i$. By Claim 2, consecutive classes together induce a clique, including
  the last and the first.

These facts use only criticality and optimality of the partitions.
In particular the degree gap of six and the numerical clique hypothesis
in their theorem enter after the two claims.

### Bounding the excess at a label

Each visit from $x$ carries weight $w_x$. A part that gives no visit
has at least three neighbors of $x$, so $x$ makes at least $3q-d_x$
visits. Its total contribution is at least $1+w_x/3$.

Let $W$ be the total visit weight at one label. For a triangle all
visitors form a clique, so $W\le2=k$. For a longer cycle $k\ge4$,
write $a_i$ for the weight of $D_i$. We have $a_i+a_{i+1}\le2$
with indices taken cyclically. If $e=W-k>0$, summing over the cycle
gives $e\le1$. Omitting any class and pairing the remaining classes
consecutively gives $W-a_i\le k$. Hence

```math
 e\le a_i\le 2-e.
```

Let $A_i$ be the total weight of the vertex nodes in the subtree of
child $i$, for $1\le i\le k$. Thus $A_i\ge a_i$. Write $f(t)=\min(t,1)$.
We claim that

```math
 3\max(W-k,0)\le
 \sum_{i=1}^k f(A_i)-f\left(\sum_{i=1}^k A_i\right).
```

The right side is nonnegative by subadditivity. When $e>0$ and one
$A_i$ is at least one, the other $k-1$ terms each contribute at least
$e$. Otherwise, if $e>0$ and all $A_i<1$, their sum is at least
$W-a_0\ge k-2+2e\ge 2+2e$. Subtracting at most one leaves at least
$3e$, as claimed.

For each tree node $z$ let $A_z$ count the weight of all vertex nodes
in its subtree, including itself if it is a vertex. Sum the right side
of the claim over labels. Grouping at vertex nodes gives exactly

```math
 \sum_{x\in U}
 \left(f(A_x)-\sum_{S\text{ child of }x} f(A_S)\right)
 -f(A_{\mathrm{root}})\le \sum_{x\in U} w_x.
```

Indeed, $A_x=w_x+\sum_{S\text{ child of }x} A_S$, so subadditivity
bounds the summand by $f(w_x)\le w_x$. Consequently all labels together
receive at most $|U|-1+\sum_{x\in U}w_x/3$. The vertex contributions
total at least $|U|+\sum_{x\in U}w_x/3$. This contradiction proves
the lemma.

### A consequence for the local degree and clique number

If $\omega_x$ is the largest size of a clique through $x$, then every
nonempty finite graph satisfies

```math
 \chi(H)\le\max_x
 \left\lceil\frac{2(d_x+1)+\omega_x}{3}\right\rceil.
```

Take $K$ equal to the right side. For $K=1$ the graph is edgeless.
Otherwise $2s\ge 3K-5/3\ge 2d_x+\omega_x+1/3$ at every vertex.
For $x\in Q$ its weight is therefore at most $2/|Q|$. Apply the lemma.

For comparison, Murff and Arsiwalla use triples and pairs of colors
in https://arxiv.org/pdf/2612.39835v1#page=10. Their Theorem 1.2
gives the global coefficient $1/4$ on the clique number and a local
inequality. Wu and Peng give bounds with a smaller leading degree coefficient
and an additive error in https://doi.org/10.5281/zenodo.25115320.
The statement here applies at every degree without an additive error
outside the ceiling. It leaves Reed's proposed coefficient $1/2$ open.

## Applying the criterion to edges

Take $H=L(G)^2$, the graph in which two edges of $G$ are adjacent
if they share an endpoint or a third edge meets both. Write

```math
 M=2d^2-2d,\qquad B=5d^2/2-1,\qquad r=s-M.
```

Counting edges at distance one and two gives $\Delta(H)\le M$.
Theorem 4 in Section 2.1 of Peng and Wu,
https://zenodo.org/records/25143307/files/main.pdf#page=5,
with adjacent degree sum bound $2d$, gives for every clique

```math
 \sum_{x\in Q}\frac{1}{B-d_x}\le1.
```

Their local theorem allows every positive integral degree sum bound.
The large-degree restriction in their global coloring theorem does
not enter this application.

By the choice of $K$ we have $2r\ge B-M-1/6$, so $r>0$. If
$2r\ge B-M$, then $2(s-d_x)\ge B-d_x$ for all $d_x\le M$,
which proves the required clique bound.

The only other case has $d$ odd and $2r=B-M-1/6$, since
$2\lfloor3K/2\rfloor$ is integral. Consider a clique with all
$d_x\ge K$ and write $n=|Q|$. If $n\le 2r$, each vertex contributes
at most $1/r$ and we are done. Otherwise $n\ge B-M+1/2$ since
$B-M$ is a half-integer.

Here $B>s>M$. If $K>M$ there is no nonempty clique to test.
For $K\le z\le M$, convexity of $t/(1-(B-s)t)$ in $t=1/(B-z)$
bounds it by the chord through the endpoints, giving

```math
 \frac{1}{s-z}\le
 \frac{(B-M)(B-K)}{r(s-K)}\frac{1}{B-z}
 -\frac{B-s}{r(s-K)}.
```

Summing, the reciprocal inequality bounds the left hand sum by

```math
 \frac{B-M}{r}
 -\frac{(n-(B-M))(B-s)}{r(s-K)}
 \le 2+\frac{1}{6r}-\frac{B-s}{2r(s-K)}\le 2.
```

The last inequality uses $3(B-s)\ge s-K$. Indeed
$3B+K-4s=B+K-2M+1/3$ and
$K\ge 3d^2/2-2d/3-1/6$, making this positive for $d\ge5$.
This proves the bound.

## A second bound from weighted cliques

For the same $d\ge5$, one can instead take the least integer $K$ with

```math
 \left\lfloor\frac{3K}{2}\right\rfloor
 \ge \frac{2237}{1000}d^2-\frac d7-\frac23.
```

Either bound can be used. This one improves the quadratic coefficient
by using a restriction on how many edges in a strong clique can have
nearly the maximum possible conflict degree.

For a strong clique $Q$, give its edges weights $0<R_e\le1$ and put

```math
 p=\sum_{e\in Q}R_e,\qquad \rho=p/d^2,\qquad
 g_e=2-\frac{d_H(e)+1}{d^2}.
```

Write $\mathbb E$ for sampling edges independently with probabilities
$R_e/p$. We first show

```math
 \rho\ge9/20 \quad\Longrightarrow\quad
 \mathbb E g_e\ge\frac{289}{5000}\rho.
 \tag{1}
```

For $e=uv$, let $S_e=N_G(u)\cup N_G(v)$ and let $m_e$ be the number
of edges of $G$ inside $S_e$. The closed conflict neighborhood consists
of the edges meeting $S_e$. Counting their endpoints in $S_e$ gives

```math
 d^2g_e\ge m_e+d\,|N_G(u)\cap N_G(v)|.
 \tag{2}
```

### Witnesses for three sampled edges

For any two sampled edges choose an edge of $G$ joining one endpoint
of each. Such a witness exists by the strong clique property. Fix the
choice for each unordered pair of distinct edges, including which
endpoint represents which edge. On two occurrences of the same edge,
use that edge and assign its ends by an independent fair coin. For
$e=uv$ write $b_{eu}$ and $b_{ev}$ for its two probabilities of
supplying the indicated endpoint against a random other sample. Put

```math
 V=\mathbb E (b_{eu}-1/2)^2.
```

Take three independent samples. Call an occurrence consistent when it
supplies the same endpoint in both of its witnesses. Its probability
of consistency is $1/2+2V$. If there are $j$ consistent occurrences,
there are at least $j-1$ pairs of them. By symmetry the probability
that the second and third are both consistent is at least $1/6+2V$.

Condition on the first edge $e$. When the other two are consistent,
the witness between them lies inside $S_e$. Each possible witness
accounts for at most $2d^2$ ordered pairs of edges, each of probability
at most $1/p^2$. Averaging and applying (2) gives

```math
 \mathbb E g_e \ge \rho^2(1/12+V).
 \tag{3}
```

### A second count using the adjacency matrix

Let $A$ be the adjacency matrix of $G$ and $R$ the symmetric matrix
with entries $R_e$ on clique edges and zero elsewhere. Set
$r=R\mathbf 1$, $z=Ar$ and $Z=r^\mathsf{T}r$.
For an edge $e=uv$ the entry $(A^3)_{uv}$ counts oriented edges
from $N_G(u)$ to $N_G(v)$. An edge can be counted twice only inside
their intersection, so (2) bounds this entry by $d^2g_e$. Therefore

```math
 2pd^2\,\mathbb E g_e \ge \mathop{\mathrm{tr}}(RA^3)
 \ge \mathop{\mathrm{tr}}(R^2A^2)=\lVert RA\rVert_F^2
 \ge (r^\mathsf{T}RAr/Z)^2 .
 \tag{4}
```

The second inequality follows by expanding
$`\mathop{\mathrm{tr}}(R(A-R)A^2)`$ entrywise. The last is Cauchy–Schwarz
against $rr^\mathsf{T}$.

When $e$ supplies $u$, the other sampled edge has an endpoint in
$N_G(u)$. Hence $z_u\ge p b_{eu}$ and likewise for $v$. Summing over
edges gives $r^\mathsf{T}Ar\ge p^2$, since $b_{eu}+b_{ev}=1$.
It follows that

```math
 \sum_{uv\in Q} R_{uv}(r_u-r_v)^2
 \le\sum_{uv\in E(G)}(r_u-r_v)^2
 \le d Z-p^2.
```

Now $Z=\sum_{uv\in Q}R_{uv}(r_u+r_v)$. Using the two endpoint
probabilities and then Cauchy–Schwarz gives

```math
 r^\mathsf{T}RAr
 =\sum_{uv\in Q}R_{uv}(r_u z_v+r_v z_u)
 \ge p\left(\frac{Z}{2}-\sqrt{pV(dZ-p^2)}\right).
```

Since $(dZ-2p^2)^2\ge0$, the square root divided by $Z$ is at most
$\sqrt{V/\rho}/2$. If $V\le(8/25)^2\rho$, (4) now gives
$\mathbb E g_e\ge (17/50)^2\rho/2$. Otherwise (3) gives at least
$\rho[(9/20)/12+(8/25)^2(9/20)^2]$. Both imply (1).

### From the mean to the coloring criterion

Let $h=2/d-1/d^2$ and $a=237/1000-1/(7d)$. We have
$g_e\ge h$ and $s\ge (2+a)d^2-1$.
If a clique violates the criterion, then on this clique

```math
 \sum_e \frac{1}{a+g_e}>2d^2,\qquad
 \sum_e \frac{1}{1/2+g_e}\le d^2.
```

The second inequality is Peng and Wu's. Choose
$R_e=(a+h)(1+2h)/((a+g_e)(1+2g_e))$, which is at most one.
Subtracting the two sums and then comparing the first to twice the
second gives, respectively,

```math
 \rho>\frac{(a+h)(1+2h)}{1-2a},\qquad
 \mathbb E g_e<1/2-2a.
```

For $x=1/d\le1/5$ we have

```math
 (a+h)(1+2h)\ge \frac{237}{1000}
 +\left(2+\frac{948}{1000}-\frac17\right)x+4x^2.
```

Indeed the remaining quadratic factor after the constant and linear
terms is $2(2-x)(2-x-1/7)-1-474/1000$, which exceeds four.
The displayed lower bound exceeds $(9/20)(1-2a)$, and multiplying
it by $289/5000$ gives a polynomial exceeding
$(1/2-2a)(1-2a)$ coefficient by coefficient. Thus (1) contradicts
the second strict inequality. This proves the second bound.

## Scope and checks

The companion Python script checks both palette formulas, the scalar
inequalities through degree 1274, the charging inequality for 2,494
quarter-integral label vectors on a five-cycle, and both mean bounds
on 242 weighted examples. The examples use a five-cycle with a leaf
at each vertex. Each cycle edge independently receives weight zero,
one half or one, excluding the all-zero case. These are finite checks
of the formulas. The proofs above cover arbitrary graphs.

https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-nesetril/check_partitions.py

The subtree estimate replaces the fixed slack per label in the final
count of Liu, Wang and Shao. The rounding argument matters already at
degree five. There, $K=34$ and the chord has slope $4257/1280$ and
intercept $-39/640$. At 22 or more vertices it gives a sum at most
$2541/1280$. At most 21 vertices give a sum at most $63/32$.

OpenAI Codex derived the subtree estimate and checked the rational inequalities
for degrees 5 through 1274. A second Codex agent checked the summation
over the tree. The second estimate uses a weighted trace argument developed by another
Codex agent in this session. These proofs have no Lean verification.

We also replayed the five certificate blocks supporting Peng and Wu's
reciprocal bound. Their verifier checked 23,790 coordinates in each
block and ran its certificate-level negative controls. The source is
https://github.com/zxcipo753/exact-ore-degree-erdos-nesetril-strong-edge-coloring/tree/f701e909313066011074343bf75c9fa3c5826a4f.
With the verifier and certificate from that revision in the same
directory, run the following from that directory.

```sh
python3 -I -B -W error -c 'import runpy; runpy.run_path("verify_exact_ore_en.py")["certificates"]()'
```

This reuses the authors' checker. It does not independently verify
its implementation or the analytic reduction to the certificate.

The earlier component-size and center-deletion arguments at
https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-nesetril
give the conjectured number under additional hypotheses. The explicit
finite-degree bounds at https://doi.org/10.5281/zenodo.25408224 include
36, 55 and 78 colors for degrees five, six and seven. These comparisons
are limited to the sources checked. No priority claim is made.
