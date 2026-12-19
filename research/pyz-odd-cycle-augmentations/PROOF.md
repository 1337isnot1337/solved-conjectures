# The Turán density of a graph with a growing common stem

Let $`F^{(r)}`$ be obtained from a graph $`F`$ by adjoining the **same**
$`r-2`$ new vertices to every edge. The link of an $`(r-2)`$-set $`S`$
in an $`r`$-uniform hypergraph consists of the pairs $`xy`$ outside
$`S`$ for which $`S\cup\{x,y\}`$ is an edge.

**Theorem.** For all $`n\ge r\ge2`$ there is an $`r`$-uniform hypergraph
on $`n`$ vertices with all these links bipartite and with at least

```math
\frac{1}{728r}\binom nr
```

edges. Consequently, for every fixed graph $`F`$ of chromatic number three,

```math
\frac{1}{728r}\le \pi(F^{(r)})\le\frac1r .
```

Here $`\pi`$ is the limit of the maximum density avoiding the specified
subhypergraph as $`n\to\infty`$ for each fixed $`r`$. The limit exists by
averaging over vertex subsets. For $`F=C_5`$ this gives the order asked for
in [Pikhurko, Yang and Zhu, Open Problem 6.1](https://arxiv.org/pdf/2610.11757v2#page=23).
The constant in the lower bound is deliberately loose.

## 1. How the construction works

Put vertices in numbered bins. We want every way of completing the same
$`(r-1)`$-set to an edge to use **one bin**. Then, in any link, once we
see an edge between two different bins its whole component alternates
between them. Edges within one bin still need a bipartition.

We will assign one residue to each eligible $`r`$-set. Inserting a vertex
into a bin that now has size $`t`$ will change the residue by an amount
that identifies the bin but leaves room for $`t!`$ possibilities.
We use this room to record successful binary tests on consecutive
vertices within bins. The same test index works in many bins at once.
The factorial cost is affordable because very few bins reach high levels.

## 2. A family on an ordered set

We recall the [ordered-set lemma from the first approach to this problem](https://github.com/1337isnot1337/solved-conjectures/blob/3777cc34c3e885f3dea725665fc5523c32590ba2/research/pyz-odd-cycle-augmentations/README.md).
Let $`t\ge2`$ and let $`B_1,\ldots,B_{t-1}`$ be any binary functions on a
linearly ordered set. Take the increasing tuples
$`x_1\lt\cdots\lt x_t`$ satisfying

```math
 B_p(x_p)\ne B_p(x_{p+1})\qquad (1\le p\lt t).
\tag{1}
```

All links obtained by fixing $`t-2`$ vertices are bipartite.

Indeed, fix $`d_1\lt\cdots\lt d_{t-2}`$. Number the gaps by the number
$`g`$ of fixed vertices to their left, from $`0`$ to $`t-2`$. Inside gap
$`g`$ the bit $`b_g=B_{g+1}`$ separates the two endpoints. We can flip
that bit separately on each gap. Where the indicated neighbor exists,
put

```math
 R_g=1-b_g(d_{g+1}),\qquad L_g=1-b_g(d_g).
```

For a pair in gaps $`g\lt h`$, its left and right endpoints must
have bits $`R_g`$ and $`L_h`$ respectively. At each intervening gap
$`g\lt i\lt h`$, (1) for the two fixed vertices bordering that gap
implies $`L_i\ne R_i`$.

Take $`u_0=0`$ and choose the flips modulo two by
$`u_g+u_{g+1}=1+R_g+L_{g+1}`$ for $`0\le g\lt t-2`$. Summing from
$`g`$ to $`h-1`$ gives $`u_g+u_h=1+R_g+L_h`$ for every such allowed
pair. Thus the bit $`b_g(x)+u_g`$ modulo two is a proper coloring of
the link, also when there is only one gap.

## 3. Recording simultaneous tests

Fix a vertex order and an assignment to $`q=4r`$ numbered bins. For
$`E`$ of size at most $`r`$, write its vertices in bin $`i`$ as

```math
 x_{i,1}\lt\cdots\lt x_{i,k_i},\qquad
 N_j(E)=\{i:k_i\ge j\}.
```

Thus $`N_0`$ contains all $`q`$ bins. For each $`1\le p\lt r`$ we
test the pairs in positions $`p,p+1`$ in all bins of
$`I=N_{p+1}(E)`$ at once. The following use of parity over transversals
builds on the [zero-or-two construction](https://github.com/1337isnot1337/solved-conjectures/blob/3a9eefe475b7ef1fe0d406e536573eb0b4b08b58/research/frankl-furedi-zero-two/PROOF.md).

For each $`p`$, each nonempty set of bins $`I`$ and each
$`a\in\{0,\ldots,p\}`$, assign independent fair bits
$`f_{p,I,a}(z)`$ to the tuples $`z`$ selecting one vertex from each bin
in $`I`$. All these tables are independent. They are sampled once and
shared by all sets $`E`$. Test $`a`$ passes for $`E`$ at position $`p`$
when

```math
 \sum_{z\in\prod_{i\in I}\{x_{i,p},x_{i,p+1}\}}
 f_{p,I,a}(z) = 1\pmod 2 .
\tag{2}
```

The sum uses distinct entries of a nonempty table. For fixed $`E`$ and
$`p`$ with $`I\ne\varnothing`$, the probability that no test passes is
$`2^{-(p+1)}`$. Require that some test pass at every such position.
Conditionally on the bin assignment, an $`r`$-set meets this requirement
with probability at least $`1-\sum_{p\ge1}2^{-(p+1)}=1/2`$.

Let $`d_p(E)`$ be the least passing index, using zero if $`I`$ is empty
or no test passes. This last convention lets us evaluate the following
integer on faces as well as on eligible edges.

```math
 G(E)=\sum_{p=1}^{r-1}p!\,d_p(E).
```

The digits are unique since $`0\le d_p\le p`$ and

```math
 \sum_{p=1}^{t-1}p\cdot p!=t!-1 .
\tag{3}
```

In particular, the largest index at which two strings differ outweighs
all lower indices together. Inserting a vertex in a bin reaching size
$`t`$ leaves every digit with $`p\ge t`$ unchanged. That bin participates
in none of their tests before or after the insertion. Consequently the
change of $`G`$ has absolute value at most $`t!-1`$. Also, between
**two** extensions of a common face both reaching size $`t`$, the two
values of $`G`$ differ by at most $`t!-1`$ since their upper digits
coincide.

Here is why the recorded digits help. Fix all bin sizes, all vertices
outside bin $`i`$ and the digits. Suppose bin $`i`$ has size $`t\ge2`$.
For each $`p\lt t`$ in (2) with $`a=d_p`$, summing over choices in
the other bins gives a single fixed binary function $`B_p`$ of the
vertex chosen from bin $`i`$. Equation (2) now says precisely that the
two values in (1) differ in that bin. Every eligible section with these
data fixed is therefore contained in a family from Section 2.

## 4. Separating the bins

For the moment work with integers. Define

```math
 H(E)=
 \sum_{t=1}^r(-1)^t t!\,
 \big|\{(a,b)\in N_{t-1}(E)\times N_t(E):a\lt b\}\big|.
```

Consider an $`(r-1)`$-set $`D`$ and insert a vertex in bin $`i`$,
bringing that bin to size $`t`$. Write $`N_j=N_j(D)`$ and denote the
change in a quantity by $`\Delta`$. Only $`N_t`$ changes, gaining
$`i`$. It appears as the second set at level $`t`$ and the first set
at level $`t+1`$. Hence

```math
 \Delta H=(-1)^t
 \left(t!\,|\{a\in N_{t-1}:a\lt i\}|
       -(t+1)!\,|\{b\in N_{t+1}:b\gt i\}|\right).
\tag{4}
```

At $`t=r`$ the second count is zero. Compare two possible bins
$`i\lt i'`$ reaching the same $`t`$. The first count increases by at
least one, since $`i\in N_{t-1}`$. The second count cannot increase.
This is the reason for the alternating signs in $`H`$. The two
increments of $`H`$ are at least $`t!`$ apart, so by (3) the increments
of $`H+G`$ are distinct.

It remains to distinguish different values of $`t`$ without spending
too many residues. For $`0\le j\le r`$ set

```math
 B_j^*=\left\lfloor\frac{16r}{2^j j!}\right\rfloor,
 \qquad B_{r+1}^*=0 .
```

Require $`|N_j(E)|\le B_j^*`$ for every $`j`$. If an extension
satisfies these bounds then so does its face, and $`B_{t-1}^*\ge1`$.
By (3) and (4),

```math
 |\Delta(H+G)|\le R_t,\qquad
 R_t=2t!\,B_{t-1}^*+(t+1)!\,B_{t+1}^* .
```

Put consecutive disjoint integer intervals of lengths $`2R_t+1`$,
for $`1\le t\le r`$, into $`\{0,\ldots,M-1\}`$ where
$`M=\sum_{t=1}^r(2R_t+1)`$. Let $`b_t`$ be the midpoint of interval
$`t`$. The total length is linear in $`r`$. Indeed,

```math
 \sum_{t=1}^r R_t
 \le 32r\sum_{t\ge1}\frac{t}{2^{t-1}}
    +16r\sum_{t\ge1}\frac{1}{2^{t+1}}
 =136r,\qquad M\le273r.
```

Our checksum is

```math
 C(E)= H(E)+G(E)+\sum_{t=1}^r b_t |N_t(E)|\pmod M.
\tag{5}
```

The increment from $`D`$ to an allowed extension, taken in
$`\{0,\ldots,M-1\}`$, lies in interval $`t`$, since it is
$`b_t+\Delta(H+G)`$ before reduction. Therefore any two extensions
with the same residue must have the same $`t`$. Inside that interval
the strict separation proved using (4) forces the same bin.

## 5. Size and links

Assign the vertices to bins independently and uniformly. For a fixed
$`r`$-set $`E`$ and $`1\le j\le r`$,

```math
 \mathbb E|N_j(E)|\le q\binom rj q^{-j}
       \le \frac{4r}{4^j j!}.
```

Exceeding $`B_j^*`$ means exceeding the real number inside the floor.
By Markov's inequality and a union bound the probability of exceeding
any cap is at most $`\sum_{j\ge1}2^{-j}/4=1/4`$. The level-zero
bound is automatic. Combining with the conditional probability from
Section 3, the expected fraction meeting the caps and passing the tests
is at least $`3/8`$. Fix a realization attaining at least that fraction
and keep one largest residue class of (5) among these sets. Its density
is at least $`3/(8M)\ge1/(728r)`$.

Fix a link with stem $`S`$. At any vertex $`x`$ of positive degree, all
neighbors are in one bin by applying Section 4 to $`S\cup\{x\}`$.
Consequently every component with an edge across bins alternates
between two different bins. Every other nontrivial component is within
a single bin.

For pairs inside bin $`i`$, the sizes of all bins and the vertices
outside bin $`i`$ are fixed by $`S`$ and $`i`$. In particular, if
$`t`$ is the resulting size of bin $`i`$, all digits with $`p\ge t`$
are fixed. The terms of (5) other than $`G`$ are constant here, so
$`G`$ is fixed modulo $`M`$. Its possible values differ by at most
$`t!-1\lt M`$, by (3) and $`R_t\ge t!`$ for a bin actually reaching
$`t`$. Thus the digits are fixed as integers. By Section 3 the family
inside the bin satisfies (1), and Section 2 gives the required
bipartition after fixing the $`t-2`$ stem vertices in it.

This proves the construction. The same hypergraph avoids $`F^{(r)}`$
simultaneously for every nonbipartite graph $`F`$.

## 6. The upper bound for chromatic number three

We include an argument for the [known upper bound](https://arxiv.org/pdf/2610.11757v2#page=4).
Fix $`r`$ and $`F`$ with chromatic number three. A graph avoiding
$`F`$ on at most $`n`$ vertices has $`o(n^3)`$ triangles. Indeed,
a positive density of ordered triangles would contain a product of
three sets each of size $`|V(F)|`$, giving a complete tripartite
graph containing $`F`$.

For completeness, in any fixed number of coordinates a subset of
$`[n]^d`$ of density at least $`\delta\gt0`$ contains a product of
sets of any fixed size $`m`$ for all sufficiently large $`n`$.
For $`d=1`$ this is immediate. Otherwise at least a $`\delta/2`$
fraction of prefixes have at least $`\delta n/2`$ possible last
coordinates. A uniformly chosen $`m`$-subset lies among those choices
with probability bounded below in terms of $`m,\delta`$ on each such
prefix. One such subset therefore works for a positive fraction of
prefixes. Apply induction. For ordered triangles the three sets have
to be disjoint because no triangle repeats a vertex.

Now let an $`F^{(r)}`$-free hypergraph have $`e`$ edges. Every link is
$`F`$-free. Write $`d_D`$ for the number of edges through each
$`(r-1)`$-set $`D`$ and $`m_U`$ for the number within each
$`(r+1)`$-set $`U`$. Three distinct edges in $`U`$ give exactly
one triangle in the link of their intersection, and conversely.
Thus $`\sum_U\binom{m_U}3=o(n^{r+1})`$. Counting ordered pairs of
distinct edges meeting in $`r-1`$ vertices by their intersection or
their union gives

```math
 \sum_D d_D^2
 =re+\sum_U m_U(m_U-1)
 \le re+\sum_U m_U+o(n^{r+1})
 =ne+o(n^{r+1}).
```

For the inequality, $`m(m-1)\le m+3\binom m3`$ for all nonnegative
integers $`m`$. Cauchy–Schwarz bounds the left side below by
$`(re)^2/\binom n{r-1}`$. Writing $`e=\rho\binom nr`$ and dividing
by $`n\binom nr`$ gives
$`r(1-(r-1)/n)\rho^2\le\rho+o(1)`$. Taking the limit for extremal
hypergraphs proves $`\pi(F^{(r)})\le1/r`$ as claimed.
