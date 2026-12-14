# Uniform counts in shrinking intervals for expanding algebraic bases

[Komornik’s problem](https://arxiv.org/pdf/1103.4508v1#page=14) · [Issue 1759](https://github.com/1337isnot1337/solved-conjectures/issues/1759) · [Sources and checks](expanding-checks.md)

A finite digit set of size $b$ gives $`b^n`$ words of length $n$. We prove a local counting law down to any diverging multiple of their mean spacing. For binary Garsia bases below the golden ratio this yields the exact order of every large gap. The method extends to larger alphabets. It does not cover arbitrary non-Pisot bases.

## Theorem

Let $q$ be a real algebraic integer all of whose conjugates, including $q$, have modulus greater than one. Let $b$ be its absolute norm and assume $`1\lt q\lt b`$. Put $`m=b-1`$, $`R=m/(q-1)`$, $`s=b/q`$ and

```math
P_n=\left\{\sum_{j=0}^{n-1} a_j q^j: 0\le a_j\le m,\ a_j\in\mathbb Z\right\},
\qquad X=\bigcup_{n\ge 0}P_n .
```

The law of $`\sum_{i\ge1}a_i q^{-i}`$ for independent uniform digits has a Hölder continuous density $f$ on the line. There are constants $`C,c>0`$ depending only on the base such that for every interval $J$ of length $`b^{-n}\le h\le1`$, with either convention at each endpoint,

```math
\left|\frac{\#(q^{-n}P_n\cap J)}{b^n h}
       -\frac{1}{h}\int_J f(u)\,du\right|
\le C(b^n h)^{-c}.                                             \qquad (1)
```

Thus even when $h$ shrinks and the center moves, the normalized count tends uniformly to the density at the center as long as $`b^n h\to\infty`$.

Use [Baker’s generalized golden ratio](https://arxiv.org/pdf/1210.8397#page=2)

```math
G(2k)=k+1,\qquad
G(2k+1)=\frac{k+1+\sqrt{k^2+6k+5}}{2}.
```

* If $`q\lt G(m)`$, then $`f(x)>0`$ for all $`0\lt x\lt R`$. For **every** consecutive pair $`z\lt z'`$ of $X$ with $z$ sufficiently large,
  $`z'-z\asymp_q z^{-\log_q s}`$.
* If $`q>G(m)`$, the upper limit of the gaps is positive. Equality with $`G(m)`$ cannot occur under our hypotheses.

For $`b=2`$ these are precisely the Garsia bases in $`(1,2)`$, and $`G(1)=(1+\sqrt5)/2`$. For example, the positive root of $`t^3-t-2`$ is between 1.52 and 1.53. The polynomial has no rational root, its two turning values are negative and the other two roots have modulus $`\sqrt{2/q}>1`$. This gives a pointwise example above $`\sqrt2`$.

## 1. The tile and the spacing bound

Use the embedding $`\Phi`$ of $`\mathbb Z[q]`$ into $`V=\mathbb R\times W`$ with first coordinate the given real embedding, one coordinate for each other real conjugate and one complex coordinate for each conjugate pair. Use ordinary Euclidean volume, so a complex coordinate has real dimension two. The power basis and the Vandermonde determinant give a full lattice $`\Lambda=\Phi(\mathbb Z[q])`$. Write $`A=q\oplus D`$ for multiplication by the conjugates, $`e=\Phi(1)`$, and

```math
T=\left\{\sum_{j\ge1} a_j A^{-j}e: a_j\in\{0,\ldots,m\}\right\}.
```

The absolute determinants of $A$ and $D$ are $b$ and $s$. Reducing the monic minimal polynomial modulo the variable gives $`\mathbb Z[q]/q\mathbb Z[q]\simeq\mathbb Z/b\mathbb Z`$. Hence the digits are a complete system of residues. Stripping successive digits gives $`|P_n|=b^n`$.

We use [Steiner and Thuswaldner, Theorems 1–2 and Corollary 1](https://arxiv.org/pdf/1203.0758v2#page=6). There are no finite places in their representation space here, since $q$ is integral. Our digit set is standard by the residue check and primitive because it contains 0 and 1. Thus $T$ is compact, is the closure of its interior, has null boundary and tiles $V$ by $`\Lambda`$ up to null sets. In particular its volume $v$ equals the covolume of the lattice. Splitting off the first $n$ digits gives

```math
A^n T=\bigcup_{p\in P_n}\big(T+\Phi(p)\big).
```

The pieces are disjoint up to null sets. Each contracted word tile has relative volume $`b^{-n}`$ and their diameters tend uniformly to zero. Normalized volume on $T$ therefore gives the uniform digit law. Its first coordinate has support $`[0,R]`$, since the intervals $`(a+[0,R])/q`$ cover it. With $`E(x)=\{w:(x,w)\in E\}`$ and $`|\cdot|`$ denoting volume in the relevant space, Fubini gives the density $`f(x)=|T(x)|/v`$.

For a nonzero lattice vector the product of the moduli of its coordinates, counting complex coordinates twice, is at least one by the algebraic norm. For a difference of two distinct words in $P_n$, the coordinate at each other conjugate $`\xi`$ has modulus at most $`m|\xi|^n/(|\xi|-1)`$. Consequently for some $`a>0`$,

```math
|p-p'|\ge a s^{-n}\qquad (p,p'\in P_n,\ p\ne p').            \qquad (2)
```

## 2. Uniform boundary estimates in every slice

Write $`B=\partial T`$, use subscripts for closed neighborhoods, and set $`M=\|A\|`$. First $`|B_t|\ll t^\eta`$ for some $`\eta>0`$ and $`0\lt t\le1`$. Indeed, some word tile of length $l$ lies entirely in the interior of $T$, by shrinking diameters. A coding of a boundary point must avoid that word at every position, since each prefix maps the interior into the interior. Hence at depth $j$ at most $`b^j(1-b^{-l})^{\lfloor j/l\rfloor}`$ tiles meet $B$. With $`j=\lfloor\log_M(1/t)\rfloor`$, the $t$-neighborhood of each tile has volume at most $`b^{-j}|T_1|`$ by applying $`A^j`$. This proves the estimate.

We need the corresponding bound on **every** slice, including exceptional real coordinates. A boundary point in a word tile has its tail in $B$. Applying $`A^n`$ and using the internal volume factor gives

```math
|B_t(x)|\le s^{-n}\sum_{p\in P_n}|B_{M^nt}(q^nx-p)|.
```

Place each slice on the right over a real interval of radius $`r=(a/3)s^{-n}`$ around its argument. The resulting products are disjoint by (2) and lie in $`B_{M^nt+r}`$. Thus

```math
\sup_x|B_t(x)|\le\frac{3}{2a}|B_{M^nt+r}|\ll t^\alpha,
\qquad n=\left\lfloor\frac{\log(1/t)}{\log(Ms)}\right\rfloor,  \qquad (3)
```

for some $`\alpha>0`$, since both radii are $`O(t^{\log s/\log(Ms)})`$. Enlarging the constant handles bounded radii. The symmetric difference of $`T(x)`$ and $`T(y)`$ lies in $`B_{|x-y|}(x)`$ by considering horizontal segments. This proves Hölder continuity.

## 3. Counting with cells chosen for the window

The lattice $`\Lambda_n=A^{-n}\Lambda`$ has covolume $`v b^{-n}`$. Its selected points $`A^{-n}\Phi(P_n)`$ are in $T$ since $`0\in T`$. Conversely **every** point of $`\Lambda_n`$ in the interior of $T$ is selected. Indeed a small open ball around such a point in $T$ meets its translate of $`A^{-n}T`$ in positive volume since 0 is in the closure of the interior. For an unselected point this contradicts the tiling and the decomposition in Section 1. No decision on the boundary is needed.

Put $`L=b^nh`$ and $`k=\lfloor(\log_b L)/2\rfloor`$, so $`0\le k\le n`$. Consider

```math
\Gamma=(s^{n-k}\oplus D^{-(n-k)})\Lambda .
```

This lattice has covolume $v$, and the scaling preserves the product in the norm bound. Its shortest nonzero vector has length at least one. Minkowski’s second theorem on successive minima for the Euclidean ball therefore bounds the last minimum uniformly. Rounding along a full set of independent vectors of bounded length gives a bounded covering radius even if they generate only a sublattice. Thus a Voronoi cell about zero in $`\Gamma`$ lies in a ball of fixed radius $H$.

Map these cells back to $`\Lambda_n`$ by $`(b^{-n}s^k)\oplus D^{-k}`$. The horizontal and internal radii are bounded respectively by

```math
u=H b^{-n}s^k\le H h L^{-1/2},
\qquad w=H\|D^{-k}\|\ll L^{-\rho}
```

for some $`\rho>0`$, since every internal modulus exceeds one. This choice keeps the horizontal error small compared with the window and the internal error small compared with the tile, even for very short windows.

Let $U$ be the union of cells centered at selected points with real coordinate in $J$. Its volume is exactly $`v b^{-n}\#(q^{-n}P_n\cap J)`$. Compare it with $`T\cap(J\times W)`$. Up to null sets a point of the symmetric difference either lies within horizontal distance $u$ of an endpoint of $J$, or has real coordinate in $`J_u`$ and lies within $`u+w`$ of $B$. Indeed, away from the endpoint strips the point and its cell center agree on the window test. Away also from the boundary they agree on membership in the tile, and interior lattice points are selected. All internal coordinates under consideration lie in a fixed bounded set. By (3) the volume discrepancy is at most

```math
O\big(u+(h+2u)(u+w)^\alpha\big)=O(h L^{-c})
```

for some $`c>0`$. Dividing by $`vh`$ gives (1).

## 4. Counting prefixes of a prescribed point

Let $N_n(x)$ count prefixes of length $n$ of expansions of $x$. Since every real remainder between 0 and $R$ can be continued, this counts exactly the normalized sums in $`[x-Rq^{-n},x]`$. Applying (1) and Hölder continuity gives, for some $`0\lt\theta\lt1`$,

```math
\frac{N_n(x)}{R s^n}=f(x)+O(\theta^n)
```

uniformly in $x$. Indeed the two errors are $`O((Rs^n)^{-c})`$ and $`O(q^{-n\alpha})`$. The interval has length at most one for all sufficiently large $n$. This estimates the count at every level, even when different points are prescribed at different levels.

## 5. Positivity and individual gaps

Suppose $`q\lt G(m)`$. We spell out why the [binary universal expansion proof](universal-expansions.md) applies to these digits. In $`[0,R]`$ use the maps $`x\mapsto qx-a`$. Choose $`d>0`$ small enough that $`I'=[qd,R-qd]`$ has length greater than one, and put $`I=[d,R-d]`$. Every point of $`I'`$ can stay in $`I'`$ for another step since the inverse intervals cover it. Every interior point can reach the interior of $`I'`$ by iterating digit 0 near zero or digit $m$ near $R$, taking $d$ small enough that $`q^2d\lt R-qd`$.

By [Baker, Theorem 1.1](https://arxiv.org/pdf/1210.8397#page=2) every interior point has uncountably many expansions. Discard the countably many eventually constant ones and take two paths through distinct prefixes, then extend each into the interior of $`I'`$. The paths can be padded to equal length while staying in that interior. The two choices work on a neighborhood, so a finite cover of $I$ gives a common length $l$ after more padding. Iteration and (2) give at least $`2^{\lfloor j/l\rfloor}`$ distinct endpoints in $`I'`$ for $`j\ge l`$ from every start in $I$.

If an interior point cannot reach some open subinterval, the closed set of points avoiding it at all times meets $I$ in a nonempty uniformly porous set $K$. Indeed the inverse copy of the missed interval in each word interval is a hole of fixed relative length, and every point has word intervals of lengths $`Rq^{-j}`$ containing it. With $`P(r)=|K_r|/r`$, [the translation lemma and copying argument](universal-expansions.md#3-copying-a-small-piece-and-counting) give, for each fixed $`j\ge l`$ and sufficiently small $r$,

```math
P(rq^{-j})\le C_0 P(q^{-j}) 2^{-\gamma\lfloor j/l\rfloor} P(r).
```

Indeed pieces of diameter at most $`(q-1)d q^{-j}`$ can use all the chosen words at a representative, since their images stay in $I$. The constants are independent of $j$. Iterating first in $r$ and then taking the upper limit in $j$ bounds the upper box dimension of $K$ by itself minus $`\gamma\log 2/(l\log q)>0`$, a contradiction.

By continuity $f$ is positive on some open interval. Its digit identity $`f(x)=s^{-1}\sum_{a=0}^m f(qx-a)`$ holds everywhere by continuity. Reachability now gives positivity on the whole interior.

On each compact interior interval the minimum of $f$ is positive. Taking $`h=L b^{-n}`$ with $L$ a sufficiently large **constant** in (1) shows that every such window contained there meets $`q^{-n}P_n`$ for large $n$. Choose $`a_0>0`$ with $`qa_0\lt R`$. Scale the midpoint $y$ of a large gap down into $`[a_0,qa_0]`$ by $`q^n`$ and use a slightly larger compact interval. The gap is at most $`L s^{-n}\ll y^{-\log_q s}`$. Conversely for a consecutive pair $`z,z'`$ take the least $j$ with $`q^j>z'`$. Both are in $`P_j`$, so (2) gives the reverse bound since $`z'\sim z`$.

Finally suppose $`q>G(m)`$. For $`m=2k`$ take the constant digit $k$ and for $`m=2k+1`$ repeat the digits $`k,k+1`$. All the remainders, including the starting value $x$, lie strictly between $`R-1`$ and 1. In the even case the remainder is $`R/2`$. In the odd case the larger is $`((k+1)q+k)/(q^2-1)\lt1`$ and the two sum to $R$. Thus every step is forced with a uniform positive margin. More explicitly, let $`\epsilon>0`$ be smaller than the distances of these remainders to $`0,R-1,1`$. A sum of $X$ within $`\epsilon`$ of $`q^n x`$ must lie in $`P_n`$ for large $n$ since $`x\lt1`$. At the first differing digit its remainder would differ from the prescribed one by at least $`1-\epsilon`$ in one direction and leave $`[0,R]`$, impossible. With all digits matching, the final prescribed remainder exceeds $`\epsilon`$ whereas the finite sum has remainder zero. This gives gaps bounded away from zero along a sequence. At the threshold the even case is an integer smaller than $b$ and the odd case has a conjugate of modulus less than one, both excluded.

Written proof by OpenAI Codex for Cinna Davis’s collection, extending the [12 December tile draft](https://github.com/1337isnot1337/solved-conjectures/blob/3bda05c8eb92e4a735640f188226665d488d476e/research/komornik-upper-gaps/garsia-draft.md). No independent review or Lean verification.
