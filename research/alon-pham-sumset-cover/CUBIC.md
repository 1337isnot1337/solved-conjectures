# Cubic witnesses and certificates at one pattern

[Issue 1376](https://github.com/1337isnot1337/solved-conjectures/issues/1376) · [Dimension reduction](README.md) · [Earlier quadratic argument](selection/README.md) · [Checks](check_cubic.py)

**Partial result, 12 December 2026.** We extend the estimate for binary output tables to cubic choices. For arbitrary sumsets we only need local certificates at the all-ones pattern. They may consist of a flat and one cubic test on that flat. The number of certificates elsewhere is irrelevant.

This concerns the shattering approach to [Alon and Pham, Conjecture 15](https://arxiv.org/pdf/2509.02561v1#page=17), also [Conjecture 17 in the author version](https://web.math.princeton.edu/~nalon/PDFS/randomss6.pdf#page=19). We do not know how to give these certificates for arbitrary shattered sets. The loss below is subpolynomial, larger than the desired polylogarithm.

## Two bounds

All pattern variables range over $V=\mathbb F_2^d$. We use base-two logs and write

```math
 B(m)=2^{\sqrt{\log(2m)\log\log(4m)}}.
```

All polynomial degrees refer to boolean functions in multilinear form. A cubic is allowed to have degree less than three.

**1. One-pattern certificates.** Let $G$ be any finite abelian group. Suppose $s$-element sets $A_x$ realize every requested pattern on distinct sums $g_1,\ldots,g_d$, with zero ordered representations of $g_i$ for $x_i=0$ and at least $s/t$ for $x_i=1$, including repeated summands. Here $s,t\ge1$. Put $b=(1,\ldots,1)$. Suppose that for each $a\in A_b$ there are a subspace $H_a$ of codimension at most $r\le\log^{O(1)}(2s)$ and a cubic $P_a$ such that

```math
 P_a(b)=1,\qquad x\in b+H_a,\quad P_a(x)=1\quad\Longrightarrow\quad a\in A_x .
```

Then $d\le t B(s)^{O(1)}$. In fact it suffices to have the positive counts at $b$ alone and the zero counts as stated. No condition is needed on how elements outside $A_b$ are chosen. The exponent implicit in the bound may depend on the fixed codimension bound.

**2. Cubic tables.** In the [table model](TABLES.md), let $U$ be an abelian group of order $m$ and $W$ a finite binary vector space. Suppose $f_x:U\to W$ has cubic dependence on $x$ in each output bit at each slot. For distinct tests $(u_i,w_i)$ put

```math
 R_i(x)=|\{v\in U:f_x(v)+f_x(u_i-v)=w_i\}|.
```

If $R_i=0$ for $x_i=0$ and $R_i\ge m/t$ for $x_i=1$, then $d\le t B(m)^{O(1)}$. There is no restriction on the ranks of the cubics or the size of $W$. Only the first bound relies on exact absence in its argument about certificates.

## Tools

A graph may have loops and multiple edges. Its colors are coordinates $i$ and each color is a matching, counting a loop once. Write $e_i(x)=x_i$. We use the [weighted incidence bound](selection/incidence.md) with unit capacities, based on [Ragavan, Section 11](https://hexagonmath.org/pdf/2612.01006v2#page=117). If each of at most $N$ vertices is assigned a linear subspace of $`V^*`$ of dimension $\log^{O(1)}(2N)$ and every edge of color $i$ has $e_i$ in the sum of the two endpoint spaces, there are at most $N B(N)^{O(1)}$ edges. One can pad a smaller graph with isolated vertices of zero capacity, retaining the actual vertex count as the factor in front of $B(N)^{O(1)}$.

We will use a local counting argument twice. For a graph on at most $N$ vertices let $L=\lceil\log(2N)\rceil$. In any nonempty remaining graph some ball of radius $j\lt L$ has its next ball of at most twice the size, by comparing successive sizes around any chosen root. A bound proportional to the vertex count on every ball of radius at most $L$ in every remaining graph thus gives the same bound up to a factor two on all edges. Count all edges touching the smaller ball inside the larger and delete the smaller. Both applications use the same ambient bound $N$ for radii and polylogarithms.

For a cubic $P$ put $\lambda(P)$ equal to the least codimension of a subspace on whose cosets $P$ always has degree at most two. It is subadditive by intersection. The cubic term after restriction to an affine subspace depends only on its direction, as is seen by substitution. Thus if a cubic drops degree on one coset, it drops on every parallel coset.

Use the bias $|\mathbb E(-1)^P|$ under uniform measure. By [Haramaty and Shpilka, Theorem 1](https://arxiv.org/pdf/0908.2853#page=4), a cubic of bias at least $\eta>0$ over the binary field is a sum of products of linear and quadratic functions and a cubic function of linear forms, with $O(\log^4(2/\eta))$ linear forms in total. Fix those forms. Applying this on any affine flat of codimension $h$ and passing to parallel cosets gives

```math
 \lambda(P)\le h+C\log^4(2/\eta)
 \quad\text{if the bias on that flat is at least }\eta .
 \tag{1}
```

The case of degree at most two is automatic. Also, a nonzero function of degree at most $k$ on a binary affine flat is nonzero on at least a $2^{-k}$ fraction. Fix all variables outside a monomial of highest degree. Its coefficient survives every fixing.

## A quadratic estimate with different conditions on different edges

Assign a quadratic $Q_v$ and a subspace $H_v$ of codimension at most $r$ to each vertex, where $r\le\log^{O(1)}(2N)$. For each edge $vw$ of color $i$ let $C_e$ be any affine coset of $H_v\cap H_w$. Suppose

```math
 \left|\mathbb E_{x\in C_e}(-1)^{Q_v(x)+Q_w(x)+x_i}\right|\ge \eta,
 \qquad \log(2/\eta)\le\log^{O(1)}(2N).
 \tag{2}
```

Then on a graph with $M\le N$ vertices the number of edges is at most $M B(N)^{O(1)}$.

Indeed, the rank of a quadratic means the rank of its polar bilinear form. A nonzero Walsh coefficient has absolute value two to the power minus half the rank, and the support lies in an affine flat of that rank. This follows by [squaring and averaging on the radical](selection/README.md). Restriction to a subspace of codimension $h$ loses at most $2h$ in rank, by deleting rows and columns in a suitable basis. Thus every edge has

```math
 \mathop{\mathrm{rank}}(Q_v+Q_w)\le 4r+2\log(1/\eta).
```

On a ball with root $z$ and radius at most $L$, add $Q_z$ to every $Q_v$. This preserves (2) and gives ranks at most $L(4r+2\log(1/\eta))$ by summing along paths. At each vertex take the span of the new Walsh support together with $H_v^\perp$. This has polylogarithmic dimension. Expand the two signs in (2). A character averages to zero on the coset unless its frequency annihilates $H_v\cap H_w$. Since that annihilator equals $H_v^\perp+H_w^\perp$, the two assigned spans contain $e_i$ in their sum. Apply incidence and local counting.

We can also allow signs $a_e Q_v+b_e Q_w$ in (2) for edge-dependent binary coefficients. Make two copies of each vertex, carrying the zero and the original quadratic, and use the specified copies. The matching condition persists. Changing $N$ by a constant factor affects only the implicit constants.

## Proof for one-pattern certificates

Use the $s$ elements of $A_b$ as vertices and all their unordered representations of test sums as colored edges. Each color is a matching. There are at least $ds/(2t)$ edges. For an edge $vw$ of color $i$, the two cubics both accept $b$ and cannot both accept on

```math
 F_e=(b+(H_v\cap H_w))\cap\{x:x_i=0\}.
```

If this opposite face is empty, $e_i\in H_v^\perp+H_w^\perp$. Count all such edges by incidence and set them aside.

**Step 1. A bound on the degree of the sum after restriction.** Suppose one endpoint polynomial vanishes identically on $F_e$. For this edge replace the *other* endpoint by a copy with polynomial one and its original subspace. At most one extra copy per vertex is needed. This keeps the two acceptances at $b$, the disjointness on $F_e$ and the matching condition. In this case the sum of the two polynomials is constant on the face.

For the other edges both acceptance probabilities on $F_e$ are at least $1/8$. Write $p,q$ for them. If each sign has bias at least $1/16$, use (1) on the two polynomials separately. Otherwise, say $p\ge 15/32$. Since the truth sets are disjoint, the mean of the sign of the sum there is $1-2(p+q)\le -3/16$. Use (1) on the sum. Thus in all cases, using the modified graph and polynomials, we have

```math
 \lambda(P_v+P_w)\le R=C_0(r+1)
```

for an absolute constant, since the face has codimension at most $2r+1$.

**Step 2. Common cubic part on a ball.** Take $N=4s$ and localize as above. On a ball of radius at most $L$ with root $z$, for each vertex take a subspace $K_v\subseteq H_v$ of codimension in $V$ at most $h=r+LR$ on whose cosets $P_v+P_z$ is quadratic. Use the path to the root and subadditivity. Fix absolute $C_1$ large enough that a cubic of bias at least $1/32$ on a flat of codimension at most $2h+1$ has $\lambda$ at most $2h+C_1$, by (1).

If $\lambda(P_z)\le LR+2h+C_1$, intersect each $K_v$ with a common subspace witnessing this bound for the root. On $b+K_v$ each $P_v$ now has a quadratic expression $Q_v$. Extend it to $V$ by choosing affine coordinates, keeping its degree. On $C_e=b+(K_v\cap K_w)$ the Boolean product $Q_v Q_w$ equals one at $b$ and is supported on $x_i=1$. Thus it has density at least $1/16$ there, and its correlation in absolute value with $(-1)^{x_i}$ is this density. Expanding each Boolean function as half of one minus its sign, some choice of endpoint coefficients in (2) has bias at least $1/16$. Here we use the refined subspaces $K_v$.

Now suppose $\lambda(P_z)> LR+2h+C_1$. Use the initial $K_v$ without further intersection, and extend $P_v+P_z$ from $b+K_v$ to a quadratic $Q_v$. Each $P_v$ has $\lambda(P_v)>2h+C_1$ by subadditivity. On the face of $C_e$ with $x_i=0$, if nonempty, each endpoint sign has bias less than $1/32$. Thus the two disjoint truth sets together miss less than a $1/32$ fraction. In fact they miss **nothing**. The function $1+P_v+P_w=1+Q_v+Q_w$ on this face records the missed points and has degree at most two. A nonzero such function has density at least $1/4$.

So $1+Q_v+Q_w$ on $C_e$ is supported on $x_i=1$ and takes value one at $b$. This conclusion also holds if the opposite face was empty. The ordinary real indicator of this event is $(1+(-1)^{Q_v+Q_w})/2$, and its density is at least $1/4$. Correlating as before gives (2) for one of the two terms.

In both cases the quadratic estimate bounds the edges inside the ball by its size times $B(4s)^{O(1)}$. Local counting now proves the first bound.

## Proof for cubic tables

For an arbitrary assignment of cubic phases $P_v$ to at most $m$ slots and a graph with each of $d\le m^2$ colors a matching, write

```math
 \beta_e=\left|\mathbb E_x(-1)^{P_v(x)+P_w(x)+x_i}\right|
```

for an edge $vw$ of color $i$. We show $\sum_e\beta_e\le m B(m)^{O(1)}$. Keep only edges with $\beta_e\ge \delta=(2m)^{-3}$, losing at most one in the sum. By (1), each retained sum $P_v+P_w$ has $\lambda$ at most $C\log^4(2m)$, since adding a linear function does not affect the cubic term.

Use $N=m$ and local counting with nonnegative edge weights $\beta_e$. On a ball with root $z$ choose subspaces $H_v$ of codimension at most $CL\log^4(2m)$ on whose cosets $P_v+P_z$ has degree at most two, just as in Step 2. Take a **single uniform point** $y\in V$. At each vertex extend this quadratic from $y+H_v$ to a quadratic $Q_{v,y}$ on $V$. On the coset $y+(H_v\cap H_w)$ the sum of the two extensions equals $P_v+P_w$. For each edge separately the random coset is uniform. Thus

```math
 \beta_e\le
 \mathbb E_y
 \left|\mathbb E_{x\in y+(H_v\cap H_w)}
              (-1)^{Q_{v,y}(x)+Q_{w,y}(x)+x_i}\right|.
```

For fixed $y$, apply the quadratic estimate to the edges whose inner absolute value is at least $\delta$. Their contribution is at most the ball size times $B(m)^{O(1)}$. Those below threshold contribute at most the ball size times $d\delta$. Averaging, then counting locally, proves the claimed phase estimate.

For the tests, $d\le m^2$ follows from the all-ones pattern since each ordered pair determines its test. Character orthogonality gives

```math
 \frac{dm}{2t}\le \sum_i\mathbb E_x (-1)^{1+x_i} R_i(x)
 \le \frac1{|W|}\sum_{\gamma\in W^*}
 \sum_{i,v}\left|\mathbb E_x
 (-1)^{\gamma(f_x(v))+\gamma(f_x(u_i-v))+x_i}\right|.
```

Each character gives one assignment of cubics. The involution $v\mapsto u_i-v$ supplies the color matching, with an unordered pair counted at most twice in the display. The phase estimate proves the second bound.

## A different argument when leading terms survive

Consider the first assertion with degree at most a fixed $k$, possibly greater than three. There is a useful extra case. Call an edge $vw$ eligible here if

```math
 \deg\left((P_v P_w)|_{b+(H_v\cap H_w)}\right)=\deg P_v+\deg P_w .
```

Suppose at least a fixed positive proportion of all representation edges are eligible. Then the same bound $d\le t B(s)^{O(1)}$ holds. This hypothesis concerns actual degrees of the supplied certificates and can fail even when both accept $b$. The cubic argument needs no such assumption.

Identify the top degree-$`a`$ part of a Boolean polynomial of degree $a$ with an alternating $a$-form, sending a squarefree monomial to the wedge of its coordinate forms. One may equivalently take the $a$-fold difference. Under affine restriction the degree-$`a`$ part restricts by the linear map of directions. On multiplying, the part in the sum of the degrees is the exterior product, since repeated variables lower the degree and signs disappear over the binary field.

Sample $2r+2k$ independent uniform vectors of $V$. At a vertex $v$ with leading form $A_v$ of order $a$, record $H_v^\perp$ and every linear form obtained by filling $a-1$ arguments of $A_v$ with sampled vectors. Record only the annihilator if $a=0$. The span has dimension at most $r+(1+2r+2k)^k$, polylogarithmic in $2s$.

Fix an eligible edge, set $H=H_v\cap H_w$ and write $D=\deg P_v+\deg P_w$. The form $T=(A_v\wedge A_w)|_H$ is nonzero. On the joint flat the product vanishes whenever $x_i=0$. Consequently

```math
 (e_i|_H)\wedge T=0
```

by multiplying by $1+x_i$ before taking the top part. With probability at least $2^{-2k}$, there are $D$ vectors in $H$ in the span of the samples on which $T$ evaluates to one. Indeed, condition on the images of the samples in $V/H$. The space of coefficient vectors giving linear combinations in $H$ has dimension at least $2k$. Take $D$ independent such coefficient vectors. Their combinations are independent uniform vectors of $H$, by uniformity on fibers and full row rank. Each successive contraction preserves a nonzero form with probability at least one half, since the kernel of contraction with a nonzero positive-order form is proper.

Evaluate the zero exterior product on these $D$ vectors and one variable argument in $H$. The result writes $e_i|_H$ as a sum of contractions of $T$ with $D-1$ vectors. Each such linear form comes from the two recorded spans by multilinearity and expansion of the exterior product. For $D=0$ the identity already gives $e_i|_H=0$. Lifting to $V$ costs only $H^\perp=H_v^\perp+H_w^\perp$.

Thus in expectation at least a $2^{-2k}$ fraction of the eligible edges satisfy the incidence condition, while for every sample the incidence bound applies to this subgraph. This proves the claim.

## Scope and audit

The [original literature screen](PRIOR-ART.md) and [quadratic audit](selection/audit.md) apply. The new inputs are the cubic structure theorem above and the use of opposite faces of flats containing a common certificate pattern. A 12 December refresh covered the two source versions, the [related higher-uniformity bounds](https://arxiv.org/abs/2610.08629), author materials, recent papers, available citation lists, related Erdős 788 discussions and the [venue checklist](../../docs/prior-art-venues.md). The two graph-theory-AI records were read directly. Their attempt leaves the general scale dependence open. Some catalogues had only partial or metadata coverage. OpenAlex and several Semantic Scholar citation queries were rate limited. No general solution was found in this bounded search.

The [script](check_cubic.py) checks local sign and density implications, restriction of cubic terms, conditional phase averaging and the leading-form span on small binary spaces. These checks do not certify the asymptotic estimates. Written argument with no independent or Lean review.
