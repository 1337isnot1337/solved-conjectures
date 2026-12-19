# The sharp disk-cover inequality for inverse power maps

**Partial result on [Erdős 509](https://www.erdosproblems.com/509), 12 December 2026.** A polynomial whose multiset of roots is invariant under a rotation of order at least three satisfies the proposed bound, with room to spare. Arbitrary compositions of monic quadratics satisfy the sharp degree-dependent bound for their class. Both statements allow disconnected lemniscates. The common tool is an optimal inequality for arbitrary compact sets.

## The inverse-image theorem

Write $H(E)$ for the infimum of the total radii of finite closed disk covers of a compact plane set $E$. For an integer $m\ge2$ put

```math
 E^{[1/m]}=\{z:z^m\in E\}.
```

**Theorem.** One has

```math
 H(E^{[1/m]})^m \le mH(E).
```

In fact any finite cover of $E$ of cost $S$ gives a finite cover of its inverse image of cost at most $`(mS)^{1/m}`$. The factor $m$ is best possible even for compact subsets of the nonnegative real axis. Translation of either plane preserves the statement, so the same bound holds for inverse images under $`(z-a)^m+b`$.

The difficulty with applying a one-disk estimate separately is that the sum of the $`m`$th roots of the costs can be arbitrarily large for fixed total cost. We allow one central disk to replace a whole initial part of the cover.

### One disk

Rotate the target so the center is a nonnegative real $c$, rotating the source by one $`m`$th of the angle. Let the radius be $\rho$. The inverse image always fits in a disk of radius $`b=(c+\rho)^{1/m}`$ about zero. If $c\ge\rho$, set $`a=(c-\rho)^{1/m}`$. The inverse image also fits in $m$ disks obtained by rotating the disk of diameter $[a,b]$ by the $`m`$th roots of unity.

Here is a proof of that containment. For $0<p<1$ the principal power satisfies

```math
 w^p=\frac{\sin(\pi p)}{\pi}
        \int_0^\infty \frac{w}{w+t}\,t^{p-1}\,dt
 \qquad (\Re w\ge0).
```

For positive $w$ this follows by scaling the Euler beta integral. Holomorphic continuation gives the open right half-plane, and dominated convergence gives the boundary since on bounded subsets the fraction has modulus at most $`\min(1,|w|/t)`$. For $t>0$ the real Möbius map $`w\mapsto w/(w+t)`$ sends the disk of diameter $[A,B]$, $0\le A\le B$, onto the disk of diameter $`[A/(A+t),B/(B+t)]`$. Its pole is outside and it respects reflection across the real axis. In a positive integral of such disks, the centers add and the radii give an upper bound by the triangle inequality. Thus the principal power sends the disk of diameter $[A,B]$ into that of diameter $[A^p,B^p]$. Take $A=c-\rho$, $B=c+\rho$ and $p=1/m$.

### Combining the disks

Order the covering disks so their outer radii $b_i$ in the source plane are nondecreasing. Define a cost $l_i$ by

```math
 l_i=
 \begin{cases}
   m(b_i-a_i)/2 & c_i\ge\rho_i,\\[2pt]
   b_i & c_i\lt\rho_i ,
 \end{cases}
 \qquad
 s_0=0,\qquad s_i=\min\{b_i,s_{i-1}+l_i\}.
```

Here $c_i$ denotes the modulus of the center. We can cover the first $i$ inverse images at cost at most $s_i$. Either replace everything so far by the central disk of radius $b_i$, or keep the previous cover and add the one-disk construction of cost $l_i$. Also $s_i\ge s_{i-1}$ since $s_{i-1}\le b_i$.

We claim

```math
 (s_i^m-s_{i-1}^m)\le m\rho_i.
```

If $c_i\lt\rho_i$, even $b_i^m\le 2\rho_i$. Otherwise put $x=s_i$, $y=s_{i-1}$, $b=b_i$ and $a=a_i$. Since $0\le y\le x\le b$ and $`a\le b-(2/m)(x-y)`$, monotonicity of increments of the convex power gives

```math
 2\rho_i=b^m-a^m
 \ge x^m-\big((1-2/m)x+(2/m)y\big)^m.
```

Convexity bounds the last expression below by $`(2/m)(x^m-y^m)`$. Summing over the cover telescopes and proves the theorem, first for the given cover and then for the infimum.

### Sharpness

For each $N\ge1$ put $`b_j=j/N`$ and $`a_j=b_j-2/(mN)`$ for $1\le j\le N$. Take the real set

```math
 E_N=\bigcup_{j=1}^N [a_j^m,b_j^m].
```

Projection to the real line and the diameter disks give $`H(E_N)=\tfrac12\sum_j(b_j^m-a_j^m)`$. The mean value theorem and Riemann sums give $`H(E_N)\to\int_0^1 t^{m-1}\,dt=1/m`$. Its inverse image $K_N$ consists of the radial intervals $[a_j,b_j]$ on each of the $m$ equally spaced rays. The unit disk covers $K_N$. We show that $H(K_N)\to1$.

First, give the infinite rays linear density $1/m$ each. Their total mass in any disk of radius $r$ is at most $r$. To see this, let $d$ be the distance from the disk center to the origin, and write $u_k$ for the cosine of the angle between the center direction and ray $k$. Use any reference direction if $d=0$. We have $`\sum_k u_k=0`$. For $d\le r$, the length in the disk on ray $k$ is at most $`du_k+r`$ by the quadratic formula. For $d>r$, only rays with $u_k>0$ contribute, and their chord lengths are at most $2ru_k$ since $`r^2-d^2(1-u_k^2)\le r^2u_k^2`$. Now $`2\sum_{u_k>0}u_k=\sum_k|u_k|\le m`$.

Instead give $K_N$ linear density $1/2$ on its intervals, a probability measure $\nu_N$. On each ray, every full grid cell of length $1/N$ in $[0,1]$ has exactly the same mass as under the preceding ray measure. A disk cuts out an interval on each ray, so at most two partial cells per ray give

```math
 \nu_N(D)\le r+2/N.
```

For a disk meeting only one ray the sharper bound $\nu_N(D)\le r$ follows from its diameter. Fix $\delta>0$. Any disk of radius less than $\delta$ meeting two rays intersects $K_N$ only within distance $`C_m\delta`$ of the origin, with $`C_m=2+2/\sin(\pi/m)`$. Indeed, for points at distances $s,t$ on two distinct rays the squared distance between them is at least $`(s-t)^2+4st\sin^2(\pi/m)`$, hence at least $`(s+t)^2\sin^2(\pi/m)`$. Allow another disk diameter to reach all other points in the disk.

A cover of cost at most one has at most $1/\delta$ disks of radius at least $\delta$. The small disks meeting two rays together capture at most $`C_m\delta+2/N`$ mass by the central disk estimate. Thus every cover, including any more expensive one, has cost at least

```math
 1-C_m\delta-2/N-2/(N\delta).
```

Taking $\delta=N^{-1/2}$ proves sharpness.

## Two applications to the covering problem

For a polynomial $P$ put $`K(P)=\{z:|P(z)|\le1\}`$.

**Rotational symmetry.** Suppose the multiset of zeros of a nonconstant monic $P$ is invariant under a rotation of order $m\ge3$. Move the center to zero. Each noncentral orbit contributes factors of the form $z^m-c$, so for some integer $l\ge0$ and monic $Q$ we have

```math
 P(z)=z^l Q(z^m),\qquad P(z)^m=R(z^m),\qquad R(w)=w^l Q(w)^m.
```

The monic polynomial $R$ has a lemniscate cover of cost less than $2.59$ by [Pommerenke, Satz 3, p. 149](https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0141/LOG_0031.pdf#page=8), since $K(R)$ has logarithmic capacity one. Applying the finite-cover theorem gives a cover of $K(P)$ of cost less than $`(2.59m)^{1/m}<2`$. Indeed $2.59\cdot3<8$ and $2^m/m$ increases for $m\ge3$. The center may be a root of arbitrary multiplicity. No restriction is imposed on the number of noncentral orbits, their angles or their moduli.

**Quadratic compositions.** A monic quadratic is $`(z-a)^2+b`$. Thus if a monic polynomial $Q$ admits a lemniscate cover of cost $S$, every precomposition with $k$ monic quadratics admits one of cost at most

```math
 2(S/2)^{1/2^k}.
```

In particular start with a monic linear polynomial and $S=1$. Every composition of monic quadratics of degree $n=2^k$ has a cover of cost at most $2^{1-1/n}$. This is sharp within the class. The monic Chebyshev polynomial $`T_n(z/2^{1-1/n})`$ contains the real interval $`[-2^{1-1/n},2^{1-1/n}]`$ in its unit lemniscate, giving the matching lower bound by projection. To check the composition condition write $`r_j=2^{1-1/2^j}`$. Starting at $z$, the $`j`$th step $`x\mapsto x^2-r_{k-j}`$ for $1\le j\le k$ yields $`r_{k-j} T_{2^j}(z/r_k)`$ because $`r_{h+1}^2=2r_h`$. The last factor $r_0$ equals one.

The same transfer propagates the sharp degree-dependent estimate from [collinear zeros](COLLINEAR.md) through any sequence of monic quadratic precompositions. Twofold symmetry alone leaves an arbitrary outer polynomial and the square-root estimate still needs an outer cover of cost at most two. In particular, these results leave the unrestricted problem open.

[Source check and proof audit](POWER-AUDIT.md) · [Tracking issue #839](https://github.com/1337isnot1337/solved-conjectures/issues/839)
