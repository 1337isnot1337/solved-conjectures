# Distance to the nearest integer in a cubical dissection

Write $\delta(s)$ for the distance from $s$ to the nearest integer. Consider a finite tiling of an axis-parallel box with integer side lengths in dimension $d\ge2$ by axis-parallel cubes with real side lengths $s_i$. If some $s_i$ is nonintegral, then

```math
 \boxed{\displaystyle\sum_i\delta(s_i)^{d/2}\ge 2^{d/2}.}
```

The $2^d$ half-side cubes of the unit cube give equality. The two-dimensional inequality also has equality for arbitrarily small maximum distance. In the unit square place a square of side $(m-1)/m$ in a corner and use $2m-1$ squares of side $1/m$ to finish the tiling, for any integer $m\ge2$.

## The planar inequality

Write $s_i=n_i+\sigma_i\delta_i$, where $n_i$ is a nearest integer, $\delta_i=\delta(s_i)$ and $\sigma_i$ is $+1$ or $-1$. At ties fix either choice for the square, using it in both directions. Omit integer squares from sums below since their increments vanish.

For a cut $u$ on the circle of circumference one, use the function $F_u(x)$ equal to the fractional part of $x-u$. The change in $F_u$ from the left to the right of the horizontal interval of square $i$ is

```math
 \sigma_i(\delta_i-X_i(u)),
```

where $X_i$ indicates the short arc swept by moving from the left endpoint modulo one through signed distance $\sigma_i\delta_i$. This follows directly by counting a crossing of the cut. Use $Y_i(v)$ for the vertical interval. Each indicator has integral $\delta_i$. Ignore the finitely many endpoint cuts. The change over any interval of integer length is zero.

The product of a horizontal and a vertical change is additive over a rectangular dissection. Refine to the grid of all boundary coordinates and telescope in each variable. Therefore for all admissible cuts

```math
 0=\sum_i(\delta_i-X_i(u))(\delta_i-Y_i(v)).
```

In particular, writing $E=\sum_i\delta_i^2>0$ and $M(u,v)=\sum_i X_i(u)Y_i(v)$, we have

```math
 M(u,v)=\sum_i\delta_i X_i(u)+\sum_i\delta_iY_i(v)-E. \tag{1}
```

There is also a signed identity involving the actual side lengths. Apply the same telescoping rule to $F_u$ in one direction and the identity function in the other, and interchange the two directions. This gives

```math
 \sum_i\sigma_i s_i X_i(u)
 =\sum_i\sigma_i s_i\delta_i
 =\sum_i\sigma_i s_i Y_i(v). \tag{2}
```

Suppose $\sum_i\delta_i\lt2$. There are cuts $u_0,v_0$ each covered by at most one arc in its direction, by integration and integer multiplicity. Both uncovered is impossible by (1). If just one is covered, (2) equates zero to a nonzero signed length. Hence each is singly covered. Let $i$ be the horizontal witness and $j$ the vertical one. By (2) they have the same side length, hence the same distance $b>0$.

By (1), $M(u_0,v_0)=2b-E\lt1$ since $b\le1/2$. This nonnegative integer must be zero, so $E=2b$. The right side of (1) separates into a function of each cut. Substituting the two singly covered cuts gives

```math
 M(u,v)=M(u,v_0)+M(u_0,v)=X_j(u)+Y_i(v).
```

Every product of two arcs belonging to a square lies in the union of these two strips. If a square had $\delta_k>b$, its horizontal arc would extend outside the horizontal arc of $j$ and its vertical arc outside the vertical arc of $i$. Choosing the two cuts there gives a contradiction. Thus $\delta_k\le b$ for all $k$, and

```math
 2b=E=\sum_k\delta_k^2\le b\sum_k\delta_k\lt2b.
```

This proves the planar inequality.

## Passing to higher dimensions

Let $U$ be the union of the nonintegral cubes, of positive volume. For $d>2$ and each coordinate pair, let $P$ be projection onto the other $d-2$ coordinates. Almost every parallel two-dimensional section indexed by $P U$ tiles an integer-sided rectangle with at least one nonintegral square. Integrating the planar inequality gives

```math
 2\,\mathrm{vol}_{d-2}(P U)\le\sum_i\delta_i s_i^{d-2}.
```

At least one such projection has measure at least $\mathrm{vol}_d(U)^{(d-2)/d}$. Here is a proof for the finite box unions we use. Partition each axis at all tile boundaries. Pick a uniform point in $U$ and let $Z_j$ be its elementary interval on axis $j$, of length $L_j$. For each coordinate set $S$ write $U_S$ for the projection and $H$ for discrete entropy in natural units. The nonnegativity of relative entropy against the projected cell volumes normalized by the volume of $U_S$ gives

```math
 H(Z_S)+\sum_{j\in S}\mathbb E\log L_j\le\log\mathrm{vol}(U_S).
```

At the full set there is equality. In the entropy chain rule in coordinate order, each retained coordinate is conditioned only on earlier retained coordinates. Its conditional entropy is at least that with all earlier coordinates given. Summing over the sets of size $d-2$, each coordinate occurs $\binom{d-1}{2}$ times. Dividing by $\binom d2$ gives the asserted lower bound for the largest projection.

For this projection, Hölder's inequality gives

```math
 2\,\mathrm{vol}_d(U)^{(d-2)/d}
 \le\sum_i\delta_i s_i^{d-2}
 \le\left(\sum_i\delta_i^{d/2}\right)^{2/d}\mathrm{vol}_d(U)^{(d-2)/d},
```

where we sum only over nonintegral cubes. Cancellation proves the theorem.

## Opposite residues in the Erdős problem

Suppose an integer-side dissection has outer side divisible by an odd prime $p$ and at least one tile side prime to $p$. For $1\le a\lt p$ scale all lengths by $a/p$. Writing $D_p(x)$ for distance to $p\mathbb Z$ gives

```math
 \sum_i D_p(a s_i)^{d/2}\ge(2p)^{d/2}.
```

In particular, if the nonzero side residues are contained in $r,-r$, choose $ar\equiv1\pmod p$. There are at least $(2p)^{d/2}$ tiles of side prime to $p$, however the two signs are mixed. The [one-dimensional section method](https://github.com/1337isnot1337/solved-conjectures/blob/51dd1b15cf6e1827e200350e6839e5f25ee995e6/research/erdos-769-cube-dissection/slice-obstruction.md) gives $p^d$ for just one residue, but two opposite signs can already cancel on a two-tile line.

More generally, suppose the nonzero residues occupy $h$ pairs up to sign. Let $k=\lfloor(p-1)^{1/h}\rfloor$. Represent each pair by one residue. The $p$ vectors of their simultaneous multiples modulo $p$, divided by $p$, lie in $[0,1)^h$. Two lie in the same one of $k^h\le p-1$ equal subboxes. The positive difference $a$ of their multipliers gives $D_p(a s_i)\lt p/k$ on every nonzero residue. The number of such tiles therefore exceeds $(2k)^{d/2}$.

These are necessary conditions at the chosen scale. For $d=p-1$ they leave [Erdős’s prime-condition question](https://users.renyi.hu/~p_erdos/1974-27.pdf) open. The [finite replay](check_nearest_integer.py) checks small integral boards by enumeration. The proof above uses no search.
