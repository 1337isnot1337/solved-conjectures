# A spanning tree with a sharp spectral bound

**A partial resolution of [real GTZ, #1555](https://github.com/1337isnot1337/solved-conjectures/issues/1555).** The weighted selection conjecture holds for the cut and cycle spaces of every finite graph, with arbitrary nonzero coordinate rescalings. The proof uses a periodic potential on the space of real circulations. No independence assumptions on small sets of edges are needed.

## The tree theorem

Let $`G=(V,E)`$ be a connected loopless multigraph with $`n\ge2`$ vertices and $m$ edges. Assign positive conductances $w_e$ and nonnegative numbers $t_e$ with $`\sum_e t_e\le1`$. There is a spanning tree $T$ such that

```math
L_T(w)\succeq L_G(tw).
```

In other words, the **same** tree works for every real function $x$ on the vertices in

```math
\sum_{e=uv\in T} w_e(x_u-x_v)^2
\ge \sum_{e=uv\in E} t_e w_e(x_u-x_v)^2.
```

If the total mass is strictly less than one, we can have strict inequality on all nonconstant functions. In particular some tree with the inherited edge weights satisfies $`L_G(w)\preceq m L_T(w)`$. The factor $m$ is best possible even on simple unweighted graphs.

## A periodic selection lemma

Let $`W\subseteq\mathbb R^m`$ be a linear space spanned by integer vectors and let $`0\lt t_i\lt1`$. Choose phases $`\theta_i`$ modulo one. For $`x\in W`$ write

```math
I(x)=\{i:\mathop{\mathrm{dist}}(x_i-\theta_i,\mathbb Z)\le t_i/2\}.
```

Suppose that at every $x$ the coordinate functionals in $`I(x)`$ are linearly independent on $W$. Then for any $`c_i\gt0`$ there is a coordinate basis $I$ on $W$ such that

```math
\sum_{i\in I} c_i f_i^2\ge\sum_i t_i c_i f_i^2
\qquad(f\in W).
```

To prove this, choose a continuously differentiable one-periodic function $`F_i`$ with piecewise constant second derivative, given away from the endpoints by

```math
F_i''(s)=\mathbf 1_{\{\mathop{\mathrm{dist}}(s-\theta_i,\mathbb Z)\lt t_i/2\}}-t_i.
```

Indeed the right side has mean zero. Integrate it once, subtract the mean of the periodic primitive, then integrate again. Since $W$ has an integral basis over the reals, the function $`F(x)=\sum_i c_i F_i(x_i)`$ attains a global minimum on $W$. One may restrict to the compact parallelepiped spanned by such a basis, using periodicity.

At a minimum $x$, fix $`f\in W`$. For small enough $`h\gt0`$,

```math
0\le F(x+hf)+F(x-hf)-2F(x)
\le h^2\sum_i c_i\big(\mathbf 1_{\{i\in I(x)\}}-t_i\big)f_i^2.
```

For a coordinate outside the closed interval the curvature stays at $`-t_i`$ on the whole small segment. For a coordinate in the closed interval the curvature is at most $`1-t_i`$ on both sides, even at an endpoint. Equivalently, subtracting the quadratic with that upper curvature leaves a concave function there. This explains both the upper estimate and the use of **closed** intervals in the independence hypothesis.

The estimate proves the desired bound with $`I=I(x)`$. Its coordinates separate points of $W$ since $`t_i c_i\gt0`$, and by hypothesis they are independent. ∎

## Placing the intervals on a graph

Orient the edges arbitrarily and write $B$ for the signed vertex-edge incidence matrix. The circulation space $`W=\ker B`$ has dimension $`m-n+1`$ and is spanned by integral fundamental cycles of a spanning tree.

First take all $`t_e\gt0`$ of total mass $`s\lt1`$. At each vertex $v$ put

```math
p_v=\frac{1-s}{n}+\frac12\sum_{e\ni v}t_e.
```

These charges sum to one. Choose a root $o$ and a real flow $`\theta`$ satisfying $`B\theta=p-e_o`$, where $e_o$ is the root coordinate vector. This is possible because the right side sums to zero, for instance by routing along any spanning tree.

For every nonempty proper vertex set $U$, both $`p(U)`$ and $`1-p(U)`$ strictly exceed $`\frac12\sum_{e\in\delta(U)}t_e`$. Indeed the charge of each side includes half the mass of the cut plus a positive contribution from the first term defining $p_v$.

If a circulation $x$ has $`\delta(U)\subseteq I(x)`$, then on the cut we may write each $`x_e-\theta_e`$ as an integer plus an error of absolute value at most $`t_e/2`$. Summing the coordinates of $`B(x-\theta)`$ over $U$ gives

```math
\mathop{\mathrm{dist}}(p(U),\mathbb Z)
\le\frac12\sum_{e\in\delta(U)}t_e,
```

a contradiction. Thus deleting $`I(x)`$ leaves the graph connected. This gives the independence required in the lemma. Indeed one can prescribe the values on these edges arbitrarily and cancel the resulting divergence by a flow in the connected complement.

The lemma now yields a set $I$ of $`m-n+1`$ edges whose complement $T$ is a spanning tree, with

```math
\sum_{e\in I}(1-t_e)c_e f_e^2
\ge \sum_{e\in T}t_e c_e f_e^2
\qquad(f\in\ker B).
```

This is the cographic selection.

## Passing to the cut space

In the order $`(I,T)`$ write circulations as $`(z,Az)`$. The cut space $`\mathop{\mathrm{im}} B^T=(\ker B)^\perp`$ then consists of $`(-A^T y,y)`$. Put

```math
D_I=\mathop{\mathrm{diag}}_{e\in I}((1-t_e)c_e),
\qquad D_T=\mathop{\mathrm{diag}}_{e\in T}(t_e c_e).
```

The cographic inequality says that $`D_T^{1/2} A D_I^{-1/2}`$ is a contraction. The transpose is a contraction as well, so $`A D_I^{-1}A^T\preceq D_T^{-1}`$. Choosing

```math
c_e=\frac{1}{t_e(1-t_e)w_e}
```

gives $`\sum_{e\in I}t_e w_e (A^Ty)_e^2\le\sum_{e\in T}(1-t_e)w_e y_e^2`$. This proves the tree theorem for the positive masses of total less than one.

For arbitrary allowed $t$, approximate it by positive masses of total less than one. For the tree inequality keep $w$ fixed, and for the circulation inequality keep $c$ fixed. In either application there is a constant choice along a subsequence since the set of trees is finite. Both inequalities pass to the limit. When the total mass is less than one, increasing every mass slightly before applying the result gives strictness on nonzero vectors of the corresponding space. The case of a tree itself has zero-dimensional circulation space and is included.

These two statements are exactly weighted GTZ selection on the indicated spaces after rescaling coordinates by $`\sqrt{w_e}`$ or $`\sqrt{c_e}`$. Signs of rescalings do not affect the squares. With equal masses $`1/m`$ and an orthonormal column basis of the rescaled space, the selected square row block has least singular value at least $`1/\sqrt m`$ in positive rank. Disconnected graphs can be handled componentwise, and loop coordinates, if present, vanish on the cut space and are free summands on the circulation side.

## Tree preconditioning

For two connected graphs on the same vertices let $`\kappa_f(L_G,L_T)`$ be the ratio of the maximum to the minimum of $`x^TL_Gx/(x^TL_Tx)`$ over nonconstant $x$.

**Inherited weights.** We obtain $`L_T(w)\preceq L_G(w)\preceq mL_T(w)`$, so $`\kappa_f\le m`$. For a cycle of length $`m\ge3`$, deleting any edge gives a path. A function increasing by one at each path step gives quotient $m$, and a nonconstant function equal at the two path endpoints gives quotient one. Thus the factor is sharp for both the matrix inequality and the condition number.

Even on simple weighted graphs with $m$ quadratic in $n$, the bound can be approached. Take two disjoint paths on $k$ vertices each, give their edges weight $`k^4`$, put in all $`k^2`$ unit edges between the paths, and attach a leaf by a unit edge. Then $`m=k^2+2k-1`$. The leaf cut gives minimum quotient one for every tree. If both paths are wholly in the tree there is only one edge between them, so separating the paths with the leaf on its neighbor's side gives quotient $`k^2`$. Otherwise delete the tree's cross edges. Some omitted path edge joins different remaining components. The cut of one of these components crosses at most $`k^2`$ tree edges, all of unit weight, and crosses the omitted heavy edge in the graph. The quotient is again at least $`k^2`$.

**Reweighting allowed.** Every connected weighted graph has a spanning tree on its support with new positive edge weights and

```math
\kappa_f(L_G,L_T)\lt 34(n-1).
```

Apply [Batson, Spielman and Srivastava, Theorem 1.1 and its construction](https://arxiv.org/pdf/0808.0163#page=2) with $`d=6`$. This gives a reweighted subgraph $H$ on at most $`6(n-1)`$ edges with

```math
L_G\preceq L_H\preceq\frac{7+2\sqrt6}{7-2\sqrt6}L_G.
```

It is connected. Take a tree in $H$ by the tree theorem with uniform masses. Thus $`L_T\preceq L_H\preceq6(n-1)L_T`$, and the product of the two factors is strictly below $`34(n-1)`$.

The linear order cannot be improved. For the unweighted $n$-cycle write $`k=n-1`$ and let $`d_1,\ldots,d_k`$ be arbitrary positive tree weights on the remaining path. Use the $k$ successive path differences as coordinates. The graph form is $`\sum_i z_i^2+(\sum_i z_i)^2`$ and the tree form is $`\sum_i d_i z_i^2`$. Taking $z$ all ones gives quotient $`nk/\sum_i d_i`$. Taking $`z=e_i-e_j`$ at the two largest weights gives quotient at most $`k/\sum_i d_i`$. Hence the condition number is at least $n$.

## Sources and boundaries

The [Goreinov–Tyrtyshnikov–Zamarashkin question, equation (2.6)](https://doi.org/10.1016/S0024-3795(96)00301-1) is about general real subspaces. [Nesterenko](https://arxiv.org/abs/2511.02387) constructs extremal examples and gives a weighting criterion on series–parallel graphs. The result here proves the bound on all graphic and cographic representations and does not classify all equality cases. The periodic argument requires a way of placing the phases. No such placement for arbitrary subspaces is assumed or proved.

[Spielman's ICM 2010 Problem 4, p. 2715](https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM2010.4/ICM2010.4.pdf#page=549) asks for a linear-in-vertices condition bound. The surrounding discussion on pp. 2712–2714 uses inherited weights. The negative answer under that convention is already implied by [Ostrovskii's congestion bound, Theorem 2](https://doi.org/10.1016/j.disc.2004.02.009), also stated [here in Section 2](https://facpub.stjohns.edu/ostrovsm/Bipartite.pdf#page=3). Indeed add one pendant edge to an unweighted example with spanning tree congestion of order $`n^{3/2}`$. Every tree contains that edge, so the minimum quotient is one. A fundamental cut of the remaining tree crossing order $`n^{3/2}`$ graph edges witnesses the large quotient. The inherited-weight question is therefore excluded as a discovery. The positive linear bound above allows a change of weights on the tree support.

The proofs use existence of a minimum and give no running time for finding it. They do not bound total stretch by $m$. The argument is written, with author checks and no independent review or Lean verification.
