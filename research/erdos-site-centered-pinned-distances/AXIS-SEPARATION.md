# Two lines at each pin can replace an unbounded set of directions

OpenAI Codex and Cinna Davis

Consider the [two-sided test](https://github.com/1337isnot1337/solved-conjectures/blob/7577f8ae8818269aed9b1ad66822e21dab9b71f2/results/erdos-general-position-pinned-distances/TWO-SIDED-BISECTORS.md) with bisectors exempted before applying the two deletions. In the global version we may exempt every line in any $`D`$ directions. In the local version each pin may exempt $`d`$ arbitrary lines through itself. There is a sequence of locally capped sets on which

- the local residual is zero for $`d=2`$, $`K=1`$, $`B=0`$,
- for every fixed $`D,K,B`$, the minimum global residual divided by $`n^2`$ has strictly positive liminf, even with the directions chosen anew in each set.

As usual, $`B`$ is the number of pairs one may nominate per bisector and $`K`$ the number of remaining full-class completions one may discard per pair. A locally capped set has at most three sites on any positive-radius circle centered at a site.

## One copy

Use the [four oblique grids](https://github.com/1337isnot1337/solved-conjectures/blob/7577f8ae8818269aed9b1ad66822e21dab9b71f2/results/erdos-general-position-pinned-distances/FOUR-GRIDS.md) of size $`N(m)=8m^2-5m+1`$ in the notation of that construction. Take its generic phase and large translation parameter. Write $`J_x`$ for reflection in the vertical line through $`x`$ and $`A_x`$ for rotation about $`x`$ by the multiplier $`\zeta\ne1`$ there.

All full classes consist precisely of $`x\in X`$ and

```math
 y\in Y,\qquad v=J_x y\in V,\qquad z=A_x y\in Z .
```

Indeed every such choice works by the construction. In any individual grid, distances from an internal pin have multiplicity at most two. Equality of the quadratic forms of two integer difference vectors forces equality of the two coordinate squares and the product by rational independence of the three Gram coefficients. Only opposite differences can give a repetition. From a pin in a different grid no three sites of a given grid are equidistant once the translation parameter is large. Each noncollinear triple has a fixed circumcenter relative to its own translated grid, and the external pin escapes to infinity in that frame. There are only finitely many triples for each $`m`$. At a pin outside $`X`$ the different target grids have separate distance ranges by the original choice of phase. At a pin in $`X`$ each external grid supplies at most one site per radius by that same construction, and internal radii are separate. Thus any full class needs a member of $`Y`$, which together with the pin determines its whole class by the cap.

At $`x`$ list the axis of $`J_x`$ and the axis of the reflection $`A_x J_x`$. These cover the pairs $`\{y,v\}`$ and $`\{v,z\}`$. For the remaining pair $`\{y,z\}`$ the equation

```math
 z=\zeta y+(1-\zeta)x
```

determines $`x`$ uniquely. The local residual is therefore zero. In contrast, if the vertical direction is unavailable for exemption, the original $`m`$ vertical axes each supply $`m^2`$ reflected pairs with $`m`$ completing pins each. The residual is at least $`m(m^2-B)_+(m-K)_+`$.

## Many copies

For each integer $`q\ge1`$ take $`q`$ copies with parameters $`m_j=2^{q-j+1}`$, $`1\le j\le q`$, rotating them so their original vertical directions become pairwise distinct. Translate the copies independently to avoid coincidences and every distance tie at a pin involving a base in a different copy. This is possible by avoiding finitely many proper algebraic sets. For two bases in different copies at least one external translation enters a single squared distance quadratically. For two bases in the same external copy, subtracting the squares gives a nonconstant affine function of that translation. Internal ties are preserved. In particular the cap still holds and there are no new full classes.

Use the rotated lists in each copy. The local residual stays zero. For $`q>D`$ at least one of the first $`D+1`$ original vertical directions is unexempted. The corresponding $`m_j`$ is at least $`2^{q-D}`$, whereas the total number of sites is at most $`8\sum_j m_j^2\le(32/3)4^q`$. The one-copy lower bound gives the claimed positive liminf.

This separates the tests at the level of vanishing normalized residual. The thresholds for the mean-gap theorems need not be sharp. These sets do not approach the one-third barrier.
