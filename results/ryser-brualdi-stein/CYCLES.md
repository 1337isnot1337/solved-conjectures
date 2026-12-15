# Hamiltonian lifts in prime-power blocks

Suppose the cubic graph of the [base 2-plex](README.md) has a Hamiltonian cycle $C$. Write $V$ for the common fiber space, with $q=p^d$ elements. We strengthen the [affine transfer](TRANSFER.md).

**Theorem.** If $q$ is odd and $q\ge5$, or $p=2$ and $d\ge4$, the selected blocks partition into $q$ connected 2-plexes **each with a Hamiltonian cycle projecting onto $C$**. The maps defining the affine blocks may vary independently. There is no hypothesis on the size of the base square other than having the indicated 2-plex.

The binary and restricted ternary constructions are in [the preceding proof](TRANSFER.md#preserving-a-hamiltonian-cycle). We make no Hamiltonian assertion here for completely arbitrary blocks of sizes three, four or eight.

## One nonlinear passage

Use the local coordinates $X+Y+Z=0$ of the transfer proof at each vertex of $C$, with $X$ incoming and $Y$ outgoing. At a distinguished vertex use

```math
Y=B F(X)+b,
```

where $B$ is an invertible linear map and $F$ a single cycle on all of $V$. We require $x\mapsto x+BF(x)$ to be bijective. Thus all three coordinate maps give bijections, so we select a block transversal.

At all other vertices use the linear slopes and offsets of the transfer proof. Prescribe the product of the linear parts from the distinguished $Y$ back to its $X$ to be $B^{-1}$. This is possible. The number of other vertices is at least three. For odd $q\ge5$ two allowed slopes suffice for an arbitrary product, as proved there. For $p=2$ and $d\ge4$, three suffice by the [argument below](#three-linear-factors). Fixed changes of coordinate are absorbed by conjugation of the allowed set.

The return is now $F(X)$ plus a constant vector. That vector has the form

```math
k+\sum_{v\in C} L_v b_v
```

with all $L_v$ invertible, since no nonlinear passage follows any offset on this cut of the cycle. We can make the constant zero in $q$ simultaneous choices. First solve for one set of offsets $b_v^0$. Pair up the even number of vertices and, for a common $h\in V$, add $L_v^{-1}h$ to one offset in each pair and $-L_w^{-1}h$ to the other. Each offset ranges over the whole space. At each block, for each incoming index, the $q$ choices use distinct outgoing indices. They therefore partition the block. The return on each choice is the same single cycle $F$, so every lift of $C$ obtained this way visits all vertices.

## Single cycles with a prescribed sum property

In odd characteristic identify $V$ with the base-$`p`$ digits of the integers modulo $q$, least significant first. Take $B=I$ and let $F$ increment the integer by one. Its $i$-th digit is the old digit plus a function of the earlier digits, modulo $p$. The sum $x+F(x)$ is triangular with diagonal coefficients two, hence invertible.

In characteristic two we construct $B,F$ with the additional property that $I+B$ is invertible. The four starting dimensions $4,5,6,7$ have explicit cycles in the function `binary_cycles` of [the checker](check.py). Each list gives one complete orbit of $F$, wrapping back to zero. The integer encoding is by binary digits with addition by bitwise XOR. For dimensions in this order put $P=19,37,67,131$ respectively. Define $B$ by shifting left one bit and adding $P$ by XOR exactly when the high input bit was one. This is linear. For each list $x_0,\ldots,x_{q-1}$ the finite identities to check are that

```math
x_i,\qquad Bx_i,\qquad x_i+Bx_i,\qquad x_i+Bx_{i+1}
```

each run through all $q$ values. The checker performs these comparisons directly. These small witnesses suffice without any search assumption.

For two such pairs on spaces $U,W$, take the block diagonal $B=B_U\oplus B_W$. Advance $u$ by $F_U$ at every step and advance $w$ by $F_W$ just when $u=0$. This permutation on $U\times W$ is a single cycle because one trip around $U$ advances $w$ exactly once. In the sum map the first coordinate determines $u$. The second is then inverted using either $I+B_W$ or $w\mapsto w+B_W F_W(w)$. The additional linear property is preserved. Every integer at least eight is four plus an integer at least four, proving the claim in all the indicated dimensions.

## Three linear factors

Let $H=\mathrm{GL}(d,2)$ with $d\ge4$ and let $S$ consist of matrices $T$ for which $I+T$ is invertible. Its density $\delta$ is at least $2/7$ by the [fixed-vector count](TRANSFER.md#products-of-allowed-matrices). We show $S^3=H$.

On real functions on $H$, with the uniform inner product, let

```math
(Kf)(x)=\frac1{|H|}\sum_{s\in S} f(xs).
```

This is self-adjoint by inverse closure, and commutes with both left and right translations by conjugacy invariance. The constant eigenvalue is $\delta$. On the mean-zero subspace every eigenvalue has multiplicity at least $r^2$, where $r=2^{d-1}-1$.

To see this, take a nonzero eigenspace there. Use the elementary abelian subgroup $U$ of matrices with ones on the diagonal and arbitrary entries only in the rest of the first row. Its conjugates generate $H$, since they contain the elementary row additions. The block diagonal copy of $`\mathrm{GL}(d-1,2)`$ normalizes $U$ and acts transitively on its $r$ nontrivial real characters. The commuting involutions of the left action of $U$ diagonalize simultaneously. Some nontrivial character occurs, since invariance of the whole space pointwise under $U$ would imply invariance under all its conjugates, leaving only constant functions. The corresponding character subspace is stable under all right translations. The same reasoning on the right gives a simultaneous pair of nontrivial characters. Acting on the two sides independently gives all $r^2$ pairs with mutually orthogonal subspaces.

The sum of all squared eigenvalues is $\delta$ by the entries of the matrix. Hence the norm on mean-zero functions is at most $`\sqrt{\delta(1-\delta)}/r`$. For any $g\in H$ take $A=S$ and $D=gS$. The inner product of the two indicators with $K$ between them is at least

```math
\delta^3-\frac{(\delta(1-\delta))^{3/2}}r\gt0
```

by subtracting their means and using $`r\ge7>(5/2)^{3/2}`$. Thus some product of two elements of $S$ lies in $gS$, proving the claim.

[Bors and Wang](https://www.sciencedirect.com/science/article/pii/S0097316522001315) study the groups generated by complete mappings. Here the construction needs a single cycle after a specified linear correction, a bounded number of other passages, and a partition using all offsets.
