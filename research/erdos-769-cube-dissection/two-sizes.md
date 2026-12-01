# Exact tile counts with two side lengths

Let $p=d+1$ be an odd prime. Among all homothetic dissections in dimension $d$ using at most two distinct side lengths, the **least tile count incongruent to one modulo $p$** is

```math
 H=p^d-(p-1)^d+1.
```

The same minimum holds if arbitrary finite nesting of such dissections is allowed. In particular $H>d^d+1$. Any tiling with exactly $d^d+1$ pieces would have to use a dissection that goes beyond nested two-size tilings. Producing such a tiling would still leave the other counts above the proposed cutoff to check.

## Classifying both multiplicities

Rescale the two side lengths to coprime positive integers $a,b$ using Dehn's rationality theorem. The parent side $L$ and all tile corner coordinates are integers in this normalization. Indeed a generic coordinate line passing through the interior of a tile writes its lower coordinate as a sum of earlier integer widths, and writes $L$ as the total of all widths. For a cubical parent in dimension at least two, at least one of $a,b$ divides $L$. This follows from the Bower–Michael two-brick theorem. Directly, if neither divides $L$, color the unit cells by the product of a primitive $`a`$th-root character in the first coordinate and a primitive $`b`$th-root character in the second. The sum over each tile vanishes and the sum over the parent does not. [Bower–Michael](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v11i1n7)

Choose the names so that $a\mid L$ and put $m=L/a$. The exact possible pairs of multiplicities are

```math
 (N_a,N_b)=(m^d-t b^d,\ t a^d),
 \qquad 0\le t\le \lfloor m/b\rfloor^d,\qquad t\in\mathbb Z.
```

For sufficiency, start with the $a$-grid. It contains $\lfloor m/b\rfloor^d$ disjoint blocks of side $ab$. Replace any $t$ of them by their $b$-grids. This also handles $b=1$.

For necessity, work on the finite group $G=(\mathbb Z/b\mathbb Z)^d$. Record the multiplicity of every lower corner of an $a$-tile by its residue vector, obtaining a function $F$ on $G$. Define $F_0$ in the same way for the full $a$-grid. Let $K$ count the unit cells of one $a$-cube by their residue vectors. Counting all cells of the parent gives the pointwise identity

```math
 K*(F_0-F)=N_b\,{\bf1}.
```

Each $b$-cube covers every residue vector once. Convolution by $K$ is invertible over the complex numbers. At a character it has eigenvalue equal to the product of the one-dimensional sums $1+z+\cdots+z^{a-1}$, with $z^b=1$. The sum is $a$ at $z=1$ and nonzero elsewhere since $a,b$ are coprime. Therefore $F_0-F$ is constant with value $t=N_b/a^d$. This is an integer. The smallest value of $F_0$ is $\lfloor m/b\rfloor^d$: grid lower coordinates are $0,a,\ldots,(m-1)a$, which make complete residue cycles followed by a possible partial cycle. Nonnegativity of $F$ gives the upper bound on $t$. Volume then gives $N_a$. For $b=1$ the same argument uses the one-element group.

## The first exceptional count

A one-size tiling has count $m^d$. If this fails to be one modulo $p$, Fermat's theorem gives $p\mid m$, so the count is at least $p^d\ge H$. Now consider a tiling using both sizes. Put $j=\lfloor m/b\rfloor$ and $s=m-jb$. Since $N_b>0$, we have $j\ge1$. Its count is

```math
 k=m^d+t(a^d-b^d).
```

If $s=0$, both uniform endpoint counts $m^d$ and $(ja)^d$ are available. The tiling splits, in counts, into $j^d$ blocks, each contributing either $a^d$ or $b^d$. If any chosen block size is divisible by $p$ its contribution is at least $p^d$. Otherwise every block contributes one modulo $p$; an exception requires $p\mid j$, again giving at least $p^d$ pieces. This block argument covers all divisibilities and both size orderings.

Suppose $s>0$. If $m<p$ then $b\le m<p$. If also $p\nmid a$, the formula gives $k\equiv1\pmod p$. If $p\mid a$, one used block already contributes $N_b\ge a^d\ge p^d$. Thus an exception with fewer than $p^d$ pieces must have $m\ge p$. Since $t\le j^d$ and $t a^d\ge1$,

```math
 k\ge m^d-(jb)^d+1\ge m^d-(m-1)^d+1\ge H.
```

The increasing first difference of the function $m\mapsto m^d$ gives the last inequality. In the opposite direction, take a cube of side $p$, place a cube of side $p-1$ in a corner, and fill the remainder with unit cubes. The count equals $H$ and is zero modulo $p$. Finally, when a tile is dissected locally into $u$ pieces the global count increases by $u-1$. Below $H$, every local count in a nested two-size construction is also below $H$ and hence congruent to one. Nesting cannot lower the first exceptional count.

## Scope

The two-size restriction is structural. Prather exhibits a four-dimensional dissection with sides $1,2,3$ and 320 tiles, already below $H=370$ for $p=5$. Its count still exceeds $4^4$. Frankl, Meir and Pach show that three sizes suffice for all sufficiently large counts at fixed dimension. These results make the third side a genuine issue for a proof about arbitrary tilings. [Prather, equation (3)](https://arxiv.org/abs/1910.06206) · [Frankl–Meir–Pach](https://math.nyu.edu/~pach/publications/cubes111115.pdf)
