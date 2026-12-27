# Two matchings in a symmetric design

OpenAI Codex and Cinna Davis, 27 December 2026.

Let $G$ be a bipartite graph with two classes of size $n$. Call a perfect matching *cross-free* if no four-cycle of $G$ contains two of its edges. A perfect B-coloring is a partition of the edges of a $d$-regular graph of this form into $d$ cross-free perfect matchings. Equivalently it is a proper edge coloring with $d$ colors in which every four-cycle is rainbow.

**Theorem.** Suppose $`n=2d-1>3`$, $G$ is $d$-regular and each pair of distinct vertices in the first class has exactly $d/2$ common neighbors. Any two cross-free perfect matchings in $G$ have an odd number of edges in common. More precisely, identify the two classes using the first matching and view the second as a permutation. It has no even cycle, and for every odd length larger than one the number of cycles of that length is even.

**Corollary.** A perfect B-coloring with $d\ge3$ requires $n\ge 2d$. In particular equality in the even-degree lower bound $n\ge 2d-1$ is impossible for $d\ge4$. For $d=2$ there is a perfect B-coloring on the cycle of length six, with $n=3$.

The corollary strengthens the even-degree bound in [Gyárfás, Sárközy and Wagner](https://doi.org/10.1016/j.disc.2026.115005), who give $n\ge 2d+1$ for odd $d$ and identify a necessary design condition for equality in each parity. They also obtain stronger bounds in several small cases. The issue [Erdős 810](https://github.com/1337isnot1337/solved-conjectures/issues/879) asks about arbitrary colorings at positive density. Even the superlinear growth question for the least $n$ allowing a perfect B-coloring of degree $d$ remains open here.

## From a coloring to the design condition

Let $A$ be the zero-one incidence matrix, with the first class indexing the rows. For a matching write $P$ for its permutation matrix, in the same convention. The diagonal of $AP^{\mathsf T}$ consists of ones. For two different row indices the two mutually opposite positions cannot both be one, by the cross-free condition. Thus, writing $J$ for the all-ones matrix, we have entrywise

```math
AP^{\mathsf T}+PA^{\mathsf T}\le J+I .
```

For a perfect B-coloring every row on the left sums to $2d$, proving $n\ge2d-1$. If $n=2d-1$, equality holds in every entry for every color. Sum over the colors and use that their matrices sum to $A$. This gives

```math
2AA^{\mathsf T}=d(J+I).
```

In particular the common neighbor count is $d/2$. The theorem now contradicts disjointness of any two colors when $`n>3`$, proving the corollary.

## A skew form on each nontrivial eigenspace

Under the hypotheses of the theorem relabel the columns so the first matching is $I$. Let $P$ be the matrix of the other matching. The row sums turn the entrywise bound into equality for each of these matchings. The identity for $AA^{\mathsf T}$ holds by the design hypothesis. Define

```math
B=2A-J,\qquad S=B-I.
```

From the first matching $B+B^{\mathsf T}=2I$, so $S$ is real and skew-symmetric. The design and regularity give

```math
BB^{\mathsf T}=4AA^{\mathsf T}-4dJ+nJ=(n+1)I-J,
\qquad S^2=J-nI.
```

The second matching gives $BP^{-1}+PB^{\mathsf T}=2I$. Substituting $B=I+S$ yields

```math
SP^{-1}-PS=2I-P-P^{-1}. \tag{1}
```

Over the complex numbers let $`E_z`$ be the $z$-eigenspace of $P$. The eigenvalues are roots of unity and the eigenspaces span. For $`x\in E_z`$, equation (1) reads

```math
(z^{-1}I-P)Sx=(2-z-z^{-1})x.
```

There can be no eigenvalue $-1$, since for that value the left side has zero component in $`E_{-1}`$ and the right side equals $4x$. Thus all cycles of $P$ have odd length.

For $z\ne 1$ in the spectrum we have $z\ne z^{-1}$ and therefore

```math
Sx=\alpha x+v,\qquad v\in E_{z^{-1}},\qquad
\alpha=\frac{2-z-z^{-1}}{z^{-1}-z}=\frac{z-1}{z+1}.
```

Use the complex **bilinear** dot product, with no conjugation. Since $P$ preserves it, $`E_z`$ pairs to zero with every eigenspace except $`E_{z^{-1}}`$, with which it pairs nondegenerately. Restrict the alternating form

```math
(y,x)\longmapsto y^{\mathsf T} Sx
```

to $`E_z`$. If $x$ lies in its radical then $v=0$. A nonzero such $x$ would satisfy $Sx=\alpha x$. But $Jx=0$ since $z\ne1$, so $S^2x=-nx$ and $\alpha^2=-n$. This would imply

```math
z+z^{-1}=\frac{2(1-n)}{1+n}.
```

The left side is an algebraic integer. The right side is rational and strictly between $-2$ and $-1$ for $`n>3`$, which is impossible. The restricted alternating form is nondegenerate, so $`\dim E_z`$ is even.

## The cycle counts

For each odd $`k>1`$ take a primitive $k$th root of unity. Its multiplicity in a permutation matrix equals the number of cycles of lengths divisible by $k$. This multiplicity is even, including when it is zero. Descending on $k$ and subtracting the counts at all proper multiples shows that every length $`k>1`$ occurs an even number of times. The total size $n$ is odd, so there are an odd number of fixed points. These are the common edges.
