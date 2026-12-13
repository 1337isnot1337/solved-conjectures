# The integral image of the triangles in both eigenspaces

[Issue #1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352) · [Incidence rank](README.md) · [Sources](SOURCES.md)

Assume a graph with parameters $`(99,14,1,2)`$. Write $`B`$ for its point-by-triangle incidence matrix and $`A`$ for its adjacency matrix. Let $`P_-,P_+`$ be the orthogonal projectors for the eigenvalues $`-4,3`$, respectively.

```math
7P_-=3I-A+J/9,\qquad 7P_+=4I+A-2J/11.
```

Write $`Y_\pm=\sqrt7 P_\pm`$, $`Y=(Y_-,Y_+)`$ and introduce the lattices

```math
U_\pm=Y_\pm\mathbb Z^{99},\quad
\Lambda_\pm=Y_\pm B\mathbb Z^{231},\quad
D=Y\mathbb Z^{99},\quad D_B=YB\mathbb Z^{231}.
```

Here $`\Lambda_-`$ is [Rannou's triangle lattice, Section 5.1](https://doi.org/10.83249/drp3-ga44). Put $`\ell_p=\dim_{\mathbb F_p}\ker B^\mathsf T`$, and let $`r`$ be the rank of $`3I-A`$ on $`\mathbb F_7^{99}/\langle\mathbf1\rangle`$. All norms below are squared norms.

## 1. Exact quotients

**Proposition.** There are group isomorphisms

```math
\begin{aligned}
U_-/\Lambda_-&\simeq\mathbb F_3^{\ell_3},
 \\ U_+/\Lambda_+&\simeq\mathbb F_2^{\ell_2}\oplus\mathbb F_5^{\ell_5},
 \\ (\Lambda_-\oplus\Lambda_+)/D_B&\simeq (U_-\oplus U_+)/D\simeq\mathbb F_7^r.
\end{aligned}
```

In particular the obstruction to matching the two projections of integer combinations of triangles is exactly the same group at seven as for unrestricted integer combinations of vertices. There is no further joint index at three or eleven. Individual norm, sum and membership constraints still matter.

**Proof.** Put $`Q=\mathbb Z^{99}`$ and $`H=Q/B\mathbb Z^{231}`$. Since $`G=BB^\mathsf T=7I+A`$ satisfies $`G^2-13G+30I=2J`$, in $`H`$ every coordinate vector satisfies $`30[e_i]=2[\mathbf1]`$. Adding on a triangle gives $`6[\mathbf1]=0`$. Summing the columns of $`B`$ gives $`7[\mathbf1]=0`$. Thus $`[\mathbf1]=0`$ and $`30H=0`$. The elementary group at each of 2, 3 and 5 has dimension $`\ell_p`$ by reduction of the presentation modulo $`p`$.

The two quotients on the first two lines are images of $`H`$, killed by 3 and 10 respectively since $`Y_-G=3Y_-`$ and $`Y_+G=10Y_+`$. If $`Y_-x=0`$ for $`x\in Q`$, then $`(G-10I)x`$ is an integer constant vector, so $`10[x]=0`$. Therefore the kernel of the map from $`H`$ to $`U_-/\Lambda_-`$ is exactly the part killed by 10. The analogous calculation with $`Y_+x=0`$ uses $`G-3I`$ and gives the part killed by 3. In particular the simultaneous map onto the direct sum of the two quotients is an isomorphism. It follows that

```math
D\cap(\Lambda_-\oplus\Lambda_+)=D_B,\qquad
D+(\Lambda_-\oplus\Lambda_+)=U_-\oplus U_+.
```

To compute the remaining quotient, reduce $`Q`$ by $`\mathbb Z\mathbf1`$, obtaining a free group $`Q_0`$. A pair $`(Y_-x,Y_+y)`$ lies in $`D`$ precisely when $`P_-x+P_+y`$ is integral modulo a real constant. Its class modulo constants equals

```math
y+(3I-A)(x-y)/7.
```

Thus the obstruction is the image of $`(3I-A)(x-y)`$ modulo $`7Q_0`$. It is independent of representatives by the same formula. The image is the full rank-$`r`$ space stated above.

## 2. Charges and the index in the even lattice

Write $`s(x)=\sum_i x_i`$. Define

```math
a(Y_-x)=s(x)\bmod9,\qquad b(Y_+x)=s(x)\bmod11.
```

Both are well-defined and surjective. Indeed the projector formulas imply that an integer vector killed by $`P_-`$ has sum divisible by nine, and one killed by $`P_+`$ has sum divisible by eleven. Each coordinate vector gives both generators. The negative lattice

```math
N=\{u\in U_-: a(u)\equiv0\bmod3\}
```

is precisely Rannou's canonical even lattice. Its index in $`U_-`$ is three, and it contains $`\Lambda_-`$. Thus

```math
[N:\Lambda_-]=3^{\ell_3-1}\le3^9.
```

The inequality uses the [character bound](FOURIER.md). The quotient is dual to the line-sum colorings modulo constants. In fact the character of $`H`$ attached to a coloring evaluates at $`[x]`$ by the dot product modulo three. The constant coloring gives the sum map. Restricting characters to the kernel of that map quotients out precisely the constant colorings.

For an integer combination of triangles with coefficient sum $`c`$, the two charges are $`3c\bmod9`$ and $`3c\bmod11`$. Thus the pair specifies $`c\bmod33`$. These are exactly the separate charge conditions. If the membership and condition at seven from Section 1 pass and $`c`$ is any integer in this residue class, a representing combination with coefficient sum $`c`$ exists. Indeed another representative of its projected vertex vector differs by an integer constant. The vector $`\mathbf1`$ is an integer combination of columns of $`B`$ by Section 1, with coefficient sum 33. Adding a multiple of this combination adjusts the coefficient sum as required.

## 3. Which short pairs are triangles?

Take all pairs $`(u,v)\in U_-\oplus U_+`$ with charges $`a=b=3`$ satisfying the matching condition at seven. Suppose that

```math
\|u\|^2+\|v\|^2=7(3-9/99).
```

There is a unique representative $`x\in Q`$ with $`Yx=(u,v)`$ and $`s(x)=3`$. Indeed its sum is prescribed modulo 99 by the two charges. Since $`P_-+P_+=I-J/99`$ the norm equation gives $`x^\mathsf Tx=3`$. Each integer satisfies $`x_i^2\ge x_i`$, so this is a three-set indicator. If the three-set spans $`j`$ edges, the exact norms are

```math
\|u\|^2=10-2j,\qquad \|v\|^2=(114+22j)/11.
```

Conversely every such set gives one pair. Hence the multiplicities for $`j=0,1,2,3`$ are respectively 98,406, 49,896, 8,316 and 231. The third number counts a root and two neighbors on distinct incident lines. The second follows by counting sets through a fixed edge, then summing over all 693 edges.

In particular the 231 pairs at norms $`(4,180/11)`$ are exactly the triangles and automatically belong to $`D_B`$. The negative norm alone would not justify this identification. For the other pairs, membership in $`D_B`$ holds precisely when the three entries of **every** coloring in $`\ker B^\mathsf T`$ sum to zero at each of the primes 2, 3 and 5. This follows from the exponent and presentation of $`H`$.

This describes the required matching using the projected vertex lattices of an actual graph. It does not produce those lattices or rule out a simultaneous realization of all the pairs.
