# Simultaneous basis exchanges in the real GTZ problem

**Research note for [#1555](https://github.com/1337isnot1337/solved-conjectures/issues/1555).** The general conjecture is open. We give an exact exchange criterion, prove that it finds an improvement in several classes, and show with a rational example why testing only one exchange cannot suffice. This is a written argument with author checks. It has had no independent review or Lean verification.

**Unequal norms.** [Nazeeh Abdul-Hadi, 16 December, Theorem 1.1](https://zenodo.org/records/25299746/files/real-gtz-6-3.pdf#page=1) reports the sharp squared bound $`1/6`$ and classifies equality in the unrestricted real six-by-three case. The equal-norm condition gives a strictly larger sharp bound in the next section. The general real conjecture spans other sizes.

[Acevedo, Blekherman, Debus, Lee and Riener, 16 December, Tables 1 and 2](https://arxiv.org/pdf/2612.26932v1#page=2) also report the unrestricted GTZ bound for six rows and three columns. Their computation covers seven rows as well, settling the conjectured bound for $`n\le7`$. The unrestricted $`1/6`$ bound alone does not imply the larger sharp constant for six equal-norm rows.

## Sharp result for equal row norms

For a six-by-three matrix with orthonormal columns and equal row norms, the [exact worst-case squared least singular value](sharp.md) of the best row triple is $`(1-\sin(\pi/5))/2`$. This sharpens the earlier bound in this subclass. The proof uses a [three-pair decomposition](blocks.md) and includes an attaining example.

## Question and prior work

[Goreinov, Tyrtyshnikov and Zamarashkin (1997), equation (2.6)](https://doi.org/10.1016/S0024-3795(96)00301-1) ask whether every real $`n\times r`$ matrix with orthonormal columns has $r$ rows forming a square submatrix of least singular value at least $`1/\sqrt n`$. Such a bound would control the conditioning of a row basis used in low-rank approximation.

See [RA-18](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/randomized-and-low-rank-approximation/RA-18), [Sengupta and Pautov](https://arxiv.org/abs/2604.05944), [Sun](https://arxiv.org/abs/2611.34506), [Holden's submission](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/238) and [Evko's GTZ project](https://github.com/GrigoryEvko/gtz). Two real columns, their dual range, weighted formulations and reductions in the number of rows are prior work. The negative answer over the complex numbers leaves the real question open. The [initial source screen](https://github.com/1337isnot1337/solved-conjectures/issues/1555) records its limits.

## The weighted question

Fix spanning real columns $`g_1,\ldots,g_n\in\mathbb R^r`$, with $`1\le r\lt n`$, and positive weights $t_i$ of sum one. Write $G$ for their matrix. The aim is to find a set $I$ of $r$ indices with

```math
\sum_{i\in I}g_i g_i^T \succeq \sum_{i=1}^n t_i g_i g_i^T.
```

Taking the transposes of the original rows and uniform weights gives the question above. Conversely, if all $`t_i=m_i/N`$ are rational, repeat each row $`g_i^T`$ exactly $m_i$ times and multiply the resulting matrix on the right by the inverse positive square root of its Gram matrix. The columns are now orthonormal. A successful square block uses distinct indices, and undoing the congruence gives the displayed inequality. For real weights take a rational approximation and a subsequence with a fixed successful set. This equivalence quantifies over sizes.

For any basis $I$ let $J$ be its complement. Let $G_I$ denote the matrix of the indicated columns in a fixed order. Define

```math
C=G_I^{-1}G_J,\qquad
L_I=\mathop{\mathrm{diag}}_{i\in I}(1-t_i)^{-1/2}\ C\,
       \mathop{\mathrm{diag}}_{j\in J}t_j^{1/2},\qquad
s(I)=\|L_I\|_2.
```

Indeed, moving the selected terms to the left of the desired inequality and using the coordinates of $G_I$ gives $`s(I)\le 1`$ as its exact test. We call $L_I$ the matrix of this basis. The minimum over bases exists.

**Result.** If some minimizing matrix can be made entrywise nonnegative by changing row and column signs, the desired bound holds. More locally, from any such basis with $`s(I)\gt 1`$ one can strictly decrease $s$ by simultaneous exchanges, using one exchange per connected component attaining the norm. Further restrictions on a smallest counterexample, including a class with mixed signs, follow below.

## The exchange test

Take any basis with $`s=s(I)\gt 1`$. Put

```math
B=L_I/s,\quad
p_a=\frac{t_a}{t_a+s^2(1-t_a)}\quad(a\in I\cup J),\quad
M=\begin{pmatrix} \mathrm{Id}&-B\\-B^T&\mathrm{Id}\end{pmatrix},
\qquad F=M^+-\mathrm{Id}+\mathop{\mathrm{diag}}(p).
```

Here $M^+$ is the Moore–Penrose inverse. We have $`\sum_a p_a\lt 1`$ and $M$ is positive semidefinite with nullity $h$ equal to the multiplicity of the singular value one of $B$.

Drop $`A\subseteq I`$ and take $`D\subseteq J`$, where both have size $k$. Put $`Z=A\cup D`$. Let $E$ be the matrix of coordinate columns indexed by $Z$, and let $S$ contain a basis of $`\ker M`$ as columns. Define

```math
\mathcal V_Z=\{z:\mathop{\mathrm{supp}}(z)\subseteq Z,\ S^Tz=0\}.
```

**Lemma.** The new set is a basis of strictly smaller value if and only if $`S^TE`$ has rank $h$ and the quadratic form of $F$ on $`\mathcal V_Z`$ has $k$ negative and $`k-h`$ positive squares, with no zero eigenvalue.

**Proof.** At the original comparison value $s$, a set $K$ of $r$ columns succeeds strictly precisely when the following matrix is positive definite.

```math
\sum_{a\in K}(1-t_a)g_ag_a^T-
   s^{-2}\sum_{a\notin K}t_ag_ag_a^T.
```

Positivity forces spanning. After congruence by $`\mathop{\mathrm{diag}}_{i\in I}(1-t_i)^{-1/2}G_I^{-1}`$, this matrix for the switched set becomes

```math
H_Z=\mathrm{Id}-BB^T
   -\sum_{i\in A}\frac{e_i e_i^T}{1-p_i}
   +\sum_{j\in D}\frac{b_j b_j^T}{p_j},
```

where $b_j$ are the columns of $B$. Let $`Q=\mathop{\mathrm{diag}}_{a\in Z}(1-p_a)`$. The right diagonal block of $`M-EQ^{-1}E^T`$ has entries $`-p_j/(1-p_j)`$ on $D$ and one elsewhere. Its Schur complement is $H_Z$. Thus strict success is equivalent to $`M-EQ^{-1}E^T`$ being nonsingular with exactly $k$ negative eigenvalues.

Consider the bordered matrix

```math
\begin{pmatrix}M&E\\E^T&Q\end{pmatrix}.
```

Eliminating $Q$ adds only positive squares to the preceding inertia. Instead eliminate the positive part of $M$ in an orthogonal basis adapted to its kernel. Up to a change of coordinates on the kernel the remaining form has matrix

```math
\begin{pmatrix}0&S^TE\\ E^TS&-E^TFE\end{pmatrix}.
```

Rank below $h$ makes this singular. With full row rank, use coordinates in the second space in which $`S^TE=(\mathrm{Id}\ \ 0)`$. The form has a term $`2x^Ty`$ pairing the first $h$ coordinates on either side. Translating $x$ by a linear function of the other coordinates absorbs every other term involving $y$. This leaves $h$ positive and $h$ negative squares, and the restriction of $-F$ to $`\mathcal V_Z`$. Counting signs proves the lemma. ∎
## Nonnegative signs

Row and column sign changes give congruences by diagonal signs in the test. Permute the two index sets separately to decompose the bipartite graph of nonzero entries of $B$ into connected components. The original strict gap is already positive definite on every left block whose component norm is less than one. Isolated right vertices require no selection.

Consider one connected norm-one component made nonnegative, restricting $B,M,F,p$ to it. Perron–Frobenius applied to $`\mathrm{Id}-M`$ gives strictly positive unit vectors $u,v$ with $`Bv=u,\ B^Tu=v`$ and a simple kernel of $M$ spanned by $`(u,v)`$. For each left-right pair write

```math
z_{ij}=\left(\frac{e_i}{u_i},-\frac{e_j}{v_j}\right).
```

These vectors are orthogonal to the kernel. Directly from the singular vector equations,

```math
M=\sum_{i,j}B_{ij}u_i v_j z_{ij}z_{ij}^T.
```

The diagonal of $M$ is one, so

```math
\sum_{i,j}B_{ij}u_i v_j z_{ij}^T F z_{ij}
=\mathop{\mathrm{tr}}(FM)
=\sum_{a\ \mathrm{in\ component}}p_a-1\lt 0.
```

Some edge has strictly negative quadratic form. Since $z_{ij}$ spans the space in the lemma for that edge, exchanging its endpoints makes the component gap positive definite. Combining these exchanges across the norm-one components proves the result.

The same test works on a signed component with simple norm and nonvanishing singular vectors if a nonnegative array of row sums $u_i^2$ and column sums $v_j^2$ gives a negative weighted sum of $`z_{ij}^TFz_{ij}`$. In this case just take a pair of negative cost. The trace identity alone does not supply that array when its coefficients have mixed signs.

## Two more exclusions for a smallest counterexample

Assume the weighted question fails and choose a counterexample with the fewest columns $n$ in $G$. Take a minimizing basis $I$ and its normalized matrix $B$ above.

We will use the following consequence of minimality. For any $`m\times h`$ matrix $U$ with orthonormal columns, $`m\lt n`$, and positive weights $w$ of sum $a$, there are $h$ indices $A$ such that

```math
U_AU_A^T\succeq \mathop{\mathrm{diag}}_{i\in A}(w_i/a).
```

Here $U_A$ selects **rows**. Indeed, apply the smaller weighted result to the transposes of the rows scaled by $`\sqrt{a/w_i}`$, with weights $`w_i/a`$. Their weighted second moment is the identity. The selected square matrix and its transpose have the same singular values. This also holds for $`h=m`$ by taking all rows.

**1. The normalized matrix cannot be a partial isometry.** Suppose $`B=UV^T`$, where $U$ and $V$ have $h$ orthonormal columns. Apply the preceding fact on the two sides with the restrictions of $p$, of sums $a$ and $b$. Obtain sets $A,D$ of size $h$, with $U_A,V_D$ invertible. The kernel consists of $`(Uc,Vc)`$, so the rank condition in the lemma holds. A vector $`(x,-y)\in\mathcal V_Z`$ satisfies $`U^Tx=V^Ty=c`$, say. On the subspace spanned by $`(Uc,-Vc)`$, $M$ acts by two, and on the orthogonal complements of the two column spaces it acts by one. Consequently

```math
(x,-y)^T F (x,-y)
=-\|c\|^2+\sum_{i\in A}p_ix_i^2+\sum_{j\in D}p_jy_j^2
\le (-1+a+b)\|c\|^2.
```

A nonzero vector here has $`c\ne 0`$. This is a negative definite form of dimension $h$, so the lemma contradicts minimality of $s(I)$.

**2. No independent signed permutations can make the normalized matrix symmetric positive semidefinite.** Suppose that after these operations $B$ is square positive semidefinite. Let $U$ have orthonormal columns spanning its eigenspace at one. Pair corresponding coordinates and apply the smaller result to $U$ with weights $`w_i=p_i^{\rm left}+p_i^{\rm right}`$. Choose the resulting $h$ indices on both sides. Now $`S=(U^T\ U^T)^T`$ and the common selected minor of $U$ is invertible. Thus the rank condition holds and $`\mathcal V_Z`$ consists exactly of $`(x,-x)`$ with $x$ supported on those indices.

On the antisymmetric subspace the matrix $M$ acts by $`\mathrm{Id}+B`$. By the spectral theorem, $`2B(\mathrm{Id}+B)^{-1}\succeq UU^T`$. Hence

```math
(x,-x)^T F(x,-x)=\sum_i w_ix_i^2-2x^TB(\mathrm{Id}+B)^{-1}x
\le (a-1)\|U^T x\|^2,
\qquad a=\sum_i w_i\lt 1.
```

Again the exchange improves strictly. This allows some mixed-sign matrices, since positive semidefiniteness imposes no common sign on the off-diagonal entries.

## A strict obstruction to using one exchange

Take $`r=2,\ n=4`$, uniform weights, and

```math
u=(3,4)^T/5,\quad v=(4,3)^T/5,\quad
x=(-4,3)^T/5,\quad y=(-3,4)^T/5,\quad
B=uv^T+\frac{99}{100}xy^T.
```

Set $`G=[\mathrm{Id}\ \ 2B]`$ and start with the first two columns. The value is $`s=2/\sqrt3\gt 1`$ and the normalized matrix is $B$. The weights $p$ all equal $`1/5`$. Using $`M^+=(M+P)^{-1}-P`$ with $P$ the orthogonal projector onto the span of $`(u,v)`$, the four costs, in the given order, are

```math
(z_{ij}^T Fz_{ij})_{i,j}=
\begin{pmatrix}
111989/7164 & 3169/9
\\ 111&111989/7164
\end{pmatrix}.
```

All are positive. No single exchange improves the basis, although the top singular value is simple. Taking both opposite columns gives value $`50/(99\sqrt 3)\lt 1`$. Here a two-pair exchange succeeds and the original conjecture holds.

The [exact check](check_exchange.py) compares the two gap tests using rational arithmetic and verifies this obstruction. The remaining question is whether an improving set must always exist whenever the value exceeds one.
