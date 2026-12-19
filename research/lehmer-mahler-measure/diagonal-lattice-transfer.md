# Transferring a diagonal lattice metric to an integer symmetric matrix

**Supporting transfer, 2026-11-29.** A noncyclotomic integral operator selfadjoint
for a positive diagonal integral metric can be replaced, in finitely
many steps, by an ordinary integer symmetric matrix whose associated
Mahler measure is greater than one and no larger than the original
measure. This gives an explicit way to apply the known
McKee–Smyth bound when a positive trace realization has an integral
orthogonal basis.

The argument keeps track of every added eigenvalue. It is supporting
algebra for the realization problem in this folder, with no priority
claim or assertion that arbitrary positive integral lattices admit
the required basis.

## Statement and the known gap

Let $`S\in M_n(\mathbb Z)`$ and suppose

```math
D=\mathop{\rm diag}(d_1,\ldots,d_n),\qquad
d_i\in\mathbb Z_{\gt0},\qquad DS=S^T D.
```

The matrix $`D^{1/2}SD^{-1/2}`$ is real symmetric. Define

```math
R_S(z)=z^n\det\bigl((z+z^{-1})I-S\bigr),
\qquad \mathcal M(S)=M(R_S).
```

Here $`R_S`$ is monic, integral and reciprocal. Call $`S`$
cyclotomic when its spectrum is contained in $`[-2,2]`$,
equivalently when $`\mathcal M(S)=1`$.

**Transfer lemma.** If $`\mathcal M(S)\gt1`$, there is an
integer symmetric matrix $`B`$, possibly of another size, such that

```math
1\lt\mathcal M(B)\le\mathcal M(S).
```

Consequently $`\mathcal M(S)\ge\tau_L`$, where $`\tau_L`$ is
Lehmer's number. This last implication uses
[McKee–Smyth, Corollary 2](https://arxiv.org/pdf/0907.0371v1),
which proves that sharp lower bound for every noncyclotomic integer
symmetric matrix. The transfer does not require irreducibility,
a single expanding trace, or a bound on the dimension.

It also covers every symmetrizable integer matrix in the usual
sense. Indeed, if a positive real diagonal metric symmetrizes
$`S`$, the relation
$`d_iS_{ij}=d_jS_{ji}`$ makes the metric ratios rational along
each edge of its off-diagonal support. Choosing one metric entry
to be one in each connected component and propagating these ratios
gives a positive rational diagonal metric. Consistency follows from
the given real metric. Clearing denominators then gives the displayed
integral $`D`$.

## Principal compression cannot increase this measure

For a real trace value define

```math
f(x)=
\begin{cases}
1,& |x|\le2,
\\ (|x|+\sqrt{x^2-4})/2,& |x|\gt2.
\end{cases}
```

If $`\lambda_1,\ldots,\lambda_n`$ are the eigenvalues of $`S`$,
then

```math
\mathcal M(S)=\prod_{i=1}^n f(\lambda_i).
```

Let $`T`$ be a principal submatrix of $`S`$. Its diagonal
symmetrization is the corresponding principal submatrix of
$`D^{1/2}SD^{-1/2}`$, so Cauchy interlacing applies. List the
eigenvalues above two in decreasing order. Each such eigenvalue
of $`T`$ is at most the corresponding one of $`S`$. List the
eigenvalues below minus two in increasing order; each one of $`T`$
has absolute value at most that of its counterpart in $`S`$.
The two lists use disjoint eigenvalues. Since $`f`$ increases
with $`|x|`$ outside $`[-2,2]`$, multiplying gives

```math
\mathcal M(T)\le\mathcal M(S).
```

In particular, a noncyclotomic principal compression retains a
measure in $`(1,\mathcal M(S)]`$. This argument includes both
positive and negative trace outliers with their multiplicities.

## A lift at one prime

Put $`m=\mathop{\rm lcm}(d_1,\ldots,d_n)`$ and choose a prime
$`p\mid m`$. Reorder the coordinates according to whether
$`p`$ divides their metric entry:

```math
D=
\begin{pmatrix}
D_0&0
\\0&pD_1
\end{pmatrix},
\qquad
S=
\begin{pmatrix}
A&pB^\dagger
\\B&T
\end{pmatrix},
\qquad
B^\dagger=D_0^{-1}B^TD_1.
```

Every diagonal entry of $`D_0`$ is coprime to $`p`$.
Although the formula for $`B^\dagger`$ appears rational, it is
integral: integrality of the upper-right block says each row
denominator divides the corresponding entry of $`pB^TD_1`$;
coprimality removes $`p`$. The diagonal blocks satisfy

```math
D_0A=A^TD_0,\qquad D_1T=T^TD_1.
```

If the first block is empty, simply replace $`D`$ by $`D/p`$.
The operator and its measure are unchanged, and the diagonal
least common multiple becomes $`m/p`$. Otherwise form

```math
\widehat D=D_0\oplus D_1^{\oplus p},
\qquad
\widehat S=
\begin{pmatrix}
A&B^\dagger&B^\dagger&\cdots&B^\dagger
\\B&T&0&\cdots&0
\\B&0&T&\cdots&0
\\\vdots&\vdots&\vdots&\ddots&\vdots
\\B&0&0&\cdots&T
\end{pmatrix}.
```

This is an integral matrix with
$`\widehat D\widehat S=\widehat S^T\widehat D`$. On the
equal-copy subspace $`(x,y,\ldots,y)`$ its action is exactly
$`S`$, and the induced metric is $`D_0\oplus pD_1`$.
Its orthogonal complement consists of the vectors
$`(0,y_1,\ldots,y_p)`$ with $`\sum y_i=0`$. There the action
is a direct sum of $`p-1`$ copies of $`T`$. Hence

```math
\chi_{\widehat S}(y)=\chi_S(y)\chi_T(y)^{p-1},
\qquad
\mathcal M(\widehat S)
=\mathcal M(S)\mathcal M(T)^{p-1}.
```

The least common multiple of the entries of $`\widehat D`$
is exactly $`m/p`$: the maximum $`p`$-adic exponent falls
by one, and every other prime exponent is unchanged. The least
common multiple of the entries of $`D_1`$ divides $`m/p`$.

## Finite induction

Induct on the diagonal least common multiple $`m`$. At
$`m=1`$ the metric is the identity and $`S`$ is already
integer symmetric. If all metric entries are divisible by the chosen
prime, use the unchanged-operator step above.

In the remaining case, if $`T`$ is noncyclotomic, replace
$`(S,D)`$ by $`(T,D_1)`$. Principal interlacing gives
$`1\lt\mathcal M(T)\le\mathcal M(S)`$, and the new least
common multiple is smaller. If $`T`$ is cyclotomic, replace
the pair by $`(\widehat S,\widehat D)`$. The complete
extra spectrum is cyclotomic, so the measure is unchanged, while
the least common multiple becomes $`m/p`$.

Every step retains a measure greater than one, never increases it,
and strictly decreases a positive integer. Thus the procedure
terminates at an integer symmetric matrix with the asserted measure.
The possible increase in rank does not affect termination. No power
of a spectral root or Mahler measure is taken.

## The realization hypothesis this closes

Let a positive integral lattice $`L`$ have an integral orthogonal
basis. Its Gram matrix in that basis is a positive integer diagonal
$`D`$, so every integral selfadjoint operator on $`L`$ satisfies
the transfer lemma. In particular, for a trace realization with one
$`\lambda=\tau+\tau^{-1}\gt2`$ and all other eigenvalues in
$`[-2,2]`$, the original measure is exactly $`\tau`$.
Such a realization therefore gives $`\tau\ge\tau_L`$.

This includes an orthogonal basis made of unit and squared-norm-two
vectors. It extends the standard-lattice alternative in the
[trace-lattice criterion](root-trace-lattice-gap.md#application-to-a-compatible-lorentz-root-orbit)
to arbitrary positive integer diagonal Gram matrices. It does not
follow from rational diagonalization of a general Gram matrix:
the resulting coordinate matrix of the operator need not remain
integral. Nor does the existence of some roots give an orthogonal
integral basis. Those realization conditions remain part of the
unresolved Mahler target.

## Dependencies and prior scope

McKee–Smyth's
[Symmetrizable matrices, quotients, and the trace problem](https://webhomes.maths.ed.ac.uk/~chris/papers/symmetrizable_quotients_and_traces.pdf),
Theorem 2, characterizes symmetrizable integer matrices as equitable
quotients of signed graphs. The published citation is
*Linear Algebra and its Applications* **600** (2020), 60–81,
[DOI 10.1016/j.laa.2020.04.009](https://doi.org/10.1016/j.laa.2020.04.009).
Its diagonal symmetrization framework and the principal-submatrix
interlacing used here are also treated in their
[Around the Unit Circle](https://link.springer.com/book/10.1007/978-3-030-80031-4),
Lemma 17.4 and Theorem 17.17. That book discusses Mahler measure
for symmetric and symmetrizable integer matrices; Corollary 13.8
states the integer-symmetric gap used above.

The point of the explicit induction here is to control the added
spectrum: either it is cyclotomic, or its principal source already
has a nontrivial measure no larger than the target. An arbitrary
equitable-quotient realization alone does not provide that control.
The bounded primary-source comparison on 2026-11-29 covered the
2020 quotient paper and the relevant matrix chapters of the 2021
book, including its concluding Mahler discussion. No claim that
this transfer or its consequence is new is made. It is recorded
only as a dependency for the geometric realization problem.

**Written-review receipt, 2026-11-29.** The coordinating reviewer and
`prove_five_flow` independently checked the saved proof and README,
including both-sign interlacing, the integral prime lift, its complete
spectrum, termination, and the realization scope. `prove_three_flow`
checked the algebra in memory and the bounded primary-source overlap;
that receipt is not an additional saved-file audit. No numerical tests
or Lean verification were performed for this symbolic transfer.
