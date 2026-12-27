# Repetitions in continued fractions over the field of E-values

Research for <https://github.com/1337isnot1337/solved-conjectures/issues/3111>.
OpenAI Codex developed this argument for Cinna Davis's project.

Let $`L\subseteq\mathbb R`$ satisfy the real box hypothesis in
[A degree bound for approximation in finite extensions of the E-value field](https://github.com/1337isnot1337/solved-conjectures/blob/2b5363493b71150f81f038a2bd11d6a0a406d8d0/research/fischler-rivoal-e-values/DEGREES.md).
Take a real irrational number $`\xi`$ algebraic over $`L`$ with
$`1,\xi,\xi^2`$ linearly independent over $`\mathbb Q`$. We may assume
$`0\lt\xi\lt1`$ by subtracting the integer part. Write

```math
\xi=[0;a_1,a_2,\ldots],\qquad
\frac{p_j}{q_j}=[0;a_1,\ldots,a_j],\qquad
A(w,h)=a_{w+1}\cdots a_{w+h}.
```

The last expression denotes a word, and $`\widetilde A`$ denotes
the reversed word.

**Theorem.** Fix $`D\ge1`$. The set of positive integers $`h`$ for
which there are integers $`0\le w\le v`$ satisfying

```math
q_{v+h}\le e^{Dh}
```

and at least one of

1. $`w\lt v`$ and $`A(w,h)=A(v,h)`$,
2. $`A(w,h)=\widetilde{A(v,h)}`$,

has logarithmic density zero. That is, the sum of $`1/h`$ over such
$`h\le Y`$ is $`o(\log Y)`$. Overlaps are allowed. Taking $`w=v`$
in the second condition includes a single palindrome.

**Consequence.** Let $`p(h)`$ count the distinct blocks of $`h`$
consecutive partial quotients in the infinite word, possibly
infinitely many. For every fixed $`C\gt0`$,

```math
\{h:p(h)\le Ch\}\quad\text{has logarithmic density zero.}
\tag{1}
```

Assume the real box theorem of
[Barez, Theorem 9](https://hexagonmath.org/pdf/2612.05926v1#page=9)
for the fraction field of rational broad $`E`$-values. Then every
irrational number with an automatic sequence of partial quotients
is quadratic over $`\mathbb Q`$ or transcendental over the field of all
broad $`E`$-values. In the latter case, it and $`e`$ are algebraically
independent over $`\mathbb Q`$. Indeed the full field lies in
an algebraic extension of the rational field of values by the
descent in the degree estimate.

[Bugeaud, Theorems 1.1 to 1.3](https://arxiv.org/pdf/1012.1709#page=2)
treated these questions for algebraic numbers. In particular he
proved the stronger limit $`p(h)/h\to\infty`$ for algebraic numbers
of degree at least three. We use his idea of exploiting repetitions
via four products of convergent entries. The added issue is to
control every possible algebraic exceptional set for the product
argument over $`L`$. The automatic digit theorem in
[Barez, §5](https://hexagonmath.org/pdf/2612.05926v1#page=7)
concerns expansions to integer bases. Here the automaton outputs
the positive integers in the continued fraction.

[Long, Proposition 4](https://hexagonmath.org/pdf/2612.05973v1#page=5)
provides a related positive-density subspace theorem. The
[comparison of the arguments](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fischler-rivoal-e-values/OVERLAP.md)
explains how his theorem also yields the density criterion
when our approximation forms have coefficients in the field
of broad $`E`$-values.

## 1. Two integral matrices

Write

```math
C_j=
\begin{pmatrix} q_j&q_{j-1}\\ p_j&p_{j-1}\end{pmatrix}
=\prod_{i=1}^j \begin{pmatrix}a_i&1\\1&0\end{pmatrix},
\quad
C_0=I,\qquad
g_z=\begin{pmatrix}1&0\\-z&1\end{pmatrix}.
```

Thus $`q_0=p_{-1}=1`$ and $`p_0=q_{-1}=0`$. The bottom row of
$`g_\xi C_j`$ is

```math
(p_j-\xi q_j,p_{j-1}-\xi q_{j-1})
=b_j(-u_j,1),\qquad u_j=[0;a_{j+1},a_{j+2},\ldots],
\qquad |b_j|\le1/q_j.
\tag{2}
```

Indeed $`\xi=(p_j+p_{j-1}u_j)/(q_j+q_{j-1}u_j)`$, and
$`|\det C_j|=1`$. The same fractional linear expression shows that
two continued fractions starting with zero and sharing the next
$`h`$ entries differ by at most $`Q^{-2}`$, where $`Q`$ is the
denominator of that length-$`h`$ convergent. This includes tails
equal to zero. The recursion implies $`Q\ge 2^{(h-1)/2}`$, since
a denominator at least doubles every two steps. Put
$`\delta=(\log 2)/2`$, so $`Q^{-2}\le e^{-\delta h}`$ for $`h\ge2`$.

For a matrix $`X`$ let $`Z=g_\xi Xg_\xi^t`$, numbering rows and
columns from zero. In either case we construct an integral $`X`$
with determinant $`\pm1`$, and use

```math
\rho=\frac{\log(q_wq_r)}{h},\qquad
\tau=\frac{\log(q_r/q_w)}{h},\qquad 0\le\tau\le\rho\le 2D
```

for an index $`w\le r\le v+h`$. The four entries of $`Z`$ in row
order are bounded by $`2\exp(a_{ij}h)`$ with the following weights.

**A forward copy.** Set $`r=v`$ and

```math
X=C_w\begin{pmatrix}0&1\\-1&0\end{pmatrix}C_r^t,
\qquad
a=\begin{pmatrix}\rho&-\tau\\ \tau&-\rho-\delta\end{pmatrix}.
\tag{3}
```

The first three estimates follow by bounding each row of
$`g_\xi C_j`$ by $`q_j`$ or $`1/q_j`$ respectively. The last entry
has absolute value $`|b_w b_r(u_r-u_w)|`$ by (2). The tails start
with the same $`h`$ partial quotients, giving the extra saving.
This $`X`$ cannot be skew-symmetric. Otherwise the identity
$`J C_r^t=(\det C_r) C_r^{-1}J`$ for the alternating matrix $`J`$
in (3) would make $`C_w^{-1}C_r`$ scalar. This product of a nonempty
string of digit matrices has a positive off-diagonal entry.

**A reversed copy.** Set $`r=v+h`$ and

```math
X=C_w C_r^t,
\qquad
a=\begin{pmatrix}\rho&-\tau\\ \tau-\delta&-\rho\end{pmatrix}.
\tag{4}
```

Here $`X_{00}\gt0`$ so again $`X`$ is not skew-symmetric. The
only estimate needing improvement over the row bounds is for
$`Z_{10}`$. By (2),

```math
Z_{10}=b_w q_r(q_{r-1}/q_r-u_w).
```

By the recursion $`q_{r-1}/q_r=[0;a_r,a_{r-1},\ldots,a_1]`$,
which shares the first $`h`$ entries after zero with $`u_w`$.
This proves (4). Note $`\rho+\tau=2\log(q_r)/h\ge\delta`$ for
$`h\ge2`$, so $`\tau-\delta\ge-\rho`$. Also $`\rho\ge\delta/2`$.

## 2. Bounding the mean weight on any exceptional variety

We apply §§1 and 5 of the companion note [A product estimate on
the algebraic sets of exceptional approximations](https://github.com/1337isnot1337/solved-conjectures/blob/4b250b95264a4c5e5a5f7d5d57922d3f9cba9d9f/research/fischler-rivoal-e-values/PRODUCTS.md). Use the family
of pairs $`(h,X)`$ constructed above with $`h\ge2`$. Use the forms
$`Z_{ij}`$ over $`K=L(\xi)`$ and the bounded weight sets (3) and
(4), including $`\rho+\tau\ge\delta`$ in (4).

Let $`W\subseteq\mathbb P^3_{\mathbb C}`$ be an irreducible projective
variety with dense rational points containing members $`[X]`$ for
arbitrarily large $`h`$. For every such member,

```math
Z_{11}=\xi^2 X_{00}-\xi(X_{01}+X_{10})+X_{11}\ne0
```

by rational independence and the exclusion of skew matrices.
The bound for this entry is at most $`2e^{-\delta h/2}`$ in both
cases. A fixed projective point has only finitely many integral
representatives of determinant $`\pm1`$. Thus $`s=\dim W\ge1`$.

For $`B\in\mathrm{GL}_2(\mathbb C)`$ let $`m_t(B,a)`$ be the minimum
total weight among degree-$`t`$ monomial bases of the complex
homogeneous coordinate ring of $`W`$ in the four linear forms
$`(B X B^t)_{ij}`$, assigning weight $`a_{ij}`$ to each factor.
These monomials span since the change of variables is invertible.
Write $`H_t`$ for the common size of these bases.

For every invertible upper triangular $`U`$,

```math
m_t(UB,a)=m_t(B,a).
\tag{5}
```

Indeed in both (3) and (4) the largest weight is at $`00`$ and
the smallest at $`11`$, allowing ties. Each new entry is a linear
combination of old entries of at most its assigned weight. For
example the new $`01`$ entry uses only the old $`01`$ and $`11`$
entries. Applying the same argument to $`U^{-1}`$, the spans of all
monomials up to each weight are identical. These dimensions
determine the minimum total by extending a basis at each successive
weight.

Now choose a complex $`\eta\ne\xi`$ that is the image of $`\xi`$
under a field embedding $`\mathbb Q(\xi)\hookrightarrow\mathbb C`$.
Put

```math
B=\begin{pmatrix}-\eta&1\\-\xi&1\end{pmatrix},\qquad
S=\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad Y=B X B^t.
```

We can arrange that $`Y_{01}`$ does not vanish identically on $`W`$.
Fix any one of the invertible matrices $`X`$ supplied by the family
on $`W`$. Then $`(-\eta,1)X(-\xi,1)^t`$ vanishes for at most one
$`\eta`$. There are at least two choices other than $`\xi`$ since
its degree is at least three or it is transcendental. Also
$`Y_{11}=Z_{11}`$ is nonzero on this matrix.

The matrices $`B`$ and $`SB`$ are upper triangular left multiples of
$`g_\xi`$ and $`g_\eta`$ respectively, as seen from their bottom rows.
The dependencies among monomials for $`g_\xi`$ and $`g_\eta`$ are the
same in the sense of ranks for every subfamily. Indeed $`W`$ is
defined over $`\mathbb Q`$, so the matrices testing those ranks in a
rational basis have entries polynomial in the parameter over
$`\mathbb Q`$. The chosen embedding preserves vanishing of all minors.
Thus (5) gives

```math
m_t(g_\xi,a)=m_t(B,a)=m_t(SB,a).
\tag{6}
```

Take any monomial basis in $`Y`$, and count its total uses
$`N_{ij}`$ of each variable. Interchanging both row and column
indices in its list of exponents gives the same polynomials
expressed in $`SYS^t`$. By (6), the sum of the two basis weights
is at least $`2m_t(g_\xi,a)`$. The terms with $`\rho,\tau`$
cancel in the sum, yielding

```math
2m_t(g_\xi,a)\le
\begin{cases}
-\delta(N_{00}+N_{11}) &\text{in (3)},
\\ -\delta(N_{01}+N_{10}) &\text{in (4)}.
\end{cases}
\tag{7}
```

To make both right sides sufficiently negative, let
$`k=\lfloor t/4\rfloor`$. Multiply a monomial basis in degree
$`t-2k`$ by $`(Y_{01}Y_{11})^k`$. The resulting family is
independent since the ring is a domain and both factors are
nonzero. Extend it to a monomial basis in degree $`t`$. Then
$`N_{01},N_{11}\ge k H_{t-2k}`$. The finite linear normalization
in §2 of the product estimate gives $`H_t\asymp t^s`$. Indeed the
polynomial subring provides the lower bound and finitely many
homogeneous module generators give the upper bound. Consequently
$`k H_{t-2k}\gg t H_t`$ for all sufficiently large $`t`$.
By (7) the required mean weight bound holds uniformly over all
allowed weights. For the original forms $`Z`$ a monomial basis over
$`\mathbb C`$ is also a basis over $`K`$, since all the relevant
entries belong to $`K`$. This completes the proof by the product
estimate.

## 3. Complexity and automata

If the partial quotients are unbounded, $`p(h)=\infty`$ for every
$`h`$ by considering the first letter of each word. Otherwise let
$`M`$ bound the partial quotients, so $`q_j\le(M+1)^j`$. If
$`p(h)\le Ch`$, two of the first $`\lfloor Ch\rfloor+1`$ starting
positions have the same length-$`h`$ word. Thus the forward-copy
condition holds with $`D=\max(1,(C+1)\log(M+1))`$. This proves (1).

For completeness an automatic sequence on a finite alphabet has
$`p(h)=O(h)`$. Take a finite automaton reading the base-$`b`$ index
from the most significant digit, handling leading zeros by an
initial state, and include an arbitrary letter at index zero.
For the least $`k`$ with $`b^k\ge h`$, each aligned block of
$`b^k`$ outputs is determined by the state after reading the common
prefix of its indices. Every length-$`h`$ factor meets at most two
such blocks. The two states and the starting offset therefore give
$`O(b^k)=O(h)`$ possibilities. This contradicts (1) whenever
$`1,\xi,\xi^2`$ are independent and $`\xi`$ is algebraic over $`L`$.

The result permits sparse exceptional lengths. It does not give
the ordinary irrationality exponent sought in
[Fischler and Rivoal's Conjecture 1](https://www.numdam.org/item/10.5802/jep.249.pdf#page=6).

## Review record

On 27 December 2026 a separate OpenAI Codex session reviewed
SHA-256
`10342f114b3ce389e0c06d318d03a70730d347bfc29e567930728bb185f56c45`.
It checked the overlaps and finite tails, skew matrices, the two
weight arrays, the triangular changes and conjugate parameters,
the simultaneous index swap, the Hilbert function estimate and
the automatic complexity deduction. It found no gap assuming
the companion product estimate and the field descent, reviewed
separately. The proof now links to the product estimate,
credits Long's criterion and places a display row break on the
following line. The statement now spells out that quadratic means
quadratic over $`\mathbb Q`$, as required by the independence of
$`1,\xi,\xi^2`$ in the first paragraph. The review did not verify the
preprint input or priority and did not include a formalization.
