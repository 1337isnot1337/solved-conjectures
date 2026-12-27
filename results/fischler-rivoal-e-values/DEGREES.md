# A degree bound for approximation in finite extensions of the E-value field

Research for <https://github.com/1337isnot1337/solved-conjectures/issues/3111>.
OpenAI Codex developed this argument for Cinna Davis's project.

This note concerns [Fischler and Rivoal, Conjecture 1, p. 5](https://www.numdam.org/item/10.5802/jep.249.pdf#page=6).
For an irrational real value of an $`E`$-function at an algebraic
argument, they ask for irrationality exponent two. We obtain a bound
linear in a field degree. We state the input explicitly because it
comes from a recent preprint.

Let $`L`$ be a subfield of $`\mathbb R`$ with the following property.
For each $`r\ge2`$, matrix $`A\in\mathrm{GL}_r(L)`$ and fixed real
numbers $`\beta_i`$ of negative sum, there is one proper rational
subspace of $`\mathbb Q^r`$ containing every $`y\in\mathbb Z^r`$ with

```math
|(Ay)_i|\le X^{\beta_i}\qquad(1\le i\le r)
\tag{1}
```

for any sufficiently large real $`X`$. We call this the box
hypothesis. For the fraction field of values at one of
rational-coefficient broad $`E`$-functions, this is precisely the box
conclusion of [Barez, Theorem 9, p. 9](https://hexagonmath.org/pdf/2612.05926v1#page=9),
with $`X=\exp(T)`$. All applications to that field use his theorem
as a preprint input.

## The degree estimate

Suppose $`\alpha\in\mathbb C`$ has degree $`d`$ over $`L`$.
Write $`\alpha_1=\alpha,\ldots,\alpha_d`$ for its conjugates over
$`L`$. For an integer polynomial $`P`$ let $`H(P)`$ be its largest
absolute coefficient.

**Theorem.** Fix $`n\ge1`$ and $`\epsilon\gt0`$. For all integer
polynomials $`P`$ of degree at most $`n`$ with $`P(\alpha)\ne0`$ one has

```math
\prod_{i=1}^d |P(\alpha_i)|\gg H(P)^{-dn-\epsilon}.
\tag{2}
```

The implied constant can depend on the field, the number, $`n`$ and
$`\epsilon`$.

For real irrational $`\alpha`$ take the other $`d-1`$ factors to be
$`O(H(P))`$. Applying the result to $`P(T)=qT-p`$, where
$`|p/q-\alpha|\lt1`$, gives

```math
\left|\alpha-\frac pq\right|\gg q^{-2d-\epsilon}.
\tag{3}
```

Indeed $`H(P)\asymp q`$ for these rationals, and those farther away
are harmless. More generally, with $`w_n(\alpha)`$ the supremum of
$`w`$ such that $`0\lt|P(\alpha)|\lt H(P)^{-w}`$ for infinitely many
such polynomials,

```math
w_n(\alpha)\le
\begin{cases}
d(n+1)-1&\alpha\in\mathbb R,
\\ d(n+1)/2-1&\alpha\notin\mathbb R.
\end{cases}
\tag{4}
```

For the second estimate, complex conjugation fixes $`L`$ and the two
corresponding absolute values coincide.

## Proof

The following argument handles arbitrary polynomial relations on the
exceptional coefficient vectors. It works for any homogeneous
$`G\in L[X_0,\ldots,X_n]`$ of degree $`d\ge1`$ in place of the
norm polynomial. In fact, we prove

```math
|G(x)|\gg \|x\|_\infty^{-dn-\epsilon}
\quad\text{if }x\in\mathbb Z^{n+1},\quad G(x)\ne0 .
\tag{5}
```

If this fails, there is a sequence $`x`$ with $`H=\|x\|_\infty`$
tending to infinity and

```math
0\lt |G(x)|\le H^{-dn-\epsilon}.
\tag{6}
```

Pass to a subsequence on which every rational homogeneous polynomial
either vanishes eventually or is eventually nonzero. To do this,
enumerate the countable collection of such polynomials. At each step
retain an infinite subsequence with one of the two behaviors, and
take a diagonal subsequence with strictly increasing indices.

Let $`V_t`$ be the rational vector space of degree-$`t`$ forms, modulo
those vanishing eventually on this subsequence. Put $`h_t=\dim V_t`$.
We have $`h_0=1`$ and $`1\le h_t\le\binom{t+n}{n}`$, since some
coordinate is eventually nonzero. Choose an ordinary monomial basis
of the quotient, meaning a basis consisting of classes of monomials.
The same basis works over $`L`$ when quotienting by eventual
vanishing of $`L`$-forms. Indeed one can expand the finitely many
coefficients of an eventual identity in a rational basis of their
span. All the resulting rational identities hold eventually since
the points are integral. In particular multiplication by $`G`$ is
injective from the degree-$`t`$ quotient over $`L`$ to the
degree-$`(t+d)`$ quotient, by (6).

There exists a fixed positive multiple $`t`$ of $`d`$ such that

```math
t h_t\lt (d(n+1)+\epsilon)
  \sum_{k=1}^{t/d} h_{t-kd}.
\tag{7}
```

Otherwise for $`S_j=\sum_{a=0}^j h_{ad}`$ and all $`j\ge1`$
we would have

```math
S_j\ge\left(1+\frac{n+1+\epsilon/d}{j}\right)S_{j-1}.
```

Taking logarithms and summing gives
$`S_j\gg j^{n+1+\epsilon/d}`$, whereas the monomial count gives
$`S_j=O(j^{n+1})`$.

In the degree-$`t`$ quotient over $`L`$ take a basis adapted to
the descending sequence of spaces

```math
G^k (V_{t-kd}\otimes_{\mathbb Q} L),\qquad 0\le k\le t/d.
```

Choose it from the deepest space up, extending each time by forms
$`G^k M`$ for ordinary monomials $`M`$ of degree $`t-kd`$. By
injectivity the space at level $`k`$ has dimension $`h_{t-kd}`$.
Thus the sum of the chosen powers $`k`$ is exactly the sum on the
right in (7) before multiplication by $`d(n+1)+\epsilon`$.

Let $`y(x)\in\mathbb Z^{h_t}`$ consist of the evaluations of the
ordinary monomial basis of $`V_t`$. The adapted basis above evaluates,
eventually, to $`A y(x)`$ for one fixed $`A\in\mathrm{GL}_{h_t}(L)`$.
By (6) each row corresponding to $`G^k M`$ has size at most

```math
H^{t-(d(n+1)+\epsilon)k}.
```

These exponents sum to a negative number by (7). By (1) a fixed
nonzero rational linear combination of the entries of $`y(x)`$
vanishes eventually. If $`h_t=1`$ the same conclusion follows
directly by integrality and the negative exponent, since the one
row factor is fixed and nonzero. Either way this contradicts the
definition of the monomial basis and proves (5).

Finally set

```math
G(X)=\prod_{i=1}^d\left(\sum_{j=0}^n X_j\alpha_i^j\right).
```

Its coefficients belong to $`L`$ by symmetry. If any factor vanishes
at the coefficient vector of $`P`$, the minimal polynomial over $`L`$
divides $`P`$, contrary to $`P(\alpha)\ne0`$. This proves (2).

## Relation to E-functions

Use now the field in [Barez, Theorem 9](https://hexagonmath.org/pdf/2612.05926v1#page=9).
If a broad $`E`$-function $`f`$ has coefficients in a number field $`K`$ and $`z_0\in K`$,
then $`f(z_0)\in KL`$. Here is the descent in
[Barez, proof of Corollary 4](https://hexagonmath.org/pdf/2612.05926v1#page=6).
Expand the coefficients of $`f(z_0z)`$ in a rational basis of $`K`$.
The coordinate series are algebraic linear combinations of the
conjugate series by the trace pairing, so they inherit the broad
growth bounds and have a finite-dimensional derivative span over
$`\overline{\mathbb Q}(z)`$. For each rational series, expand the
coefficients of a nonzero polynomial-coefficient differential equation
in a number field basis to obtain such an equation over $`\mathbb Q`$.
The coordinate series are therefore rational broad $`E`$-functions.
Evaluating at one proves the assertion. This applies in particular to
strict $`E`$-functions.

Consequently $`d\le [K:\mathbb Q]`$ in (3) and (4). For a
rational-coefficient $`E`$-function at a real algebraic point of
degree $`D`$, (3) gives irrationality exponent at most $`2D`$ for an
irrational value. The estimate in
[Chudnovsky, Fischler and Rivoal, Corollary 4](https://hexagonmath.org/pdf/2612.00136v1#page=4)
is $`D n_1`$, with $`n_1\le D+1`$ depending on the rational rank of
the symmetric coefficients. The new bound improves the uniform
$`D(D+1)`$ bound when $`D\gt1`$. For transcendental numbers algebraic
over $`L`$, (4) gives
$`\limsup_{n\to\infty}w_n(\alpha)/n\le d`$ in the real case and
$`d/2`$ in the nonreal case. Compare the
[earlier S-number estimate of Barez, Theorem 1](https://hexagonmath.org/pdf/2612.05855v1#page=1)
and [Long's effective results](https://hexagonmath.org/2612.00250v2).
Our argument gives no effective height threshold. The bound (3)
still depends on the degree, and Conjecture 1 remains open.

## Review record

On 27 December 2026 a separate OpenAI Codex session checked the
written proof at SHA-256
`ffd893f23bb3abecfcc800e447ab522dd6f4ad171e6d75589e9c100a414a4ab8`.
It checked stabilization, extension of scalars, the injective
multiplication, dimension growth, the basis and exponents, the rank
one case, the norm, height conversions and descent. It found no gap
assuming the stated box hypothesis. The text now names the broad
class explicitly at the start of the descent. The review did not
verify the preprint input, establish priority or include formalization.
