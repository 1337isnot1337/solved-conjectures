# Length profiles of signed involution classes

## Question and normalization

[Hart and Rowley, Conjecture 6.2(i), p. 18](https://eprints.bbk.ac.uk/id/eprint/49281/1/1-s2.0-S0022404922001864-main.pdf#page=18)
asks for unimodality of the Coxeter length counts **in the parity of the
class**, for each involution class in types A and B. This note treats the
type B question. A history and bounded prior-resolution search are in
[#1641](https://github.com/1337isnot1337/solved-conjectures/issues/1641).
The type A case follows from the [proposed proof for Kurşungöz's Conjecture 4](../kursungoz-generalized-q-bessel/PROOF.md).
The superscript signs below distinguish fixed points. The two signs of
a transposition both contribute to the same class.

Let $`n=2m+a+b`$, where $`m`$ counts transpositions and $`a,b`$ count
positive and negative fixed points, respectively. In the notation of
[Theorem 1.3, p. 4](https://eprints.bbk.ac.uk/id/eprint/49281/1/1-s2.0-S0022404922001864-main.pdf#page=4)
put $`q=t^2`$, $`[h]=1+q+\cdots+q^{h-1}`$ and

```math
 L_{n,m,b}(t)=t^{m+b^2}P_{m,a,b}(q).
```

With $`P_{0,0,0}=1`$ and impossible terms omitted the theorem gives

```math
 P_{m,a,b}=P_{m,a-1,b}+q^{2m+a}P_{m,a,b-1}
                 +[2n-2]P_{m-1,a,b}.
\tag{1}
```

Indeed $`2n-1+(b-1)^2-b^2=2(2m+a)`$. The source's initial cases
give the same rule down to rank one. The constant term is positive by
induction, deleting positive fixed points and then transpositions first.
Initial zero counts in the source's parity convention are harmless.

Negating all entries multiplies by the longest element and complements
the length in $`n^2`$. Equivalently, in the signed word length formula
each negativity test and each of the two strict comparisons per pair of
positions is reversed. Consequently

```math
 P_{m,a,b}(q)=q^H P_{m,b,a}(1/q),\qquad
 H=\frac{n^2-2m-a^2-b^2}{2}=2m(m+a+b)-m+ab.
```

Thus $`H`$ is the degree. We can assume $`a\ge b`$. Evaluation of (1)
at one gives $`P_{m,a,b}(1)=n!/(m!a!b!)`$ by induction.

Two boundary reductions are useful.

* For $`m=0`$, (1) is the Gaussian binomial recurrence. Unimodality is
  Sylvester's theorem.
* For $`b=0`$, use $`[2n-2]=(1+q)[n-1]_{q^2}`$ in (1) to obtain
  $`P_{m,a,0}=(1+q)^m C_{2^m1^a}(q^2)`$, with $`C`$ as in equation (1)
  of the [type A argument](../kursungoz-generalized-q-bessel/PROOF.md).
  For $`m\ge1`$ the first factor $`1+q`$ repeats each entry of the
  unimodal profile twice. Each subsequent multiplication preserves
  unimodality, since the new first differences are $`c_i-c_{i-2}`$ for
  the old coefficients, extended by zero. The case $`a=0`$ follows by reversal.

## Exact moments

Let $`X`$ have probability generating polynomial $`P/P(1)`$.
Write $`\mu=\mathbb EX`$, $`V=\mathop{\mathrm{Var}}X`$ and
$`K=\mathbb E(X-\mu)^3/6`$. For every rank,

```math
\begin{aligned}
 \mu&=\frac{m(2m-1)}2+\frac{m(2a+4b)}3+\frac{ab}2,
 \\ 180V&=m(40n^2-48nm+16m^2+8(a+b)-35)+ab(15n-10m+15),
 \\ 11340K&=m(a-b)(112n^2-112nm+32m^2-7ab+168n-96m+8).
\end{aligned}
```

Here is a substitution proof. For $`n\gt 0`$ the three summands of (1)
have weights $`a/n,b/n,2m/n`$. Use subscript $`c`$ for the child.
The offsets of the branch means from the displayed $`\mu`$, in that order, are

```math
 d=-2m/3-b/2,\qquad 2m/3+a/2,\qquad (a-b)/3.
```

Use $`W=V_c`$ in the first two branches and
$`W=V_c+((2n-2)^2-1)/12`$ in the third, which adds an independent
discrete uniform variable on $`0,\ldots,2n-3`$. Its centered third moment
is zero. Substituting the displayed polynomials and averaging with the
three weights gives

```math
 \mathbb E_{\rm br}d=0,\qquad
 \mathbb E_{\rm br}(W+d^2)=V,\qquad
 \mathbb E_{\rm br}(6K_c+3dW+d^3)=6K .
```

These are polynomial identities after clearing $`n`$, expanded explicitly
by the function $`\mathrm{moments}`$ in [the checker](check_profiles.py).
The zero initial conditions and (1) now give all three formulas by induction.

## A bound away from zero frequency

The negative fixed points also contribute smoothing. To see this, tile the
positions $`n-1,n-2,\ldots,0`$ by $`m`$ dominoes and $`s=a+b`$ singletons.
For a tiling write $`S`$ for the set of singleton positions and $`D`$ for
the larger positions of the dominoes. Write $`e_b`$ for the elementary
symmetric polynomial of degree $`b`$. Expanding (1) by deletions gives

```math
 q^{\binom b2}P_{m,a,b}(q)
 =\sum_{\rm tilings} e_b\big((q^j)_{j\in S}\big)
                      \prod_{j\in D}[2j].
\tag{2}
```

A negative singleton at position $`j`$ contributes the exponent $`j`$
less the number of negative singletons still to come. Each pair causes
one such subtraction.

For $`0\lt \theta\le\pi`$ put $`z=e^{i\theta}`$. When $`s\gt 0`$ define

```math
 c=\min\left(1,\frac{|\sin(n\theta/2)|/\sin(\theta/2)+2m}{s}\right),
 \qquad
 B=\min\left(1,\frac{(1+r^2+2rc)^{s/2}}{\binom sb r^b}\right)
 \qquad(r\gt 0).
```

Use $`B=1`$ when $`s=0`$. For each $`r`$ one has

```math
 \left|\mathbb E e^{i\theta X}\right|
 \le B\min\left(1,\frac{(n-m)!}{n!\sin^m(\theta/2)}\right).
\tag{3}
```

Indeed $`|\sum_{j\in S}z^j|\le sc`$ by summing the full geometric
progression and allowing for the omitted positions. By arithmetic and
geometric means, for $`|w|=r`$,

```math
 \left|\prod_{j\in S}(1+wz^j)\right|^2
 \le\left(1+r^2+\frac{2}{s}\mathop{\mathrm{Re}}
              \left(w\sum_{j\in S}z^j\right)\right)^s.
```

Cauchy's coefficient bound and the trivial estimate give
$`|e_b|\le\binom sb B`$. Apply (2) with $`|[2j](z)|\le2j`$ to get
the bound $`B`$. Alternatively use $`|[2j](z)|\le1/\sin(\theta/2)`$
and count $`\binom{n-m}m`$ tilings, giving (3) after division by $`P(1)`$.

## Reproducible checks and limits

Run `python3 check_profiles.py` here with Python 3.12, python-flint 0.9.0
and SymPy 1.14.0. The script enumerates each signed involution by the
cycle containing the largest letter, computing length directly from the
word $`(w_1,\ldots,w_n)`$ as

```math
 \#\{i:w_i\lt 0\}+\#\{i\lt j:w_i\gt w_j\}+\#\{i\lt j:-w_i\gt w_j\}.
```

It compares all 209,705 signed involutions through rank nine with (1),
including the empty object. It also checks the three polynomial identities
and compares moments against exact profiles for 294 triples. Finally it
computes both halves of the array by (1) through rank 80, checks reversal
and degree and tests weak unimodality for all 46,781 profiles including
rank zero.

**Unbounded partial result.** We now have a [small-parameter proof](SMALL.md)
for all $`m+\min(a,b)\le14`$ and a finite proof through rank 111.
Run `python3 check_small.py` and `python3 check_finite.py` here with
the same dependencies. The first test checks 90 families in a variable
number of positive fixed points and compares 360 full rational expansions
with (1). The second checks 76,832 exact arrays.

The remaining case has both signs of fixed points and a larger value
of $`m+\min(a,b)`$. The Fourier argument for that case is under audit.
Conjecture 6.2(ii), on a sum over odd involutions, is a separate problem.
These are author checks, without independent review or Lean verification.
