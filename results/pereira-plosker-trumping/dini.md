# A Dini condition at the zero suffices

[Overview](README.md) · [Multiplier criterion](PROOF.md) · [Sharpness](counterexample.md) · [Sources](audit.md)

Use the notation $`Z,\mu,U,V`$ of Sections 1 and 2 of the
[multiplier criterion](PROOF.md). Suppose $`Z(1)=0`$ and $Z$
has a continuous derivative up to the boundary near 1 with
$`Z'(1)=d`$. We only need the following control on the boundary
trace, for some nondecreasing $\omega$ and $`0\lt a\le1`$:
```math
 |Z'(1+i\xi)-d|\le\omega(|\xi|)\quad (|\xi|\le a),
 \qquad \int_0^a\omega(t)\,\frac{dt}{t}\lt\infty .
```
Then $`U\in L^1(\mathbb R)`$. In particular, at a simple zero
with this regularity, positivity of $Z$ for real $`s>1`$ gives the
multiplier in Conjecture 1. A simple zero of a holomorphic extension
through 1 meets the hypothesis with $`\omega(t)=Ct`$ locally.

## Low frequencies

Use the Fourier transform with kernel $`e^{-i\xi t}`$. Set
```math
 g(\xi)=\widehat\mu(\xi)=Z(1+i\xi),\qquad
 Q(\xi)=\frac{g(\xi)}{i\xi}\quad(\xi\ne0),\qquad Q(0)=d.
```
The quotient is the average of $`Z'(1+it)`$ between 0 and
$\xi$. Hence for $`0\lt|\xi|\le a`$,
```math
 |Q(\xi)-d|\le\omega(|\xi|),\qquad
 |\xi Q'(\xi)|=|Z'(1+i\xi)-Q(\xi)|\le2\omega(|\xi|).
```

Take a smooth cutoff $\chi$ supported in $`(-a,a)`$ and equal to
one near zero. Its inverse transform $p$ is rapidly decreasing
with $`\int p=1`$. We claim that the inverse transform $v$ of
$`\chi Q`$ is integrable. Put $`\rho(u)=\chi(u)-\chi(2u)`$.
By telescoping,
```math
 \chi(\xi)Q(\xi)=d\chi(\xi)+
 \sum_{j\ge0}\rho(2^j\xi)(Q(\xi)-d).
```
For $`\xi=2^{-j}u`$, the summand becomes
$`f_j(u)=\rho(u)(Q(2^{-j}u)-d)`$. Its support lies in a fixed
compact annulus separated from zero. Both $f_j$ and its derivative
are bounded by $`C\omega(a2^{-j})`$, by the two estimates above.
For the inverse transform, Cauchy–Schwarz and Plancherel give
```math
 \|\check f_j\|_1
 \le\|(1+t^2)^{-1/2}\|_2\,
     \|(1+t^2)^{1/2}\check f_j\|_2
 \le C'(\|f_j\|_2+\|f'_j\|_2).
```
Rescaling the argument in frequency preserves the integral norm
of the inverse transform. The bounds are summable by the Dini
integral, comparing each term for $`j\ge1`$ with the integral on
$`[a2^{-j},a2^{1-j}]`$. The sum therefore has an integrable
inverse transform as claimed.

## Return to the cumulative sum

In distributions, $`U'=\mu`$ and
```math
 v'=p*\mu=(p*U)' ,
```
since $`i\xi\chi(\xi)Q(\xi)=\chi(\xi)\widehat\mu(\xi)`$.
Both $v$ and $`p*U`$ vanish at infinity. For $v$ this follows
from integrability of $`\chi Q`$, and for the convolution it
follows from boundedness of $U$ and its limits zero at both
ends, using $`\mu(\mathbb R)=0`$. Thus the constant difference
is zero.

Finally the translation estimate of the [criterion](PROOF.md)
holds with $`|t|V`$ for a shift of either sign. As $`\int p=1`$,
```math
 \|U-p*U\|_1\le V\int_{\mathbb R}|t|\,|p(t)|\,dt\lt\infty.
```
Together with $`p*U=v\in L^1`$ this proves the assertion.
The [counterexamples](counterexample.md) give sharpness for
concave moduli as a class. A Dini condition on the derivative
is only a sufficient condition for an individual series.
