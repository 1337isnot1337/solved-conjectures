# A separated system from both signs in the golden-ratio field

Let $`\phi=(1+\sqrt5)/2`$, $`a=\log\phi`$, $`b=\sqrt{\phi/2}`$. There is **one** increasing sequence of real generators above one, with every two products belonging to distinct finite exponent vectors at least one apart, such that

```math
A(X)\sim b\,\frac{1-\phi^{-1}}{a}\,\pi(X).
```

The constant is between $`0.713`$ and $`0.715`$. This improves on $`(1-\phi^{-2})/(2a)`$, the optimum for [totally positive contracting systems](UNIFORM.md). It leaves the [eventual Shapiro inequality](https://www.erdosproblems.com/951) open. Here the second embedding can be negative.

## Prime elements in a strip

Write $`K=\mathbb Q(\sqrt5)`$, $`\mathcal O=\mathbb Z[\phi]`$ and $`z'`$ for the conjugate of $`z\in K`$. The Minkowski class bound $`\sqrt5/2\lt2`$ gives class number one. The units are $`\pm\phi^n`$ for $`n\in\mathbb Z`$. Indeed, a unit $`u`$ strictly between one and $`\phi`$ would have integral trace $`u-u^{-1}\in(0,1)`$ or $`u+u^{-1}\in(2,\sqrt5)`$. For any fixed $`0\lt t\le1`$ each prime ideal $`P`$ has a unique positive generator $`z_P`$ satisfying

```math
t/\phi\lt |z_P'|\le t.
```

In particular $`NP/t\le z_P\lt\phi NP/t`$. For any fixed nonzero integral ideal $`M`$ and any invertible residue class $`r`$ modulo $`M`$,

```math
\#\{P:z_P\le X,\quad z_P\equiv r\bmod M\}
=\left(\frac{t(1-\phi^{-1})}{a\ \Phi(M)}+o(1)\right)\pi(X),
\qquad
\Phi(M)=\#(\mathcal O/M)^\times.
```

For the trivial modulus take one class. To see the count, apply [Mitsui's prime element theorem as stated by Kai, Theorem 1.2.1](https://arxiv.org/pdf/2209.11816#page=2) to the two rectangles with first coordinate in $`(0,X)`$ and absolute second coordinate in $`(t/\phi,t)`$. First multiply by a power of $`\phi`$ with first coordinate comparable to $`X^{-1/2}`$. This takes both rectangles into a box of radius $`O(\sqrt X)`$, preserves volume and absolute norms, and permutes the finitely many invertible residue classes. Boundary hyperplanes in either coordinate contain at most one field element each. The total area is $`2Xt(1-\phi^{-1})`$ and the theorem's factor for the sum of the log norms is $`2/(4a\Phi(M))`$. Partial summation in the original first coordinate gives the formula since $`\log NP=\log z_P+O_t(1)`$. More explicitly, the number of points is $`O_t(X/\log X)`$ by $`NP\le X`$ and the prime ideal theorem. Points with $`z_P\le X/(\log X)^2`$ contribute negligibly, and on the rest $`\log NP\sim\log X`$ uniformly.

For $`t=1`$ this count is also the sharp asymptotic rank bound in $`K`$ if we require only multiplicative independence, $`1\lt z\le X`$ and $`|z'|\le1`$. The normalized elements are independent by unique ideal factorization. Conversely, if $`P`$ divides the ideal of such a $`z`$, then either $`(z)=P`$ and $`z_P\le z`$ by minimality, or $`NP\le X/2`$ and $`z_P\lt\phi NP\lt X`$. Every prime coordinate in the valuation map therefore appears on the list. Its kernel has rank at most one by the unit theorem.

## Omitting a sparse set of ideals

Fix a set $`S`$ of prime ideals of relative density zero by norm, with $`\sum_{P\in S}1/NP=\infty`$. Such a set exists. In each shell $`2^j\lt NP\le 2^{j+1}`$ for large $`j`$, take a fraction $`1/\log j`$ of the prime ideals, rounding down. By the prime ideal theorem the contribution to the sum is bounded below by a constant times $`1/(j\log j)`$. Discarding finitely many shells and bounding the remaining fractions by an arbitrarily small constant proves the density assertion, also at intermediate cutoffs.

Set $`\delta=\phi^{-1}=\phi-1`$, so $`\delta'=-\phi`$. Use the strip with $`t=b`$. Keep $`z_P`$ precisely when

1. $`P\notin S`$, and
2. each of $`z_P+\delta`$ and $`z_P-\delta`$ is divisible by some ideal in $`S`$. The two ideals may differ.

This discards only $`o(\pi(X))`$ elements up to $`X`$. The first condition costs that much since $`NP\le X`$. For the second, fix one sign and any finite subset $`F\subset S`$. Apply the strip count with $`M=\prod_{Q\in F}Q`$. Apart from the primes in $`F`$, the fraction avoiding every required divisibility for that sign tends to

```math
\prod_{Q\in F}\left(1-\frac{1}{NQ-1}\right).
```

Indeed $`\delta`$ is a unit, so each condition selects one invertible residue. Use the Chinese remainder theorem. The displayed product tends to zero as $`F`$ exhausts $`S`$. This order of limits uses only fixed moduli. Apply the union bound for the two signs. The retained sequence has the claimed count.

## Separation of every product

Every nonempty product has value at least two by the norm bound. Two distinct exponent vectors have different prime ideal valuations. If their products $`u,v`$ have distance less than one, then both are nonempty and

```math
0\lt |N(u-v)|=|u-v|\,|u'-v'|\lt2.
```

Thus $`u-v`$ is a unit, and $`1\lt|u'-v'|\lt2`$. The only possible difference is $`\pm\delta`$, since $`\phi^2\gt2`$. If one product is a single generator, the other product must be divisible by an ideal in $`S`$ by construction. This is impossible by unique ideal factorization. If both have at least two factors counted with multiplicity, then

```math
|u'-v'|\le 2 b^2=\phi.
```

The inequality is strict because $`b`$ is not the absolute value of any conjugate in $`K`$. Indeed the field norm of $`b^2=\phi/2`$ is negative, whereas a square in $`K`$ has nonnegative norm. This rules out $`\pm\delta`$ as well. The same reasoning covers arbitrarily high powers and does not require a separate continuation argument.

[Uniform bound over fields](UNIFORM.md) · [Source comparison and checks](UNIFORM-AUDIT.md)
