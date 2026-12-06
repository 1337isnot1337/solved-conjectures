# The Mahler mass of each factor in a reciprocal pair of trinomials

Let $`A=1+cT^a+eT^D`$, with $`0<a<D`$ and $`c,e\in\{-1,1\}`$, be nonreciprocal up to sign. Write $`A^*(T)=T^DA(1/T)`$. Let $`f`$ be any noncyclotomic monic irreducible factor of $`A\pm T^m A^*`$, of degree $`d`$. As $`m/D\to\infty`$,
```math
 \frac{m\log M(f)}d-\log M(A)\longrightarrow0,\qquad
 \frac{\#\{z:f(z)=0,\ |z|\ne1\}}{d}\longrightarrow0.
```
Both conclusions are uniform in the exponents, signs and choice of factor. Thus in this remaining six-term family a uniform factor gap is equivalent to $`d\gg m`$, and a counterexample would have nearly all its conjugates exactly on the unit circle. The leading constant in the first limit lies between the logarithm of the plastic number and $`\log3`$ by Smyth and Jensen. The degree bound $`d\gg m`$ remains open when the trinomial varies. [Six-term reduction](a-factor-gap-for-six-signed-terms-outside-reciprocal-trinomial-pairs.md). [Smyth’s nonreciprocal bound](https://doi.org/10.1112/blms/3.2.169).

## A binomial controlling the common zeros

Let $`x`$ be a root of $`f`$. It is an algebraic unit. Common roots of $`A,A^*`$ are torsion by the difference $`A-eA^*=c(T^a-eT^{D-a})`$, a nonzero binomial or monomial for the stated seeds. Put $`U=cx^a`$, $`V=e x^D`$, $`S=A(x)=1+U+V`$ and $`B=A^*(x)`$. Then $`eUB=U+V+UV`$, and
```math
 U^3-1=(U-1)\big((1+U)S-eUB\big).
```
Since $`S=\pm x^m B`$, their principal ideals coincide in $`K=\mathbb Q(x)`$. Thus
```math
 0\le \frac1d\log|N_{K/\mathbb Q}(B)|
       \le\frac1d\log|N_{K/\mathbb Q}(U^3-1)|.
```
The same identity at each complex embedding gives
```math
 |U^3-1|\le 6\max(1,|U|)^2 \max(|S|,|B|).
```
There is an exact height identity
```math
 \frac{m\log M(f)}{d}
 =\frac1d\sum_{\sigma:K\hookrightarrow\mathbb C}
         \log\max(|\sigma S|,|\sigma B|)
       -\frac1d\log|N_{K/\mathbb Q}(B)|.
```
Factor out $`|\sigma B|`$ and use the root equation. Evaluation of the two trinomials also gives $`m\,\mathrm h(x)\le D\,\mathrm h(x)+\log3`$ by the projective height of $`(S:B)`$. Thus $`D\,\mathrm h(x)\to0`$, uniformly, and the heights of $`U,V`$ tend to zero.

## Vanishing norm contribution

Whenever nontorsion algebraic units $`u`$ satisfy $`\mathrm h(u)\to0`$, their conjugates equidistribute on the unit circle by Bilu. For $`\log|1-u|`$, truncation below at $`-L`$ gives convergence of the truncated averages. Its positive tail is controlled by $`\log^+|1-u|\le\log2+\log^+|u|`$, with mean excess above $`\log2`$ tending to zero. The circle integral of $`\log|1-z|`$ is zero by Jensen. The untruncated average is nonnegative because $`1-u`$ is a nonzero algebraic integer. Letting $`L\to\infty`$ shows that the untruncated average tends to zero and its negative tail is uniformly integrable along the sequence. Repetition of embeddings in a larger number field preserves the averages. Applying this to $`u=U^3`$ proves that the norm term in the exact identity tends to zero. [Bilu, limit distribution of small points on algebraic tori](https://people.math.harvard.edu/~demarco/Math295/Bilu_equidistribution.pdf).

The positive part of $`\log\max(|S|,|B|)`$ is bounded by $`\log3+D\log^+|x|`$, whose excess above $`\log3`$ has vanishing mean. Its negative part is bounded by $`\log^-|U^3-1|+\log6+2\log^+|U|`$, so it too is uniformly integrable. We can pass from bounded truncations to the logarithmic integral for every subsequential limit of the seed coordinates.

## Limiting mass on the seed coordinates

Pass to a subsequence on which the signs are constant, and put $`g=\gcd(a,D)`$, $`b=a/g`$, $`n=D/g`$. If $`n`$ is bounded, pass to fixed $`b,n`$. The nontorsion units $`x^g`$ have height tending to zero. Bilu gives Haar measure on the unit circle for their conjugates. On that circle $`|A|=|A^*|`$, so the limiting integral from the preceding section is exactly $`\log M(1+cT^b+eT^n)=\log M(A)`$.

If $`n\to\infty`$, the conjugate pairs $`(x^a,x^D)`$ converge in distribution to Haar measure on the two-dimensional unit torus. Indeed, for each fixed nonzero character $`(j,k)\in\mathbb Z^2`$, the integer $`ja+kD`$ is eventually nonzero, since $`b,n`$ are coprime and $`n\to\infty`$. The nontorsion units $`x^{ja+kD}`$ have height tending to zero. One-dimensional Bilu equidistribution gives the assertion by the character criterion, with radial convergence following from the heights. On this torus $`|eUB|=|U+V+UV|=|1+U+V|`$. The integral is the two-variable logarithmic Mahler measure of $`1+cZ+eW`$. By the Boyd–Lawton theorem $`\log M(A)`$ tends to this same value, since the shortest nonzero integral relation on $`(b,n)`$ has maximum norm $`n`$. These alternatives cover every sequence and prove the first limit. [Boyd–Lawton theorem and its generalizations](https://arxiv.org/abs/2203.12259).

For these seeds $`M(A)\ge\theta`$, where $`\theta`$ is the plastic number. Indeed, if every irreducible factor were reciprocal up to sign, the product would be reciprocal up to sign. A nonreciprocal factor has measure at least $`\theta`$ by Smyth. Also $`M(A)\le3`$. It follows that, along any sequence with $`m/D\to\infty`$, the condition $`M(f)\to1`$ is equivalent to $`d/m\to0`$.

## Conjugates exactly on the unit circle

Consider an embedding $`x=R\xi`$, where $`|\xi|=1`$. Write $`\rho=D/(m-D)`$ and fix $`0<\eta<1/4`$. The fraction of embeddings with $`D|\log R|>\eta/20`$ is $`O(\rho/\eta)`$ because the mean of $`|\log R|`$ is $`2\mathrm h(x)`$ for a unit. On the other embeddings, along the radial path $`e^s\xi`$ from $`\xi`$ to $`x`$, each of $`A,A^*`$ varies from its initial value by at most $`2D e^{D|\log R|}|\log R|<\eta/2`$. If $`|A(\xi)|\ge\eta`$, both moduli stay at least $`\eta/2`$, and the absolute derivative of $`\log|A/A^*|`$ along the path is at most $`8eD/\eta`$, where $`e=\exp(1)`$ in this numerical bound. Its initial value is zero, whereas the root equation makes its final value $`m\log R`$. Whenever $`m>8eD/\eta`$, this forces $`R=1`$.

It remains to count the embeddings with $`|A(\xi)|<\eta`$ and $`D|\log R|\le\eta/20`$. On the unit circle the binomial identity above gives $`|(c\xi^a)^3-1|\le6\eta`$. The radial bound therefore gives $`|U^3-1|\le7\eta`$. The mean of $`\log^-|U^3-1|`$ is bounded by $`\log2+3\mathrm h(U)`$, since the norm is a nonzero integer and the positive part has this mean upper bound. Hence the fraction of these embeddings is at most $`(\log2+3\mathrm h(U))/\log(1/(7\eta))`$ for $`7\eta<1`$. Taking $`\eta=\sqrt\rho`$ for sufficiently small $`\rho`$ proves the second limit.
