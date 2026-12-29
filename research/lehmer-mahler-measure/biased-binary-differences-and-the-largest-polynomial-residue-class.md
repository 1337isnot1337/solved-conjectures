# Biased binary differences and the largest polynomial residue class

Let $`P\in\mathbb Z[X]`$ be monic with constant coefficient $`\pm1`$ and $`H=\log M(P)>0`$. Draw two independent length-$`N`$ words with independent Bernoulli digits of common bias $`q`$, and let $`W`$ be their difference as a polynomial. For the fixed bias $`q=(1-1/\sqrt3)/2`$, every residue class $`R`$ modulo $`P`$ satisfies, as $`H\downarrow0`$,

```math
 \Pr(W\equiv R\bmod P)
 \le \exp\!\left[-N\left(H-\frac43(2+\sqrt{10})H^3+O(H^4)\right)\right]. \tag{1}
```

The error constant is absolute and independent of the degree, signature, root multiplicities, word length and class. An explicit bias tending to the same fixed value reduces the cubic loss to $`2H^3/5`$. For the **fair binary cube** a five-site comparison gives loss at most $`H^3/15+O(H^4)`$, and seven sites improve it to $`113H^3/2940+O(H^4)`$. Thus its binary collision entropy per digit is at least $`H-113H^3/2940+O(H^4)`$. These bounds apply to each finite $`N`$. The comparison uses the contracting roots of the original polynomial modulo which the words are reduced. [Stable companion construction](binary-entropy-at-small-mahler-measure.md#stable-companion-and-entropy). [Earlier one-step bound for a binary word](the-sharp-lehmer-bound-and-signed-polynomial-gcds.md#a-bound-on-the-largest-binary-word-fiber).

## The biased difference and the Gaussian comparison

Write $`a=e^{-H}`$, $`\delta=\sqrt{1-a^2}`$ and $`s=\delta^2/a^2=e^{2H}-1`$. In the fixed-bias case the digit difference, multiplied by $`\sqrt3`$, is a variable $`D`$ equal to zero with probability $`2/3`$ and to each of $`\pm\sqrt3`$ with probability $`1/6`$. It has variance one, fourth moment three and sixth moment nine. Take the normalized companion $`A`$ of the strictly contracting factor of $`P`$. There is a unit vector $`v`$ with $`AA^{\mathsf T}=I-\delta^2vv^{\mathsf T}`$ and $`|\det A|=a`$. Indeed the Gramian of a cyclic vector for the contracting companion is positive definite, and conjugating by its inverse square root gives the stated identity by taking determinants.

Start with a standard Gaussian and iterate the transition $`Y\mapsto AY+\delta Dv`$ with independent digits. At one step all coordinates perpendicular to $`v`$ cancel from the output-to-input density ratio. In the coordinate $`y=Y\cdot v`$ set $`z=\delta y/a^2`$. The ratio is

```math
 r_s(z)=\sqrt{1+s}\,e^{-z^2/(2(1+s))}
              \frac{2+e^{-3s/2}\cosh(\sqrt3z)}{3}.                     \tag{2}
```

If $`K_s=\sup_z r_s(z)`$, positivity bounds the output density after $`N`$ steps by $`K_s^N`$ times standard Gaussian density. At the center of any component the conditional Gaussian density has height $`a^{-N}(2\pi)^{-r/2}`$, in contracting dimension $`r`$. Therefore the weight at any one center is at most $`(aK_s)^N`$. Word sums in the same residue class have the same center since $`P(A)=0`$ and the position weights are the powers of $`A`$ (reverse chronological order). A common nonzero scaling of all digits preserves this implication. This proves (1) once we estimate $`K_s`$.

At $`s=0`$, $`r_0(z)<1`$ for $`z\ne0`$. Indeed the even moments of $`D`$ are $`3^{j-1}`$ at orders $`2j\ge2`$, equal to the Gaussian values for $`j=1,2`$ and strictly smaller for $`j\ge3`$. Compare the moment generating functions term by term. The Gaussian prefactor in (2) dominates $`e^{\sqrt3|z|}`$ in the tails uniformly for $`0\le s\le1`$. Thus a maximum approaching or exceeding one as $`s\downarrow0`$ must have $`z\to0`$.

Put $`u=z^2`$. The ratio is analytic in $`(s,u)`$ near zero. Its Taylor polynomial through total degree three is

```math
  1+\frac{15s^3-45s^2u+15su^2-u^3}{120};
  \qquad\text{the error is }O((s+u)^4).                              \tag{3}
```

For $`u\ge C s`$ with a sufficiently large fixed $`C`$, the cubic term is at most $`-u^3/240`$. For small $`s,u`$ the remainder then leaves the ratio less than one, while $`r_s(0)>1`$. All maxima have $`u=O(s)`$. Writing $`z=\sqrt s\,x`$, the cubic coefficient on this bounded range is $`-\mathrm{He}_6(x)/120`$, where $`\mathrm{He}_6(x)=x^6-15x^4+45x^2-15`$. Its maximum occurs at $`x^2=5+\sqrt{10}`$ by differentiation. Evaluating there also gives the matching lower bound on the supremum, so

```math
             K_s=1+\frac{2+\sqrt{10}}6\,s^3+O(s^4).
```

Using $`s^3=8H^3+O(H^4)`$ in $`(aK_s)^N`$ yields (1).

## Adjusting the bias and the physical scale

Here is the same calculation for a bounded, symmetric comparison digit $`D_s`$ of mean zero and variance one. Suppose the probabilities and site values are analytic for small $`s`$, the moment generating function of $`D_0`$ is strictly below the Gaussian away from zero, and

```math
 \mathbb E D_s^4=3+A_4s+O(s^2),\qquad
 \mathbb E D_s^6=15-w+O(s),\qquad w>0 .
```

Allow a common physical multiplier $`c_s>0`$ with $`c_s^2=1+A_2s^2+O(s^3)`$. In (2) the last fraction becomes $`\mathbb E\exp(c_s zD_s-s c_s^2D_s^2/2)`$. At $`z=\sqrt s\,x`$ the cubic coefficient of the full density ratio is

```math
      -\frac{w}{720}\mathrm{He}_6(x)
       +\frac{A_4}{24}\mathrm{He}_4(x)+\frac{A_2}{2}\mathrm{He}_2(x). \tag{4}
```

Indeed the generating series $`e^{xt-t^2/2}=\sum_{j\ge0}\mathrm{He}_j(x)t^j/j!`$ compares the moments of $`c_sD_s`$ with those of a standard Gaussian. The Gaussian digit gives ratio one exactly. The first three even moment differences occur at the orders in (4). The prefactor is $`1+O(s)`$ on bounded $`x`$. Analyticity in $`(s,z^2)`$ again gives a total-degree-four remainder. The negative coefficient $`-w/720`$ of $`z^6`$ yields the same localization $`z^2=O(s)`$ for the choices below, whose ratio at zero exceeds one.

Choose $`A_4=-3w/10`$ and $`A_2=-w/20`$. Since $`\mathrm{He}_3^2=\mathrm{He}_6+9\mathrm{He}_4+18\mathrm{He}_2+6`$, expression (4) becomes $`w(6-\mathrm{He}_3(x)^2)/720`$ with maximum $`w/120`$. This coefficient is optimal over $`A_2,A_4`$ at the fixed sixth moment: average (4) on the three sites $`0,\pm\sqrt3`$ of the original standardized biased difference. Its second and fourth Hermite moments vanish and its sixth Hermite moment is $`-6`$.

For a Bernoulli difference let $`t_s=q_s(1-q_s)=1/[2(3-9s/5)]`$, choosing the bias below $`1/2`$. Standardize by $`\sqrt{2t_s}`$. Then $`\mathbb E D_s^4=1/(2t_s)`$, $`w=6`$, and $`c_s^2=1-3s^2/10`$ gives the prescribed coefficients. Thus $`\log K_s=s^3/20+O(s^4)`$, giving the stated loss $`2H^3/5+O(H^4)`$ for these binary differences.

## Fair binary differences and the full cube

On the dual torus of the additive group $`\mathbb Z[X]/(P)`$, the Fourier factor of a fair binary difference is $`(1+\cos\theta)/2`$ at each digit. For any symmetric integer digit $`U`$ of variance $`1/2`$, averaging $`1-\cos(j\theta)\le j^2(1-\cos\theta)`$ gives

```math
                    \mathbb E\cos(U\theta)\ge(1+\cos\theta)/2\ge0 .
```

Thus the zero atom for a fair difference word is bounded above by the zero atom for any such comparison word, by multiplying the nonnegative factors and integrating over the dual torus. The autocorrelation Cauchy–Schwarz inequality bounds every fair difference atom by its zero atom. The identical domination also holds for digits of variance less than $`1/2`$, including the biased differences above.

For a sharper bound take a symmetric $`U_s`$ supported on $`0,\pm1,\pm2`$ with

```math
 \Pr(|U_s|=2)=1/48-s/160,\qquad
 \Pr(|U_s|=1)=1/2-4\Pr(|U_s|=2).
```

The remaining probability is assigned to zero, and signs at each nonzero site are equiprobable. Its variance is $`1/2`$. For $`D_s=\sqrt2 U_s`$ the fourth moment is $`2+48\Pr(|U_s|=2)=3-3s/10`$, the sixth moment at zero is 14, and the eighth is 92. The moment generating function at zero parameter lies strictly below the Gaussian off the origin: the second and fourth moments match, the sixth and eighth are smaller, and each successive even-moment ratio is at most eight while the Gaussian ratios from order eight onward are at least nine. Now take $`c_s^2=1-s^2/20`$, so (4) applies with $`w=1`$ and $`\log K_s=s^3/120+O(s^4)`$. Fourier domination and the center estimate give for every $`N`$ and every class

```math
       \Pr(W_{\rm fair}\equiv R\bmod P)
          \le \exp\!\left[-N\bigl(H-H^3/15+O(H^4)\bigr)\right].       \tag{5}
```

At $`R=0`$ the left side is the collision probability of two independent uniform binary words. Its negative logarithm is the order-two Rényi entropy of the residue of a single uniform word, a lower bound for that residue’s Shannon entropy. A lower bound independent of $`H`$ would be needed to infer a positive Mahler gap.

## A sharp coefficientwise moment bound for one fair layer

There is a smaller cubic loss in (5) if the comparison law uses seven integer sites. Start from the five-point law at $`s=0`$ and change the probabilities of $`|U|=0,1,2,3`$ by $`\epsilon(-10,15,-6,1)`$, with $`\epsilon=83/564480`$. This preserves the variance and fourth moment, with every probability positive. For the standardized digit $`D=\sqrt2 U`$ the exact sixth moment is $`15-w`$, where $`w=113/196`$. At each even order from eight through eighteen its moment is at most the corresponding Gaussian moment, with equality at ten. These are finite rational inequalities: at order $`2j`$ the moment for $`j\ge1`$ is

```math
 2^j\left(5/12+4^j/48+\epsilon(15-6\cdot4^j+9^j)\right).
```

All later inequalities follow from $`D^2\le18`$ and the next Gaussian ratio $`19`$. Hence the moment generating function is strictly below the Gaussian off zero. To tune the fourth moment, add $`-ws/160`$ to the probability of $`|U|=2`$ and adjust the probabilities of one and zero to preserve the variance and total. Together with $`c_s^2=1-ws^2/20`$, formula (4) gives (5) with cubic loss $`113H^3/2940`$.

This $`w`$ is minimal for symmetric integer digits of variance $`v\le1/2`$ whose standardized even moments are bounded coefficientwise by the Gaussian and whose fourth moment matches it. Indeed for $`x=U^2`$ the polynomial $`x(x-1)(x-4)(x-9)(x+14)=x^5-147x^3+650x^2-504x`$ is nonnegative. Using $`\mathbb E U^{10}\le945v^5`$ and $`\mathbb E U^4=3v^2`$ bounds the standardized sixth moment by $`(945v^2+1950/v-504/v^2)/147`$. This increases on $`0<v\le1/2`$: the sign of its derivative is the sign of $`1890v^4-1950v+1008`$, decreasing to a positive value on this interval. The seven-site law attains equality at $`v=1/2`$.

Even under moment-generating-function domination alone, a symmetric finite integer comparison law of variance $`0<v\le1/2`$ cannot match the Gaussian through order six. Such matching and domination would force $`\mathbb E U^8\le105v^4`$. But $`U^2(U^2-1)(U^2-4)(U^2-9)\ge0`$ would then require $`105v^3-210v^2+147v-36\ge0`$. This cubic increases everywhere and equals $`-15/8`$ at one half. This obstruction concerns Gaussian comparison for a single fair binary layer; it places no lower bound on the true collision loss.

[Exact rational moment and Taylor checks](verify_biased_difference_gaussian.py).
