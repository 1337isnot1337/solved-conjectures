# How much entropy a second binary power sum adds

Let $`x`$ have multiplicative order $`q`$ in the field of $`p`$ elements. Take independent fair bits $`B_i`$, set $`X=\sum_{i=0}^{n-1}B_i x^i`$, and let $`X'`$ be an independent copy. Write $`h=H(X)`$ for Shannon entropy in nats. At $`n=\lceil\log_2p\rceil`$, whenever $`q\ge n`$,

```math
 H(X-X')-h\ \ge\ \frac13\ln(n/h)-O(1).                \tag{1}
```

In particular the entropy gained by passing from fair bits to their independent signed differences tends to infinity along every such sequence with $`h=o(n)`$. The same bound holds for $`X+X'`$, since complementing all the bits sends the word to the sum of its jumps minus the word. The argument works for $`n\asymp\ln p`$ with constants depending only on the width bounds.

Write $`\mu(z)=\Pr(X=z)`$, $`A_u=\{z:\mu(z)>u\}`$, and choose the level $`u`$ with probability density $`|A_u|\,du`$. For a nonempty finite set $`A`$ write $`e(A)=|A|^{-3}\#\{(a,b,c,d)\in A^4:a+b=c+d\}`$. At the same logarithmic widths and every order, the actual levels of the binary word satisfy

```math
  \mathbb E_u\sqrt{e(A_u)}\ll (h/n)^{1/8}+q^{-1/6},\qquad \mathbb E_u e(A_u)\ll (h/n)^{1/5}+q^{-1/3}.                     \tag{2}
```

Thus if the word has small entropy at a large order, its levels lose normalized additive energy. For instance $`|A+A|\ge |A|/e(A)`$ by Cauchy–Schwarz, so the level mass at doubling at most $`K`$ is at most $`K`$ times the right side of (2), up to the same constant.

## Multiplicative overlap of the endpoint law

Let $`\mu_t`$ be the law up to width $`t`$, with entropy $`h_t`$ and $`h_0=0`$. The increments $`h_{t+1}-h_t`$ decrease: express one as the information about the first bit in the sum, using that the remaining $`t`$ bits have entropy $`h_t`$ after dilation. The next observation adds an independent bit to the sum, which decreases that information. Consequently $`h_{n+j}-h_n\le jh/n`$.

Split a word of width $`n+j`$ at either end. Its law is a mixture of translates of $`\mu`$, and also a mixture of translates of the law of $`x^jX`$. In either case the mean relative entropy of a component from the mixture is $`h_{n+j}-h_n`$. Choose one component from each mixture with relative entropy at most this mean. Pinsker's inequality and a translation give an affine map $`g_j(z)=x^jz+c_j`$ with

```math
       \|\mu-(g_j)_*\mu\|_{\mathrm{TV}}\le\sqrt{2jh/n}.                      \tag{3}
```

For the actual signed word the intercept disappears: convolution and reflection give $`\|\mathcal L(X-X')-\mathcal L(x^j(X-X'))\|_{\mathrm{TV}}\le2\sqrt{2jh/n}`$. Here total variation is half the sum of the absolute differences of point masses.

## Counting rich lines on each level

Take $`1\le m\le\min(q,n)`$ maps from (3), indexed by $`0\le j<m`$. For a set $`A`$ of size $`a`$ let $`\delta`$ be the mean of $`|g_j A\setminus A|/a`$. Write $`e(A,B)=a^{-3}\sum_c|A\cap(B+c)|^2`$ when $`|B|=a`$. If $`a\le\sqrt p`$, then

```math
  \frac1m\sum_{j\lt m} e(A,x^jA)\ll m^{-1/3}+a^{-1},
  \qquad \sqrt{e(A)}\ll \delta+m^{-1/6}+a^{-1/2}.                       \tag{4}
```

Let $`N(v)`$ count the lines $`y=x^j z+c`$ that meet $`A\times A`$ at least $`va`$ times. All slopes are distinct, so $`N(v)\le ma/v`$ by summing incidences over all intercepts for each slope. For $`v\ge v_0=\max(C/a,m^{-1/3})`$ there is also the bound $`N(v)\ll a/v^4`$. This is immediate for $`N(v)<a`$. Otherwise the Cartesian incidence theorem gives $`I\ll a^{5/4}N(v)^{3/4}+N(v)`$: its size conditions are $`a^3\le N(v)^3`$ and $`aN(v)\ll p^2`$, the latter following from $`aN(v)\le m^{4/3}a^2\le n^{4/3}p`$. As $`I\ge vaN(v)`$, a sufficiently large absolute $`C`$ absorbs the last incidence term. [Stevens and de Zeeuw, Theorem 4](https://arxiv.org/pdf/1609.06284#page=3)

Integrating $`2vN(v)/(ma)`$ from zero to one gives the mean mixed energy. The elementary estimate through $`v_0`$ costs at most $`2v_0`$; the incidence estimate above it costs $`O(1/(mv_0^2))`$. If $`v_0>1`$ the elementary estimate suffices throughout. This proves the first bound of (4). For the second, $`a^{3/2}\sqrt{e(A,B)}`$ is the counting-measure two-norm of the convolution of the indicators of $`A`$ and $`-B`$. Translating $`B`$ preserves this norm. Replacing $`A`$ in its second argument by $`g_jA`$ changes the norm by at most $`\sqrt a\,|A\mathbin{\triangle}g_jA|`$, by the triangle inequality for the sum of translates of the first indicator. Average this bound and use Cauchy–Schwarz.

Averaging the escape of $`A_u`$ under $`g_j`$ gives exactly the total variation in (3), by integration of level sets. The mean reciprocal level size is $`\max_z\mu(z)\ll p^{-1}+n^{-1/2}`$: Fourier inversion and Hölder bound each atom by $`p^{-1}\sum_{v\bmod p}|\cos(\pi v/p)|^n`$, which has this bound by comparison with a Gaussian integral. Moreover $`\mathbb E_u\ln|A_u|\le h`$, since sampling a uniform point from the chosen level gives precisely the law of $`X`$. Thus levels larger than $`\sqrt p`$ have probability at most $`2h/\ln p`$. Using $`e(A)\le1`$ there and averaging (4) gives

```math
 \mathbb E_u\sqrt{e(A_u)}\ll \sqrt{mh/n}+m^{-1/6}+(n^{-1/2}+p^{-1})^{1/2}+h/\ln p. \tag{5}
```

Squaring (4) before averaging, and using $`\delta^2\le\delta`$, instead bounds $`\mathbb E_u e(A_u)`$ by $`O(\sqrt{mh/n}+m^{-1/3}+n^{-1/2}+p^{-1}+h/\ln p)`$. In (5) take $`m=\min(q,\lfloor(n/h)^{3/4}\rfloor,n)`$; in the squared bound use the exponent $`3/5`$ instead. Since $`\ln2\le h\le n\ln2`$ and $`n\asymp\ln p`$, these choices yield (2), with bounded cases absorbed in the constants.

## Ranking the sums of two independent levels

Assume $`q\ge n`$ and put $`u_*=h/n`$. Sample two levels independently and order their sizes $`a\ge b`$. Given both levels, take one uniform point from each. Their difference has the same entropy and ordered atom masses in either order of subtraction. Denote the rank of the observed atom in this conditional distribution by $`R_*`$, ordering by decreasing mass and breaking ties once. We will prove

```math
 \mathbb E\ln R_*\ge
 \mathbb E\ln(a^{2/3}b^{1/3})+\tfrac13\ln(1/u_*)-O(1).                 \tag{6}
```

For $`0\le v\le(2/3)\ln(1/u_*)`$, choose $`m=\lceil4u_*^{-1}e^{-v}\rceil`$ and $`l=\lfloor a^{2/3}b^{1/3}u_*^{-1/3}e^{-v}\rfloor`$. For sufficiently large $`n`$ the atom bound above gives $`h\ge\frac12\ln n-O(1)>5`$, so $`m\le n`$. The event $`R_*\le l`$ has zero mass if $`l=0`$. Otherwise fix the $`l`$ most likely differences, including zero-mass outcomes if needed. First consider $`a\le\sqrt p`$, where $`l\le\sqrt p\,u_*^{-1/3}<p`$ for large $`p`$.

Write $`A,B`$ for the larger and smaller levels. For each $`j<m`$, replacing the uniform point of $`B`$ by its image under $`g_j`$ changes the probability of the event by at most $`|g_jB\setminus B|/b`$. For the chosen differences the modified pairs are incidences in $`B\times A`$ with $`l`$ lines of slope $`x^j`$. Different slopes give distinct lines. For $`N=ml`$ we have $`b a^2\le N^3`$, because the floor of a real number at least one is at least half that number and $`m u_*^{-1/3}e^{-v}\ge4`$. Also $`bN\le m u_*^{-1/3}a^2\ll n^{4/3}p`$. The Cartesian incidence bound now gives a main term and a line term, after division by $`mab`$, of at most

```math
 C\frac{b^{3/4}a^{1/2}(ml)^{3/4}}{mab}
   +C\frac{l}{ab}
 \ \le\ C'e^{-v/2}+C\frac{u_*^{-1/3}e^{-v}}{b}.                       \tag{7}
```

Average over the two levels. The expected escape of whichever level is smaller is at most the sum of the two unconditional expected escapes, so (3) costs $`O(\sqrt{m u_*})=O(e^{-v/2})`$. The mean of $`1/b`$ is at most $`2\max_z\mu(z)`$. The probability of discarding a level larger than $`\sqrt p`$ is $`O(u_*)`$. Integrating the resulting bound for $`\Pr(R_*\le l)`$ over the indicated $`v`$-interval costs $`O(1)`$, using $`u_*^{-1/3}n^{-1/2}\ll1`$ and $`u_*\ln(1/u_*)\ll1`$. For larger $`v`$ the largest individual difference mass is at most $`1/a`$, so $`l/a\le u_*^{-1/3}e^{-v}`$ has bounded integral on that tail. These integrals bound the positive part of $`\ln(a^{2/3}b^{1/3}u_*^{-1/3}/R_*)`$ in expectation, proving (6).

For a single sampled level let $`W`$ be its log size, set $`w=\mathbb EW`$, and write $`D=\mathbb E|W-W'|`$ for an independent copy $`W'`$. Conditional on the two levels, the entropy of the difference is at least its mean log rank, since the atom at rank $`r`$ has mass at most $`1/r`$. Since $`\mathbb E\ln(a^{2/3}b^{1/3})=w+D/6`$, dropping the conditioning in (6) gives $`H(X-X')\ge w+D/6+\frac13\ln(1/u_*)-O(1)`$.

To recover the input entropy, write $`R`$ for the rank of $`X`$ among its own atoms. Given its level of size $`a`$, $`R`$ is uniform from one through $`a`$. Thus $`0\le\mathbb E(W-\ln R)\le1`$ by integration of $`\ln r`$. Put $`s=1+D`$. Compare the law of $`R`$ by relative entropy to the probability proportional to $`r^{-1}\exp(-|\ln r-w|/s)`$, $`r\ge1`$. Its normalizer is at most $`1+2s`$ by monotonicity in $`r`$ for $`s\ge1`$ and integration. Jensen gives $`\mathbb E|W-w|\le D`$, hence $`\mathbb E|\ln R-w|\le s`$. It follows that $`H(X)\le w+1+\ln(3+2D)`$. The difference $`D/6-\ln(3+2D)`$ is bounded below, proving (1).

In particular if $`H(X-X')-H(X)\le B`$, then the logarithm of the original support is at least $`h\gg n e^{-3B}`$. Without any upper bound on the gain, $`H(X-X')\le2h`$ and (1) only force $`h\gg\ln n`$. A sublinear entropy can still satisfy (1) with a divergent gain.
