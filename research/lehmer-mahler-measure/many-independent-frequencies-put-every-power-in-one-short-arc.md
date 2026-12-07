# Many independent frequencies put every power in one short arc

Take any list $`a_1,\ldots,a_n\in\mathbb F_p`$, with $`p`$ prime. Write $`Y`$ for its number of binary subset sums and $`b`$ for the largest number of sites with distinct binary subset sums. For $`0<\delta\le1/4`$ put
```math
 B(\delta)=\{h\in\mathbb F_p:\ \|ha_i/p\|_{\mathbb R/\mathbb Z}\le\delta
                       \text{ for every } i\}.
```
At $`b=0`$ all jumps vanish. For $`b\ge1`$ there is an absolute $`c>0`$ such that
```math
           \frac{|B(\delta)|}{p}
            \ge \frac1Y\left(\frac{c\delta}{\ln(2n/b)}\right)^b .        \tag{1}
```
Let $`b^*(\delta)`$ be the largest number of frequencies in $`B(\delta)`$ with distinct binary subset sums. At logarithmic width, $`n\asymp\ln p`$, one has
```math
 b^*(\delta)\ \ge\ \log_2p
       -O\!\left(b\ln(2n/b)+b\ln(1/\delta)\right).                      \tag{2}
```
The constant in (2) may depend on the width comparison. For instance, if $`b=o(n)`$, take $`\delta=\exp(-\sqrt{n/b})`$. Then at least $`\log_2p-O(\sqrt{bn})`$ binary-independent frequencies put every one of the original jumps in this shrinking arc. In $`\mathbb F_p`$ a binary-independent list always has at most $`\lfloor\log_2p\rfloor`$ sites.

## A positive Fourier test supported on the whole intersection

Set $`k=\lceil\ln(2n/b)\rceil`$. On the circle convolve $`2k`$ independent uniform interval densities on $`[-\delta/(2k),\delta/(2k)]`$. The continuous resulting density $`K`$ is supported on $`[-\delta,\delta]`$. Its Fourier coefficients are the nonnegative numbers
```math
 c_j=\left(\frac{\sin(\pi\delta j/k)}{\pi\delta j/k}\right)^{2k},
 \qquad j\in\mathbb Z,\qquad c_0=1.
```
They are summable and $`K(0)=\sum_j c_j`$. Give an integer digit $`Z`$ mass $`c_j/K(0)`$ at $`j`$. Its characteristic function $`\phi(t)=K(t)/K(0)`$ vanishes outside the arc. One has $`K(0)\gg1/\delta`$ by summing over $`|j|\le1/(4\delta)`$, where $`c_j`$ is bounded below by an absolute constant. For $`m=\lceil A k/\delta\rceil`$ integration of $`(k/(\pi\delta u))^{2k}`$ beyond $`m`$ gives $`\Pr(|Z|>m)\ll (1/A)^{2k-1}`$. An absolute choice of $`A`$ makes this probability at most $`b/(4n)`$.

For independent such digits let $`X=\sum Z_i a_i`$. The probability of equality for two independent copies is the uniform character average of the nonnegative function
```math
                   g(h)=\prod_{i=1}^n |\phi(ha_i/p)|^2 .
```
It is bounded by the indicator of $`B(\delta)`$. The event that both digit lists lie in the centered box of radius $`m`$ has probability at least $`e^{-O(b)}`$. Conditional on this event, the two endpoint laws remain independent and identical. They live on at most $`Y(2m)^b`$ residues by the digit-box comparison. Their collision probability is at least the reciprocal of this number by Cauchy–Schwarz. This proves (1) and the same lower bound for the mean of $`g`$. [Digit-box comparison, formula (2)](how-binary-dissociation-controls-the-size-of-every-wider-digit-box.md)

## Extracting independent frequencies

Write $`D=\log_2[(p/Y)(c\delta/\ln(2n/b))^b]`$, reducing $`c`$ so that $`D\le\log_2p`$. We construct frequency lists $`h,2h,\ldots,2^{m-1}h`$ of varying lengths. After $`j`$ such lists, suppose their $`s`$ total sites are binary-independent. For a new length $`m`$, the earlier signed differences have at most $`2^{s+j}`$ choices. Indeed a list of length $`v`$ contributes at most $`2^{v+1}-1`$ integer coefficients at its first frequency. A collision involving the new list would equate an earlier difference to $`rh`$ with $`0<|r|<2^m`$. If $`2^m<p`$, this excludes fewer than $`2^{s+j+m+1}`$ possibilities for $`h`$.

Start with no sites and take $`m=\lfloor(D-s-j-2)/(b+1)\rfloor`$ as long as $`m\ge1`$. Formula (1) with $`\delta/2^m`$ gives at least $`2^{D-bm}`$ candidate frequencies. This exceeds the exclusion count and $`2^m<p`$, so the next list exists and lies entirely in $`B(\delta)`$. For $`R=D-s-j`$, each step decreases $`R`$ by $`m+1\ge(R-2)/(b+1)`$. Thus $`R-2`$ falls geometrically until $`R=O(b)`$, with only $`O(b)`$ further steps possible. When $`D>2b+4`$, at most $`O(b\ln(2+D/b))`$ lists suffice and the final $`s`$ is at least $`D-O(b\ln(2+D/b))`$. The empty list suffices for the corresponding lower bound at smaller $`D`$. Finally $`\ln Y\le b\ln(\mathrm e n/b)`$ by the binary Sauer bound. Substitution proves (2).

## The prescribed central word on each multiplicative interval

For any probability law $`\nu`$ on $`\mathbb F_p`$ with nontrivial additive Fourier coefficients of magnitude at most $`\sigma`$,
```math
            \nu(B(\delta))\ \ge
               \frac1Y\left(\frac{c\delta}{\ln(2n/b)}\right)^b-\sigma.    \tag{3}
```
Indeed $`g`$ is the characteristic function of the difference of two endpoint samples. Its Fourier coefficients are nonnegative and sum to $`g(0)=1`$. Consequently its $`\nu`$-mean differs from its uniform mean by at most $`\sigma`$.

Now take the original jumps $`a_i=x^{i-1}`$ and $`n\asymp\ln p`$. Take starting frequencies uniformly in any coset of $`\langle x\rangle`$ of size at least $`p^\gamma`$, or in any segment of at least $`p^\gamma`$ distinct consecutive powers along that coset, for fixed $`\gamma>0`$. The multiplicative window bound gives $`\sigma=O_\gamma(p^{-\eta_\gamma})`$ with $`\eta_\gamma>0`$. If $`b=o(n)`$ and $`b\ln(1/\delta)=o(n)`$, the right side of (3) is $`p^{-o(1)}`$. In particular on **each** such segment at least this fraction of starting positions gives $`n`$ consecutive centered residues of magnitude at most $`p/8`$. Each gives the prescribed all-positive word for the observations $`\cos(2\pi h x^i/p)`$, $`0\le i\lt n`$. The conclusion holds even for the shrinking arc in (2). It gives the frequency of one specified word under sublinear ordinary rank and leaves the uniform lower bound on that rank open. [Exponential sums on multiplicative windows, formula (1)](multiplicative-windows-and-products-of-small-prime-cycle-frequencies.md#heat-averages-on-multiplicative-windows)
