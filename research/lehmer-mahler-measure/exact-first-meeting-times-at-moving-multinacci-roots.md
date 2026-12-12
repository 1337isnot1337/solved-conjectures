# Exact first-meeting times at moving multinacci roots

For $`d\ge2`$ let $`P_d(T)=T^d-\sum_{i=0}^{d-1}T^i`$ and let $`\beta_d\in(1,2)`$ be its positive root. Two independent fair binary walks start at zero modulo $`p`$ with arrows $`z\mapsto xz`$ and $`z\mapsto xz+1`$. Let $`f_n(x)`$ be the probability of their first meeting after time zero occurring at $`n`$. The difference digits $`-1,0,1`$ have probabilities $`1/4,1/2,1/4`$.

If $`P_d(x)=0\bmod p`$ and $`\beta_d^n(6d)^{d-1}<p`$, then $`f_1=1/2`$ and for $`n\ge2`$

```math
 f_n(x)=
 \begin{cases}
   \dfrac14(2/4^d)^j,& n=1+jd,\quad j\ge1,
   \\ 0,& d\nmid(n-1).
 \end{cases}                                                        \tag{1}
```

The same formula holds at $`-x,x^{-1},-x^{-1}`$. At $`n=\lceil\log_2p\rceil`$ it suffices to assume

```math
          n\,2^{-d-1}>(d-1)\ln(6d)+\ln2.                           \tag{2}
```

This permits $`d`$ to grow, for instance up to $`\log_2 n-\log_2\ln n-\log_2\ln\ln n-C`$ for a sufficiently large absolute $`C`$ and large $`n`$. Every reduction in (2) satisfies $`f_n(x)\ll p^{-3/2}`$, with an absolute constant. Along growing degrees its nonzero values are $`p^{-2+o(1)}`$. For each fixed $`d`$, a positive proportion of the primes in every large dyad have a reduction of order greater than $`\sqrt p`$. In dyads starting at $`2^{jd}`$ these high-order marks realize the positive value in (1). The multinacci family includes the tribonacci example in the odd-part comparison. [High-order reductions of a fixed unit](when-small-strongly-connected-affine-graphs-lift-to-characteristic-zero.md#the-exact-limit-at-fixed-reductions-and-over-high-order-marks) · [The tribonacci endpoint orientations](when-the-odd-part-misses-the-first-meeting-of-two-binary-walks.md#what-observations-near-the-two-ends-can-measure)

## The strict excursions over the reals

The positive root is unique because $`\sum_{j=1}^d\beta^{-j}=1`$ has one solution in $`(1,2)`$. Write $`\beta=\beta_d`$ and $`B=1/(\beta-1)`$. A real state $`z`$ that can still return to zero in finitely many difference steps satisfies $`|z|<B`$ by summing the remaining discounted digits. Starting from $`+1`$, after $`i`$ successive negative digits the state is

```math
                   z_i=\sum_{h=1}^{d-i}\beta^{-h},
                    \qquad 0\le i\le d-1.                            \tag{3}
```

For $`i\le d-2`$, $`\beta z_i\ge1+1/\beta\ge B`$ because $`\beta\ge\beta_2=(1+\sqrt5)/2`$. Only the negative digit stays in the open interval. At $`z_{d-1}=1/\beta`$ a negative digit reaches zero and a zero digit returns to $`+1`$. A positive digit goes to two, outside the interval. Reflection gives the paths from $`-1`$. To return for the first time at $`n\ge2`$, either first orientation is possible. There must be $`j`$ blocks of $`d-1`$ forced digits and one further digit, with a zero at the end of each block except the last. The last digit has the opposite sign to the first. The probability is $`\tfrac12(1/4)^{j(d-1)}(1/2)^{j-1}(1/4)`$, proving the native formula. In particular, its exponent per step on admissible lengths tends to $`(2-1/d)\ln2`$.

This one-sided property characterizes the multinacci bases among all $`\beta\in(1,2)`$ for which the greedy binary expansion of one is finite (simple Parry bases). To see the converse, write that expansion as $`a_1\cdots a_b`$, extended by zeros. Its successive greedy remainders $`r_j=\sum_{i\ge1}a_{j+i}\beta^{-i}`$ lie strictly between zero and one for $`1\le j<b`$. If some internal digit $`a_j=0`$, start at $`+1`$ and follow the greedy steps $`-a_i`$ up to index $`j-1`$. Use $`-1`$ at index $`j`$ in place of zero. The new state is $`r_j-1<0`$, reached without visiting zero. Complete the path using the finite signed digits $`a_i-a_{j+i}`$, whose discounted sum equals $`1-r_j`$. Stopping at the first subsequent zero gives a strict excursion that visits both signs. If no such digit occurs the expansion consists entirely of ones and (3) applies.

In fact the completion ends with digit $`+1`$, giving the opposite terminal orientation to the greedy excursion. After its $`i`$-th step its state is $`r_{j+i}-r_i`$, where $`r_l=0`$ for $`l\ge b`$. The positive remainders are distinct because their remaining times to zero under the deterministic greedy map differ. Thus the completion stays nonzero until $`i=b`$ and its last digit is $`a_b-a_{j+b}=1`$. Among simple Parry bases, having opposite first and last nonzero digits on every strict excursion is therefore also equivalent to being multinacci. If $`b/\gcd(b,j)`$ is odd, the two orientations occur even at the same length $`1+\mathop{\mathrm{lcm}}(b,b+j)`$. Concatenate strict excursions by overlapping their last and first sites and choosing the sign of the second word to cancel the overlapped digits. In ascending powers every strict partial sum before the overlap belongs to the first word, and afterwards it is a shifted strict partial sum of the second word. Reversing a strict zero word preserves strictness between the ascending and forward conventions. Under this operation length minus one adds, and minus the ratio of last sign to first sign multiplies. Use $`(b+j)/\gcd(b,j)`$ copies of the greedy excursion and, separately, $`b/\gcd(b,j)`$ copies of the crossing excursion.

## Transfer at every reduction

The identity $`(T-1)P_d(T)=T^d(T-2)+1`$ shows that all other roots of $`P_d`$ have modulus less than one. Indeed on $`|T|=1+\eta`$ for sufficiently small positive $`\eta`$ we have $`|T^d(2-T)|\ge(1+\eta)^d(1-\eta)>1`$. Rouché's theorem counts $`d`$ roots of $`T^d(2-T)-1`$ inside this circle, including one at unity, and leaves its root $`\beta`$ outside. On the unit circle the only possible root is one, since $`|2-T|=1`$ there only at $`T=1`$. Also $`P_d(1)=1-d`$. The monic integral polynomial $`P_d`$ is irreducible: a nonconstant monic factor missing its sole expanding root would have a nonzero integral constant coefficient of absolute value strictly less than one.

For any other root $`z`$, put $`r=|z|<1`$. The identities $`r^d|2-z|=1`$ and $`|2-z|^2-1=1-r^2+2|1-z|^2`$ give

```math
 d(1-r)\ge 1-r^d
   =\frac{|2-z|^2-1}{|2-z|(|2-z|+1)}
   \ge \frac{|1-z|^2}{6}.                                         \tag{4}
```

Thus the product of $`(1-|z|)^{-1}`$ over the contracting roots is at most $`(6d)^{d-1}(\beta-1)^2/(d-1)^2`$, using $`|P_d(1)|=d-1`$. A signed polynomial $`G`$ of degree less than $`n`$ has $`|G(z)|\le(1-|z|)^{-1}`$ there and $`|G(\beta)|\le\beta^n/(\beta-1)`$. Consequently,

```math
                      |N(G(\beta))|\le \beta^n(6d)^{d-1}.          \tag{5}
```

If $`G(x)=0\bmod p`$ then its integral norm is divisible by $`p`$. Under the stated threshold every modular signed return is native, simultaneously for all words and all their prefixes. Native equalities always specialize, so strict first meetings agree in both directions. Since $`2-\beta=\beta^{-d}\ge2^{-d}`$, we have $`\ln2-\ln\beta\ge2^{-d-1}`$. Also $`n\ln2\le\ln p+\ln2`$ at the specified width, proving (2). Negating the multiplier preserves each zero condition by alternating the digit signs. For inversion, reversing digits preserves ordinary return probabilities. The renewal identity $`u_n=\sum_{i=1}^n f_i u_{n-i}`$ with $`u_0=1`$ then preserves first-return probabilities as well.

## A simultaneous bound for larger degrees

Fix $`0<\theta<1/2`$ and $`0<a<1-2\theta`$. Outside at most $`X^{2\theta+a+o(1)}`$ primes in $`(X,2X]`$, **every** marked root of **every** $`P_d`$ with $`2\le d\le X^\theta`$ satisfies $`f_{\lceil\log_2p\rceil}(x)\ll p^{-a}`$. Negatives and reciprocals are again included. If a prescribed $`D(X)=X^{o(1)}`$ replaces $`X^\theta`$, then simultaneously through degree $`D(X)`$ one has $`f_{\lceil\log_2p\rceil}(x)\le p^{-1+o(1)}`$ outside $`o(X/\ln X)`$ primes per dyad.

For each possible width $`n`$ in the dyad, sample its random difference word, with terminal polynomial $`G`$. A modular first return with $`G(\beta_d)=0`$ is a native first return, since all strict modular prefixes are nonzero natively. All other modular first returns have $`G(\beta_d)\ne0`$. For a fixed such word and each marked root $`x`$ of $`P_d`$ also satisfying $`G(x)=0\bmod p`$, the integer resultant loses a factor $`p`$. More precisely, multiplication by $`G`$ on $`\mathbb Z[T]/(P_d)`$ has nonzero determinant $`N(G(\beta_d))`$, and its nullity modulo $`p`$ is at least the number of distinct common roots. The Smith normal form charges each marked root separately, even at ramified primes. The elementary bound $`|N(G(\beta_d))|\le n^d2^n`$, valid by the conjugate moduli, now gives

```math
 \sum_{X\lt p\le2X}\ \sum_{\substack{x\in\mathbb F_p\\P_d(x)=0}}
       \big(f_n(x)-f_n(\beta_d)\big)_+
         \le \frac{d\ln n+n\ln2}{\ln X}.                            \tag{6}
```

Here the first-return probability at $`\beta_d`$ is the native one, given by (1) for all widths regardless of $`p`$. Summing over $`2\le d\le D`$ and both possible widths costs $`O(D+D^2\ln n/\ln X)`$. Markov's inequality at threshold $`X^{-a}`$ proves the first assertion. For subpower $`D`$, the total cost is $`X^{o(1)}`$. Taking threshold $`(\ln X)^2(D+D^2\ln(2n)/\ln X)/X`$ gives the second assertion.
