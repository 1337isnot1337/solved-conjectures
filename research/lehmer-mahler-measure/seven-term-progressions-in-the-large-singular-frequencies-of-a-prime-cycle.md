# Seven-term progressions in the large singular frequencies of a prime cycle

Fix a prime $`p>7`$, a nonzero multiplier $`x`$ and a width $`t\ge1`$. Write $`e(v)=e^{2\pi i v}`$ and put $`s(h)=2^{-t}\prod_{i<t}|1+e(hx^i/p)|`$, the time-$`t`$ singular value of the fair binary affine walk at frequency $`h`$. Let $`T=\{h\ne0:s(h)\ge2^{-t/2}\}`$. Let $`D_L`$ consist of the nonzero directions $`a`$ for which some translate $`h+[0,L-1]a`$ lies entirely in $`T`$. Denote the binary collision probability by $`J=p^{-1}\sum_hs(h)^2`$ and the maximum number of dissociated sites among the $`t`$ powers by $`b`$.

There is an absolute $`c>0`$ such that at every sufficiently large prime, for every $`x,t`$,

```math
              J^4-2^{-t}-p^{-1}
              \ \le\ \frac{|D_7|}{p}\ \le\ e^{-cb}.                   \tag{1}
```

Seven is the least length giving the uniform exponential upper bound in (1). The last section constructs fully dissociated power lists for which almost every direction supports six terms. Consequently at $`t\asymp\ln p`$, exponential sparsity of these directions is equivalent to exponential cardinality of the binary sumset $`Y`$, with adjusted positive exponents. Indeed $`J\ge1/|Y|`$ gives one implication. For the other use $`|Y|\le\sum_{j\le b}\binom tj`$, the Sauer–Shelah bound for lexicographically first binary representatives. Both implications are pointwise in the mark, preserving any allowed exceptional-prime count. [Binary representatives and dissociation](which-graph-measures-growth-of-binary-sums-in-a-prime-cycle.md#one-return-probability-at-exactly-the-word-length)

For the lower bound put $`F=s^2`$. Its Fourier coefficients are the nonnegative probabilities of differences of two fair binary sums, and its constant coefficient is $`J`$. Orthogonality gives $`\mathbb E_a\prod_{j\in\{1,3,5,7\}}F(ja/2)\ge J^4`$. If $`a\ne0`$ and all four sites qualify, evenness of $`s`$ puts the seven terms beginning at $`-5a/2`$ in $`T`$. Outside that event the product is at most $`2^{-t}`$ for $`a\ne0`$. Discarding $`a=0`$ proves (1)'s lower bound. If frequency zero is allowed in the tail, the centered progression from $`-3a`$ to $`3a`$ improves $`J^4`$ to $`J^3`$.

## A uniform bound over starting frequencies

For $`0\le m\le7`$ put $`C_m(v)=\sum_{|I|=m}e(v\sum_{j\in I}j)`$, summing over subsets of $`\{0,\ldots,6\}`$. Taking coefficients of $`\prod_{j=0}^6(1+z e(jv))`$ gives, simultaneously for all real $`y`$,

```math
 \frac17\sum_{j=0}^6\ln|1+e(y+jv)|
       \le W(v)=\frac17\ln\sum_{m=0}^7|C_m(v)|,\qquad
                        \int_0^1 W(v)\,dv<\frac{\ln2}{2}.              \tag{2}
```

We verify the strict numerical inequality below. If $`a\in D_7`$, apply (2) separately at sites $`v=ax^i/p`$, $`y=h x^i/p`$. Each of the seven full products meets its threshold. It follows that $`t^{-1}\sum_{i<t}W(ax^i/p)\ge(\ln2)/2`$.

The continuous even function $`W`$ admits uniform approximation by a fixed real cosine polynomial to less than one quarter of the strict gap in (2). Hence for every such direction the nonconstant part of that polynomial has site average at least half the gap. At uniform $`a`$, every nonzero harmonic $`k\bmod p`$ has
$`\mathbb E_a\exp(u t^{-1}\sum_{i<t}\cos(2\pi k ax^i/p))\le\exp(u^2/b)`$ for all real $`u`$. This follows by applying the chord bound for the exponential on every translated and clipped copy of a dissociated mask, then Hölder. For $`p`$ greater than the fixed polynomial degree, every nonconstant harmonic qualifies. Convexity of the exponential with weights proportional to the absolute cosine coefficients gives the same bound with $`u`$ multiplied by their fixed sum. Chernoff gives (1). [Single-harmonic moment bound (2)](how-many-singular-values-of-the-forward-affine-walk-can-be-large.md#exponential-moments-of-a-bounded-approximation)

### Checking the circle integral

Partition the circle into intervals $`I_i=[i/64,(i+1)/64]`$. Let $`c_{m,j}`$ count the $`m`$-subsets with index sum $`j`$. Complementation gives $`|C_m|=|C_{7-m}|`$. By Jensen and Cauchy–Schwarz, the mean of $`W`$ on $`I_i`$ is at most $`(\ln R_i)/7`$, where

```math
 R_i=2\sum_{m=0}^{3}\left(\sum_{j,k}c_{m,j}c_{m,k}B_i(|j-k|)\right)^{1/2},
 \qquad B_i(0)=1,\qquad
 B_i(d)=\frac {32}{\pi d}
  \left(\sin\frac{\pi(i+1)d}{32}-\sin\frac{\pi i d}{32}\right)
 \quad(d\ge1).
```

Evenness leaves $`0\le i<32`$. In order, upper bounds on $`100R_i`$ are

```text
12658 11835 10322 8357 6227 4212 2529 1297 533 306 412 571 706 821 892 860
  707   458   313  560  745  830  891  855 731 562 433 299 618 1020 1366 1565
```

Their product is less than $`100^{32}2^{112}`$, proving (2). The following rounding rules reproduce the table with rational arithmetic. Use $`\pi_0=31415926536/10^{10}`$, within $`10^{-10}`$ of $`\pi`$ by Machin's formula and the alternating arctangent series. Reduce each sine index modulo 64 into $`[-32,31]`$, substitute $`\pi_0`$, take its Taylor polynomial through degree 23, and round down to $`10^{-10}`$. The error per sine is below $`3\cdot10^{-10}`$, since the argument magnitude is at most $`\pi_0`$ and the Taylor error is at most $`\pi_0^{25}/25!`$. With these sines and $`\pi_0`$ in the denominator, add $`10^{-7}`$ to each $`B_i(d)`$ for $`d>0`$ to obtain an upper bound. Replace each square root by $`10^{-4}(\lfloor10^4\sqrt{\cdot}\rfloor+1)`$ and take the ceiling of $`100R_i`$.

## Six terms can occur in almost every direction

Take the fixed integer $`D=10^6`$, let $`x=D\bmod p`$ and put $`t=\lfloor\ln p/(3\ln D)\rfloor`$. At every sufficiently large prime its order is at least $`3t`$ since $`p\mid D^q-1`$ implies $`D^q>p`$. All $`2^t`$ binary sums are distinct integers below $`p`$. Nevertheless $`|D_6|/p\to1`$, and the same holds at every smaller positive length by taking a subprogression.

Write $`g(v)=\ln|1+e(v)|`$. For $`v\in[0,1/2]`$, take $`i=\min(19,\lfloor40v\rfloor)`$ and set $`y=\sigma m_i/40-5v/2`$ with an equally likely sign $`\sigma=\pm1`$. For $`v>1/2`$, use the rule for $`1-v`$ and negate $`y`$. The twenty integers $`m_i`$, in order, are

```text
0 0 0 0 0 0 0 5 11 20 20 20 20 20 7 6 0 0 0 0
```

For every $`0\le k\le5`$, the circle mean of $`f_k(v)=\mathbb E[g(y+kv)\mid v]`$ exceeds $`\ln(1.415)>(\ln2)/2+0.0005`$. To verify this, pair positions $`k,5-k`$ and put $`q=|2k-5|\in\{5,3,1\}`$. By evenness the two signs give the two scores with arguments $`m_i/40\pm qv/2`$. Neither crosses a pole on its bin: for each $`i`$ and $`\epsilon=\pm1`$ the integers $`\lfloor(2m_i+\epsilon qi+40)/80\rfloor`$ and $`\lfloor(2m_i+\epsilon q(i+1)+40)/80\rfloor`$ agree. For $`q=5,3,1`$ the respective minimum endpoint distances to a pole are $`5/80,4/80,9/80`$. The same minima bound the distances throughout the bins.

Concavity of each branch of $`g`$ gives a lower integral from the endpoint chords. For $`z=(22/7)\mathop{\mathrm{dist}}(u,\mathbb Z)`$, put $`A(u)=\lfloor1000(2-z^2+z^4/12-z^6/360)\rfloor`$. The cosine Taylor inequality and $`\pi<22/7`$ give $`A(u)/1000\le2|\cos(\pi u)|`$. For the twenty bins, the two endpoints and the two signs, all 80 chord weights are equal after reflection. Direct integer products give

```math
 \prod_{i=0}^{19}\ \prod_{j\in\{i,i+1\}}\ \prod_{\epsilon=\pm1}
      A\!\left(\frac{2m_i+\epsilon qj}{80}\right)
 >
 \begin{cases}
 1420^{80} & q=5,
 \\1419^{80} & q=3,
 \\1415^{80} & q=1 .
 \end{cases}
```

Taking logarithms proves the mean bound. For uniform $`a\in\mathbb F_p`$ the site averages of each $`f_k(D^i a/p)`$ converge in probability to its circle mean. Indeed couple $`a=\lfloor pU\rfloor`$ to uniform $`U\in[0,1)`$. The circular errors after $`i<t`$ dilations are at most $`D^t/p\le p^{-2/3}`$, and the probability of encountering any bin boundary within this distance at any site is $`O(tp^{-2/3})`$. Away from the finitely many boundaries the score functions are Lipschitz. Circle multiplication by $`D`$ is ergodic for Lebesgue measure, giving convergence of its time averages. Equivalently, each fixed nonconstant Fourier mode has mean-square time average $`1/t`$ by orthogonality, and trigonometric approximation gives the result for these bounded functions.

For a direction with all six mean scores close to these limits, choose the signs independently at the sites. Each score is bounded, so its time average has conditional variance $`O(1/t)`$. With positive probability all six averages exceed $`(\ln2)/2+0.0003`$. Call the chosen starting phases $`y_i`$. Prescribe the $`(i+1)`$st base-$`D`$ digit of a real number to be $`\lfloor D\{y_i\}\rfloor`$ for each $`0\le i<t`$. Its $`i`$th iterate then agrees with $`y_i`$ to within $`1/D`$. The digit interval of length $`D^{-t}`$ contains more than six interior grid points $`h/p`$ for large $`p`$. Choose one avoiding $`h+ka=0`$ for all six indices. Each score changes by at most $`25/D`$ per site, since $`|g'|<25`$ within $`1/D`$ of the allowed phases. All six singular values meet their threshold. The eligible directions have density tending to one, proving the sharpness of length seven in (1).
