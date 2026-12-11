# Fourier estimates for the three fixed primes

These estimates feed into [the counting proof](README.md). The [finite check](verify.py) uses ball arithmetic. Put $e(t)=\exp(2\pi i t)$.

## Decay in base 7

Write $\nu'$ for any of the septenary laws of Section 2, including any one fixed digit. If $1\le T\le C7^L$, then for every real interval $I$ of length $T$,
```math
\int_I|\widehat{\nu'}(\xi)|\,d\xi\ll_C T^{1/2}.
\tag{5}
```

Indeed the absolute transform is a product over $j=1,\ldots,L$ of
```math
\phi(\xi/7^j),\qquad
\phi(t)=|2\cos(3\pi t)+3\cos(\pi t)|/5.
```
A fixed digit replaces its factor by 1. Drop factors beyond $r=\min(L,\lfloor\log_7 T\rfloor)$. The retained product has period $7^r$. Its period mean is the integral over $[0,1]$ of the iterated operator
```math
(\mathcal T f)(t)=\frac17\sum_{q=0}^6\phi((t+q)/7)f((t+q)/7)
```
applied to 1, replacing $\phi$ by 1 in at most one step. This follows by the change of variable $\xi=7^r x$ and successive averaging over inverse images of multiplication by 7 modulo one.

For an upper step function on the 256 equal subintervals of $[0,1]$, the verifier maps input cell $i$ and branch $q$ to cell $\lfloor(i+256q)/7\rfloor$. These closed cells cover endpoints too. It replaces $\phi$ by its midpoint value on the branch image plus $9\pi/(70\cdot256)$, valid by the Lipschitz bound $9\pi/5$. The resulting positive matrix $M$ satisfies
```math
a=M^6\mathbf1>0,\qquad Ma\le 0.3691a\lt 7^{-1/2}a
```
by the ball calculation. Hence $`\|\mathcal T^i1\|_\infty\ll 7^{-i/2}`$ for all $i$. A single replacement costs a bounded factor by splitting the product there. Cover $I$ by boundedly many periods to get (5).

## The two carry laws

For $p=3,5$ put $h=(p-1)/2$. Start at the right of a word of $N$ digits with the state $s_{N+1}=1$. Moving left, given $b=s_{i+1}$ draw digit $x_i$ according to row $b$ below and set $`s_i=1_{\{x_i+b>h\}}`$. Rows start at zero and each entry is divided by one million.

| Base | Incoming 0 | Incoming 1 |
| --- | --- | --- |
| 3 | 434334, 434334, 131332 | 599304, 200348, 200348 |
| 5 | 254741, 338679, 254741, 75920, 75919 | 346440, 346445, 115842, 75431, 115842 |

A suffix that is strictly smaller than the string of $h$ digits guarantees no carry, even after appending arbitrary digits. This is exactly the event $s_i=0$. The boundary 1 counts all ties as possible carries.

Let $P(x\mid b)$ denote the row entries, $q_b=\sum_{x+b>h} P(x\mid b)$ and $\mu=q_0/(1+q_0-q_1)$. The induced transition on the probability of state 1 has slope $q_1-q_0$ of magnitude less than $1/2$. The mean fraction of $s_i=0$ is $1-\mu+O(1/N)$ with $\mu<0.1798$. Write $W(x)$ for the word law and use base-$`p`$ entropy. We need
```math
Q(k)=\left|p^{-N/2}\sum_{x=0}^{p^N-1}\sqrt{W(x)}\,e(-kx/p^N)\right|^2,\qquad
\mathop{\mathrm{Ent}}_p Q\le d_pN+O(1),
\tag{6}
```
where $d_3=0.2682$ and $d_5=0.2297$. The word and its integer value are identified. The following specializes the [matrix and interpolation proof for the two-factor law](../../erdos-400-factorial-excess/two-factors/entropy.md). No averaging over random target digits is used here.

### Prediction cost

Use balanced labels $`j_i\in\{0,\ldots,p-1\}`$, with actual digit $j_i-h$, least significant first in the frequency $k$. Set $u_0=0$, $u_i=(u_{i-1}+j_i-h)/p$. Define
```math
B(v)_{sb}=\sum_{x=0}^{p-1}1_{\{s=1_{\{x+b>h\}}\}}
\sqrt{P(x\mid b)/p}\,e(-xv),\qquad D=\mathop{\mathrm{diag}}(1-\mu,\mu).
```
The amplitude in (6) is $`\mathbf1^* B(u_1)\cdots B(u_N)e_1`$, with $e_1$ the state-1 column. Orthogonality gives
```math
(\mathcal L F)(u)=\sum_{j=0}^{p-1} B(v_j) F(v_j) B(v_j)^*,
\qquad v_j=(u+j-h)/p,\qquad \mathcal L D=D.
```
Indeed on constant diagonal inputs the operator applies the state transition and keeps the matrix diagonal. In the expansion, summing the $p$ labels kills pairs of unequal digits. The map is positive.

Take $m=4$ for 3 and $m=3$ for 5. The [ternary](code3.txt) and [quinary](code5.txt) tables give probability predictors for the last label in a word of $m$ frequency labels, given its first $m-1$. Divide each row by its sum, using zero-based row index $\sum_{i=1}^{m-1}j_ip^{i-1}$ and column $j_m$. Write $c$ for the negative base-$`p`$ logarithm of the resulting entry. All costs are between 0 and 8. With $u_0=u$ and $A=B(u_1)\cdots B(u_m)$ put
```math
F(u)=\sum_{j_1,\ldots,j_m} c(j_1,\ldots,j_m) A D A^*.
```

The expected prediction cost at position $n+m$ equals
```math
\mathbf1^*(\mathcal L^n F)(0)\mathbf1+O(2^{-(N-n-m)}).
```
To see this, sum the later labels first. The resulting diagonal state is the distribution after $N-n-m$ physical transitions from state 1. Replacing it by stationarity changes the bounded-cost expectation by the stated amount, by the slope bound and Parseval for either boundary. Summing the first $n$ labels now gives the formula. Conditional entropy is at most expected prediction cost. By the chain rule it suffices to check $\mathcal L^{16} F\preceq d_pD$ throughout $[-1/2,1/2]$, since then positivity gives the inequality at every later step. The initial bounded number of labels and the geometric error cost $O(1)$ in total.

### Finite verification

Use the supremum of $`|z^*F(u)z|/(z^*Dz)`$ over the interval and nonzero $z$. The operator $\mathcal L$ is a contraction for this norm. Just as in [the derivative estimate (E6)](../../erdos-400-factorial-excess/two-factors/entropy.md), the order-$`s`$ derivative of every $\mathcal L^j F$ has norm at most $8(2\pi)^s$. For a word of length $j+m$ the amplitudes are a unitary Fourier transform with input phase $e(u(1/2-x/p^{j+m}))$ after centering. The input also has factors $\sqrt{W(x)}$ and $\overline{z_{s_1(x)}}$ with the stationary right boundary averaged outside the square. Its derivative of order $i$ has norm at most $\pi^i$ times the undifferentiated norm. Apply Leibniz to the cost-weighted quadratic form and use stationarity.

Interpolate at the 32 roots of $T_{32}(2u)$, where $T_{32}$ is the Chebyshev polynomial. The exact-function interpolation remainder in that norm is at most $E=16(\pi/2)^{32}/32!$ by the monic node polynomial bound $2^{1-64}$. The cardinal polynomials have absolute sum below 8 by discrete cosine orthogonality, as in the linked interpolation argument. Interpolating $F$ and after each of 16 applications of $\mathcal L$ therefore accumulates error at most $E\sum_{i=0}^{16}8^i<10^{-10}$.

At the final nodes the entrywise absolute discrepancy from $c_pD$ and resulting upper bound satisfy the following strict estimates.

| Base | $c_p$ | Node error below | Entropy rate below |
| --- | --- | --- | --- |
| 3 | 0.267816 | $1.27\cdot10^{-8}$ | 0.267818 |
| 5 | 0.229242 | $1.27\cdot10^{-7}$ | 0.229255 |

The conversion costs factors of 2 from entries to operator norm, 6 since $D\succeq I_2/6$, and 8 from the cardinal polynomials, followed by the interpolation allowance above. This proves (6).

## Compression with the fixed reference word

We explain the application of the [Fourier compression argument](../../erdos-400-factorial-excess/two-factors/compression.md) to (6). In that argument take the one-word score to be the fraction of **safe** suffixes, $s_i=0$. It lies in $[0,1]$ and its expectation exceeds $1-0.1798-O(1/N)$. We only use the deterministic estimates on this word. The input inequality (6) already holds without randomizing the reference.

Put $M=p^N$ and make the square root of the density a step function on the $M$ cells, with values $\sqrt{M W(x)}$. By integrating on cells, the squared Fourier coefficients are $Q(k\bmod M)\mathop{\mathrm{sinc}}^2(k/M)$, with $\mathop{\mathrm{sinc}}(v)=\sin(\pi v)/(\pi v)$ and continuous value at zero. The split into integer translates above a residue has bounded entropy by the inverse-square tail. Truncate at $|k|\le KM$ and normalize in $L^2$. For $K$ large, this costs arbitrarily little in $L^1$ of the squared density. The entropy of retained labels is at most $(d_p N+O(1))/(1-O(1/K))$, so it is strictly below $\beta_p N$ for $K$ large and then $N$ large.

As in the one-word approximation of the linked proof, trim the score within $2\epsilon/M$ of every cell endpoint, convolve with the Fejér kernel of order $\lceil K'M\rceil$, and subtract $\epsilon$. Take the fixed $K'$ large enough that the kernel tail outside $\epsilon/M$ has mass at most $\epsilon$. This gives a polynomial in $[-1,1]$ bounding the safe score from below under any perturbation of size $\epsilon/M$. The loss in expectation under the step density is $O(\epsilon)$ because the step density is constant on each cell. If necessary, increase $K$ before choosing $N$ to reduce its density error as well.

Use $m'=\lfloor J_p/(N+g)\rfloor$ successive groups with the first $N$ digits scored, leaving $g$ digits spare. Take $p^g>10(2K+K'+2)$ and $N$ sufficiently large compared with $g$. With $D'=p^{N+g}$, multiply the normalized amplitudes at $v,D'v,\ldots,(D')^{m'-1}v$. The labels add without overlap by the frequency cutoff, also in the square times any one score polynomial. The mean square is one and the squared Fourier coefficients have the product distribution. Let $G_p$ equal 1 minus the sum of the safe-score polynomials at these arguments times $N/J_p$. Since the approximations may be negative, this gives $0\le G_p\le 1+\epsilon$. In particular it is at most 2.

The perturbation in (1) after any of these dilations is at most $p7^{-w}/M$, within the margin once $L$ is large. Each guaranteed safe suffix is safe for the whole number. The unused digits are charged as possible carries. By factorization of the integral of the squared product times any one local score, the mean of $G_p$ under this density can be made strictly less than $0.17982$, with room to spare. Choose $\epsilon$ small, $K,K'$ large, $g$ as required and finally $N$ large, all before $L$.

For completeness, if $\pi$ is the one-group distribution of squared Fourier coefficients, keep only product labels $k_i$ satisfying for every prefix
```math
\sum_{i\lt j}-\log_p\pi(k_i)
\le\beta_p j(N+g)+\sigma L\log_p7\qquad(0\le j\le m').
```
Here indices start at zero. The discarded squared norm is $o(1)$ by the maximal inequality for centered sums of independent bounded variables, since the one-group distribution has fixed finite support on its positive entries. Normalize in $L^2$ and take the squared modulus for $W_p$. This changes the mean score by $o(1)$ in view of the bound on $G_p$.

There are at most $7^{\sigma L}(D')^{\beta_p j}$ retained prefixes of length $j$, by their probabilities. An interval of length $2R$ contains at most $O(7^{\sigma L}R^{\beta_p})$ retained frequencies. Take $j$ minimal with $(D')^j\ge R$, capped at $m'$. The uncounted higher places contribute a multiple of $(D')^j$ with only boundedly many choices when $j<m'$. For the squared modulus, sum over pairs of retained frequencies with difference in the chosen interval, using $2|ab|\le |a|^2+|b|^2$ and the unit squared norm. The same bound holds after multiplication by $G_p$ since the latter has bounded sum of absolute coefficients, being a weighted average of fixed polynomials with dilated frequencies plus a constant. All frequencies in question are $O(p^{J_p})$. This proves the claims of Section 1, including (2).
