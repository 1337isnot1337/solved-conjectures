# How much binary growth survives prescribing integer moments?

For a prime $`p`$ and $`x\in\mathbb F_p^\times`$ let $`Z_n=\sum_{i=0}^{n-1}B_ix^i`$ for independent fair bits. Write $`Y_n(x)`$ for its support size, $`h_n(x)`$ for its Shannon entropy in nats, and $`E_n(x)=-\ln\max_z\Pr(Z_n=z)`$. On a block of $`W`$ bits, prescribe the integer observations
```math
 M_j=\sum_{i=0}^{W-1}\binom ij B_i,\qquad 0\le j\lt d .
```
The central target is $`M_j=\tfrac12\binom W{j+1}`$ for every $`j`$. Block indices restart at zero. The endpoint always uses the original successive powers and the original positions of the blocks.

## The exact center at growing order

Take $`d\ge1`$, $`W=2^d b`$ with $`b\ge1`$, and partition the first $`tW`$ sites into $`t=\lfloor n/W\rfloor`$ blocks. Let $`\mathcal C`$ mean that all $`t`$ blocks realize the exact central target, leaving the remaining bits fair. With an absolute constant, every prime and multiplier satisfy
```math
 -\ln\max_z\Pr(Z_n=z\mid\mathcal C)
 \ \ge\ E_n(x)-O\!\left(t\,2^d\ln(2b)\right).                         \tag{1}
```
In particular choose one block of width $`2^d\lfloor n/2^d\rfloor`$. The loss is $`o(E_n)`$ whenever $`2^d\ln(2+n/2^d)=o(E_n)`$. This conclusion concerns the uniform distribution on the entire specified fiber. For example, take $`n=\lceil C\ln p\rceil`$ and $`\mathop{\mathrm{ord}}_p x\ge\kappa n`$ for fixed $`C,\kappa>0`$. The ordinary all-prime estimate gives $`E_n\gg_{C,\kappa}n(\ln\ln n/\ln n)^3`$. Thus for every $`2^d\le n/(\ln n)^3`$ the centered min-entropy is at least $`(1-o(1))E_n`$, uniformly at every sufficiently large prime. [Ordinary min-entropy at logarithmic width](certifying-ordinary-binary-growth-by-digit-tests-on-the-original-powers.md)

To prove (1), write $`P_d(W)`$ for the central probability. In signed digits $`2B_i-1`$ all the required moments vanish. On two independent halves of width $`u`$ require centering through index $`d-2`$. By the binomial translation identity, the sole remaining condition at width $`2u`$ is that their two signed moments at index $`d-1`$ sum to zero. These have the same symmetric conditional law with at most $`1+2\binom ud`$ values. Its collision probability is at least the reciprocal of this number. With $`P_0(b)=1`$ this gives
```math
 -\ln P_d(2^db)
 \le \sum_{j=1}^d 2^{d-j}\ln\!\left(1+2\binom{2^{j-1}b}{j}\right)
 \ll 2^d\ln(2b).
```
The last bound follows by summing $`2^{-j}j(\ln(2b)+j)`$. Blocks are independent, and conditioning can increase any endpoint atom by at most $`P_d(W)^{-t}`$. For fixed $`d`$ the sharper Freiman–Litsyn formula gives loss $`t(\tfrac12d^2\ln W+O_d(1))`$ when the admissible block length tends to infinity. [Freiman and Litsyn, Theorem 1](https://doi.org/10.1109/18.782100)

For comparison, without prescribing the target, the number of possible block signatures is at most $`D=\prod_{j<d}(1+\binom W{j+1})`$. For any signature $`a`$ of the $`t`$ blocks, $`\max_z\Pr(Z_n=z,a)\le e^{-E_n}`$. Consequently the mean optimal guessing probability after observing all signatures is at most $`D^t e^{-E_n}`$. The same bound holds conditioned on the most probable signature, which can be fixed independently of $`p,x`$. With probability at least $`1-\delta`$ the conditional guessing probability is at most $`D^t e^{-E_n}/\delta`$. A single full window thus preserves min-entropy up to $`O(d^2\ln(2n))`$ at the most probable signature. Formula (1) identifies a specific central signature.

## A short centered block at every high-order multiplier

Set $`L=2^d`$ and $`t=\lfloor n/L\rfloor`$ with $`L\le n`$. Let $`C_d`$ count the central words of length $`L`$, and use $`\mathcal C`$ with $`W=L`$. Write $`b_t(y)`$ for the largest number of positions in $`1,y,\ldots,y^{t-1}`$ having distinct binary subset sums. If $`\mathop{\mathrm{ord}}_p x\ge L`$, then
```math
\begin{aligned}
 |\mathop{\mathrm{supp}}(Z_n\mid\mathcal C)|&\ge Y_t(x^L)\ge Y_n(x)^{1/L}/2,
 \\ H(Z_n\mid\mathcal C)&\ge (2/C_d)h_t(x^L)
   \ge \frac{2}{L C_d}\big(h_n(x)-L\ln2\big),
 \\ \max_z\Pr(Z_n=z\mid\mathcal C)&\le(1-1/C_d)^{b_t(x^L)} .
\end{aligned}                                                            \tag{2}
```
In particular, for each fixed $`d`$ the centrally restricted support grows at positive exponential rate along exactly those eligible sequences where the ordinary support does. This compares the two supports at the same multiplier and width.

The classical Thue–Morse polynomial $`J(T)=\prod_{j<d}(1-T^{2^j})`$ has coefficients $`\pm1`$ on all $`L`$ sites and is divisible by $`(T-1)^d`$. Its positive and negative positions define two complementary central words. Their endpoint difference at $`x`$ is $`J(x)\ne0`$ by the order hypothesis. Choosing freely between them on every block gives a translate of $`J(x)S_t(x^L)`$, where $`S_t`$ is the ordinary binary support. To compare with $`n`$, split the powers into residues modulo $`L`$. Each residue uses at most $`t+1`$ bits. One extra bit doubles the support at most and adds at most $`\ln2`$ entropy. [Buhler, Golan, Pratt and Wagon on equipowerful partitions](https://arxiv.org/pdf/1912.03491#page=3)

Under the central law the complete blocks are independent and uniform on their $`C_d`$ possibilities. Reveal whether each block lies in the two-word pair and reveal every other block value and the unused bits. The remaining switches are independent fair bits on a random subset of the $`t`$ sites with inclusion probability $`2/C_d`$. For any ordered list of independent summands the entropy gained at a retained site is at least its gain after all earlier sites, since adding independent noise decreases its information. Taking expectations proves the Shannon inequality. On any fixed dissociated sublist of size $`b_t(x^L)`$, also reveal the switches outside the sublist. Each active position then halves the conditional peak. Averaging gives the last line of (2). Without conditioning on the center, the same reveal argument bounds the mean optimal guess after observing all block moments by $`(1-2^{-L})^{b_t(x^L)}`$, since the pair now occurs with probability $`2^{1-L}`$.

There is a classical restriction on how short the blocks can be. A centered word gives a Littlewood polynomial $`S`$ with $`(T-1)^d\mid S`$. For any odd prime $`\ell\nmid W`$, the polynomial $`\Phi_\ell`$ cannot divide $`S`$, since modulo two $`S=(T^W-1)/(T-1)`$. At a primitive $`\ell`$th root $`\zeta`$, the norm of $`S(\zeta)`$ is therefore a nonzero integer divisible by $`\ell^d`$ and has magnitude at most $`W^{\ell-1}`$. At dyadic widths this gives $`W\ge3^{d/2}`$. In general Boyd's bound gives $`\ln W\gg\sqrt{d\ln(2d)}`$. [Boyd, Theorems 1 and 2](https://doi.org/10.1090/S0025-5718-97-00892-2)

## Why the prime assumption matters for detecting a geometric sum from its moments

For an odd prime $`\ell`$ and $`d>2`$, take modulus $`M=\ell^d`$, multiplier $`x=1+\ell`$, and $`n=\lceil\log_2 M\rceil`$. The order is $`\ell^{d-1}>\sqrt M`$ by the binomial expansion at successive powers of $`\ell`$. Suppose $`n^d<\ell`$. For every signed word difference $`G`$ of width $`n`$,
```math
 G(x)=0\bmod M\quad\Longleftrightarrow\quad (T-1)^d\mid G(T)
                  \quad\text{in }\mathbb Z[T].                         \tag{3}
```
Indeed $`G(1+\ell)=\sum_j c_j\ell^j`$ where the first $`d`$ integer coefficients have magnitude at most $`\binom n{j+1}\le n^d<\ell`$. Reduction modulo successive powers of $`\ell`$ forces these coefficients to vanish in order. They are precisely the differences of the binomial moments. Any $`d`$ positions have independent moment vectors over $`\mathbb Q`$ by the Vandermonde determinant, yet $`\ln Y_n\le O(d^2\ln(2n))`$. Choosing $`d\to\infty`$ and then $`\ell`$ sufficiently large makes this $`o(n)`$. On these composite cycles the full moment vector determines the endpoint, including on a centered block occupying the entire window whenever its length is admissible. Over prime fields (2) bounds the growth retained by the centered block construction in terms of the growth already present in the ordinary power sums.
