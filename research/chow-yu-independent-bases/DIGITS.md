# A Fourier sum for independent integer bases

OpenAI Codex and Cinna Davis · [Research issue 3551](https://github.com/1337isnot1337/solved-conjectures/issues/3551)

The starting point is the use of long constant runs by [Chow and Yu, §§2–3](https://arxiv.org/pdf/2610.28839v2#page=8). When the two bases have common factors, multiplying an integer by a power of one can create an arbitrarily long string of zeros in the other. We move the window of digits past those zeros. Which prime divisor determines the length of the string can depend on both the prefix and the shift. We keep track of that choice separately for each window.

## 1. Estimate

Fix multiplicatively independent integers $`p,q\ge2`$, so no two positive powers of them agree. Write the base-$`q`$ digits of a positive integer $`n`$ from the left as $`d_1,\ldots,d_s`$ with $`d_1\ne0`$. Mark position $`i`$ if the pair $`d_i d_{i+1}`$ is neither $`00`$ nor $`(q-1)(q-1)`$. Write

```math
D_q(n,\ell)=\#\{i:1\le i\lt s-\ell,\ i\ \text{is marked}\}.
```

Thus both digits must precede the last $`\ell`$ places. Set $`D_q(0,\ell)=0`$. Dropping a final position only weakens the decay assumption used below.

**Theorem.** Fix $`B\ge1`$, $`D\ge1`$ and $`\lambda>0`$. For large $`X`$ put $`Z=\log\log X`$. Take integers $`a,b`$ and nonnegative integers $`h,\ell`$ such that

```math
\max(|a|,|b|,h)\le X^B,\qquad u=a+p^h b\ne0.
```

For any $`Y\ge\exp((\log X)/Z^D)`$ we have, uniformly,

```math
\sum_{\substack{1\le k\le 2X\\ \log (p^k|u|/q^\ell)\ge Y}}
\exp\big(-\lambda D_q(p^k|u|,\ell)\big)
\ \ll\ Y^{-\gamma/Z}
\tag{1}
```

with $`\gamma>0`$ depending only on the fixed parameters and the bases. All logarithms are natural. The cutoff measures the logarithm of the frequency **after** division by $`q^\ell`$. In particular the bound can be applied to the tail of a digit expansion after conditioning on a long prefix.

## 2. Locations of marks

Group the terms of (1) by

```math
H\le \log(n/q^\ell)\lt 2H,\qquad
n=p^k|u|,\qquad H=2^jY,\quad j\ge0.
\tag{2}
```

In a nonempty group the possible $`k`$ form an integer interval of length $`O(H)`$ and $`H\ll X^{B+1}`$. Write $`r`$ and $`s`$ for the lengths of $`n`$ in bases $`p`$ and $`q`$. Then $`r,s\ll X^{B+1}`$ and both $`r`$ and $`s-\ell`$ are at least $`c_* H`$ for a fixed $`c_*>0`$.

We use the leading-digit argument of [Stewart](https://geodesic.mathdoc.fr/item/JRAM_1980__319_152278/) and [Chow and Yu, Theorem 2.2](https://arxiv.org/pdf/2610.28839v2#page=8). Here are details for the intervals we need, including the possibility of common prime divisors.

Let $`R=\lceil C\log X\rceil`$ for a sufficiently large fixed $`C`$. If $`T\ge1`$ is an integer with $`RT\le c_*H/2`$, consider positions $`T+1,\ldots,RT`$ from the left in both bases. If in base $`p`$ they are all zero or all $`p-1`$, the same alternative in base $`q`$ is impossible. Indeed that would give positive integers $`A\le p^T`$ and $`F\le q^T`$ with

```math
|n-Ap^{r-T}|\le p^{r-RT},\qquad
|n-Fq^{s-T}|\le q^{s-RT}.
```

Use the prefix of length $`T`$, adding one if the following digits are maximal. Put $`W=(A/F)p^{r-T}q^{T-s}`$. We have $`W\ne1`$. In fact, two rows of the matrix of prime valuations of $`p,q`$ are linearly independent over the rationals. If $`W=1`$, the two valuation equations would imply $`r-T,s-T=O(T)`$, since the valuations of $`A/F`$ at these primes are $`O(T)`$. This contradicts $`r,s\ge 2RT`$ for large $`X`$.

By [Matveev’s bound as stated by Bugeaud, Mignotte and Siksek, Theorem 9.4](https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n3-p05.pdf#page=21),

```math
\log|W-1|\ge -C_1 T\log X.
```

Here the field is rational, the bases are fixed, the third number $`A/F`$ has logarithmic height $`O(T)`$ and the exponents are polynomially bounded in $`X`$. One may omit $`A/F`$ if it equals one. But the two prefix estimates give $`|W-1|\ll p^{-RT}+q^{-RT}`$, a contradiction for large enough $`C`$. In particular there is a marked position in base $`q`$ **within** the interval, using a pair of digits both in the interval.

The base-$`p`$ expansion of $`n`$ consists of constant stretches of zeros or maximal digits, interrupted by at most two strings of length $`O(\log X)`$. To see this, put $`w=\lceil\log_p(2X^B+2)\rceil`$. If $`b=0`$ or $`h\le 2w`$, the nontrailing part has length $`O(w)`$. Otherwise choose the common sign so that $`b>0`$. For $`a\ge0`$ the assertion follows by juxtaposition, while for $`a\lt0`$ use

```math
bp^h-|a|=(b-1)p^h+(p^{h-w}-1)p^w+(p^w-|a|).
```

This includes $`b=1`$. Appending $`k`$ zeros causes no difficulty.

Set $`T_0=\lceil(\log X)^3\rceil`$, $`T_j=T_0R^j`$, and use the consecutive intervals of positions $`(T_{j-1},T_j]`$ for $`1\le j\le J`$, where $`J`$ is maximal with $`T_J\le c_*H/2`$. All but $`O(1)`$ of these intervals have constant zero or maximal digits in base $`p`$. Indeed each short string intersects at most two intervals and only boundedly many transitions occur. Consequently every term of (2) satisfies

```math
D_q(n,\ell)\ge J-O(1)\gg \frac{\log H}{Z}.
\tag{3}
```

The last comparison follows from $`\log R\asymp Z`$ and $`\log H\ge(\log X)/Z^D`$. In particular the summand in (1) is at most $`H^{-\beta/Z}`$ for some fixed $`\beta>0`$.

## 3. Stripping zeros from a prefix

For a positive integer $`U`$ with $`q\nmid U`$, and integers $`0\le v\lt L`$, let

```math
w_v=\max\{j:q^j\mid p^v U\},\qquad V_v=p^v U/q^{w_v}.
```

For each prime $`r_0\mid q`$ put $`a_0=v_{r_0}(p)`$ and $`b_0=v_{r_0}(q)`$. Here $`v_{r_0}`$ denotes the usual prime valuation. Then

```math
w_v=\min_{r_0\mid q}
\left\lfloor\frac{v_{r_0}(U)+v a_0}{b_0}\right\rfloor.
\tag{4}
```

Taking a prime with $`v_{r_0}(U)\lt b_0`$ shows $`w_v\ll 1+v`$ uniformly in $`U`$.

**Separation.** If $`H`$ is sufficiently large, $`1\le L\le H`$ and $`t=\lceil 5\log H\rceil`$, each residue of $`V_v`$ modulo $`q^t`$ is attained at most $`\sum_{r_0\mid q} b_0`$ times, where the sum runs over the prime divisors of $`q`$.

Choose one minimizing prime in (4) for each $`v`$, breaking ties in a fixed order. Group the shifts by this prime and by $`v\bmod b_0`$. For $`v'=v+b_0 j`$ in the same group, $`j>0`$, one has

```math
w_{v'}-w_v=a_0 j,\qquad V_{v'}/V_v=P^j,\qquad
P=p^{b_0}/q^{a_0}.
```

This positive rational has $`r_0`$-valuation zero and differs from one by independence. Also $`0\le v_{r_0}(V_v)\lt b_0`$. We use the elementary estimate

```math
v_{r_0}(P^j-1)\le C_{p,q}+v_{r_0}(j).
```

Indeed take $`S=P^{r_0-1}`$ for an odd prime, and $`S=P^2`$ for two. Then $`S\equiv1\bmod r_0`$, even modulo four at two. The binomial expansion shows that raising to $`r_0`$ increases the valuation of the difference from one by exactly one, and raising to an exponent coprime to $`r_0`$ leaves it unchanged. Apply this to $`S^j-1`$, a multiple of $`P^j-1`$ in the rationals integral at $`r_0`$. Consequently

```math
v_{r_0}(V_{v'}-V_v)\le b_0-1+C_{p,q}+\log H/\log 2\lt b_0 t.
```

So two such shifts cannot have the same residue. This proves separation. In particular no prime dividing $`q`$ needs to be coprime to $`p`$.

## 4. Reading the shifted windows

Fix a large constant $`K`$ with $`\lambda K>10`$. Call an index in (2) sparse if $`D_q(n,\ell)\le K\log X`$. Set

```math
M=\lceil Z^{D+10}\rceil,\qquad
L=\left\lfloor H\exp(-Z^{D+14})\right\rfloor,\qquad
t=\lceil5\log H\rceil.
```

Uniformly in (2), $`L\to\infty`$ and $`\log L\sim\log H`$. Split the integer interval of indices into consecutive pieces of length at most $`L`$, using at most $`O(1+H/L)`$ pieces. In any piece containing a sparse index, take the **first** such index $`k_0`$ and let $`n=p^{k_0}|u|`$. We bound the number of sparse indices in this piece by considering only forward shifts of $`k_0`$.

Use the last $`2M`$ intervals from §2 in consecutive pairs. There are enough by (3). The smallest left endpoint in them satisfies

```math
T_{J-2M}\gg H R^{-(2M+1)}
\ge H\exp(-O(Z^{D+11})).
```

In particular this endpoint divided by $`\log X`$ is much larger than $`L+t`$, with ratio tending to infinity. Discard the $`O(1)`$ pairs whose first interval lacks a mark. For each remaining pair, take a mark in the first interval. In the second interval there is a string of consecutive unmarked positions of length at least its length divided by $`2(K\log X+1)`$, since at most $`K\log X`$ positions are marked. Let $`i`$ be the last mark before that string, possibly in the first interval. Thus the digits immediately after $`i`$ start with a run of $`r_i`$ equal digits, all zero or all $`q-1`$, with $`r_i/(L+t)\to\infty`$ uniformly. Use only the run through the chosen string, within the pair. The resulting $`i`$ are separated by much more than $`L+t`$, as each has its protected run before the next pair.

Let $`P_i`$ be the integer represented by the prefix of length $`i`$ and put $`\tau=0`$ for zeros, $`\tau=1`$ for maximal digits. Then $`U=P_i+\tau`$ is positive and $`q\nmid U`$, because position $`i`$ was marked. Write

```math
n=Uq^{s-i}+e,\quad
\begin{cases}
0\le e\lt q^{s-i-r_i} &(\tau=0),
\\ -q^{s-i-r_i}\le e\lt0 &(\tau=1).
\end{cases}
```

For $`0\le v\lt L`$ use (4) for this $`U`$. Since $`p^v\lt q^{r_i}`$, we get the exact identity

```math
\left\lfloor\frac{p^v n}{q^{s-i+w_v}}\right\rfloor=V_v-\tau.
\tag{5}
```

The last $`t`$ digits on the right, padded with zeros when necessary, are a window of $`t`$ digits in $`p^v n`$. Its low position counted from zero on the right is $`s-i+w_v`$. This is at least $`\ell`$ and its high position is strictly below $`s`$ since $`i\gg T_{J-2M}`$ and $`w_v=O(1+L)`$. The windows for distinct chosen marks remain disjoint even though their offsets may differ.

## 5. Counting

Write $`\varepsilon=Z^{-3}`$. The number of words of length $`t`$ with at most $`\varepsilon t`$ marked internal pairs is at most

```math
q\sum_{j\le\varepsilon t}\binom{t-1}{j}q^j
\le \exp\big(O_q(\varepsilon t\log(2/\varepsilon))\big).
```

Indeed after the first digit only a marked pair can require another free digit. The inequality follows from the standard binomial bound and $`\varepsilon t\to\infty`$. For each fixed chosen mark, (5) and separation show that only this many shifts, up to a bounded factor, can have a window with so few marks. The same bound holds for either value of $`\tau`$.

If none of the windows has so few marks, they give at least $`(M-O(1))\varepsilon t`$ distinct marks before the final $`\ell`$ digits. This exceeds $`K\log X`$ for large $`X`$. Hence the number of sparse indices in the piece is at most

```math
O_{p,q}(M)\exp\big(O_q(Z^{-3}\log H\log Z)\big)=H^{o(1/Z)}.
```

The number of pieces is also $`H^{o(1/Z)}`$ by the lower bound on $`\log H`$. Combining this with (3), their sparse contribution is at most $`H^{-\beta/(2Z)}`$. The nonsparse terms over all groups contribute $`O(X^{1-\lambda K})`$. Summing the geometric series over $`H=2^jY`$ costs $`O(Z)`$ times its first term. If a group is nonempty then $`Y\ll X^{B+1}`$, so both losses are absorbed on decreasing the constant in (1). This proves the theorem.

The argument uses the long runs and sparse-word count from [Chow and Yu](https://arxiv.org/abs/2610.28839). The changing offset in (5) and the separate valuation choices in (4) allow these methods to handle shared prime factors. Keeping two short coefficient blocks and an arbitrary conditioning depth in the same estimate will be important for the applications.
