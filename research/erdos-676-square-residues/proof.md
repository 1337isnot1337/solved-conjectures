# The density criterion for square moduli

For each integer $`m\ge2`$ choose an integer $`0\le w_m\le m^2`$. Zero width omits a base. Fix a positive integer $`a_0`$. A hit at base $`m`$ means that

```math
n=a m^2+b,\qquad a\ge a_0,\qquad 0\le b\lt w_m.
\tag{1}
```

There is at most one such pair $`(a,b)`$ per base. Put $`d_m=w_m/m^2`$.

**Theorem 1.** The integers with no hit have a natural density. It is positive exactly when every $`w_m\lt m^2`$ and $`\sum_m d_m\lt\infty`$. If the sum diverges, then for every fixed $`k`$ almost all positive integers have at least $`k`$ distinct hitting bases.

This answers the density question in [Erdős, problem 3, equation (3) and the preceding paragraph](https://users.renyi.hu/~p_erdos/1979-22.pdf#page=2). For allowed bases $`u_i`$ with widths $`u_i`$ the test is convergence of $`\sum_i 1/u_i`$. For the printed condition $`a>1`$ take $`a_0=2`$. For the strict interval $`0\lt b\lt v_i`$, replace $`n`$ by $`n-1`$ and take width $`v_i-1`$. For $`0\le b\lt v_i`$ take width $`v_i`$. One may cap widths at $`u_i^2`$ because a single full interval represents all sufficiently large integers. Altering every width by one changes the sum by at most $`\sum_{m\ge2}1/m^2`$, though one must still check for a full interval. In particular either endpoint convention at width $`u_i`$ gives the same convergence test. If base $`1`$ is included, its strict unit interval is empty. Any nonempty initial interval there is full.

## A uniform estimate for the number of hits

For a finite family $`I\subseteq[2,Y]\cap\mathbb Z`$ put

```math
C_I(n)=\#\{m\in I:\text{(1) holds}\},\qquad
M=\sum_{m\in I}d_m,\qquad W=\sum_{m\in I} w_m .
```

**Theorem 2.** Let $`n`$ be uniform on $`1,\ldots,X`$, with $`X`$ a positive integer. If $`M\ge1`$ and $`0<\eta\le1`$, then

```math
\Pr\bigl(|C_I(n)-M|\ge \eta M\bigr)
\ll_{a_0} \frac{1}{\eta^2}
\left(\frac{\log(2+M)}{M}+\frac{W^2}{X M^2}\right).
\tag{2}
```

Since $`W\le Y^2 M`$, this gives relative concentration whenever $`M\to\infty`$ and $`Y=o(X^{1/4})`$. The bases may have common factors of arbitrary size, and there is no monotonicity requirement on the widths.

### Removing large square factors from the quotient

Drop zero widths. Denote the hit indicator by $`A_m`$. For an integer $`R\ge1`$, let $`Z_m`$ count the hit only if there is no integer $`s>R`$ with $`s^2\mid a`$. Write $`Z=\sum_{m\in I} Z_m`$. For each fixed $`b`$ in (1) there are at most $`X/m^2`$ admissible quotients and at least $`X/m^2-a_0-1`$. Bounding the loss by a sum over possible square divisors gives

```math
0\le M-\mathbb E C_I\le (a_0+1)W/X,\qquad
0\le\mathbb E(C_I-Z)
\le \sum_{m\in I} w_m\sum_{s>R}\frac1{m^2s^2}
\le M/R.
\tag{3}
```

The second inequality uses $`a\ge1`$. A zero quotient would be divisible by every square.

### Pairs with room for different offsets

Take distinct $`m,l\in I`$ and write

```math
g=\gcd(m,l),\qquad m=g u,\quad l=g v,\qquad
G=g^2,\qquad F=\max(w_m,w_l).
```

For $`G\le F`$, two offsets are compatible exactly when congruent modulo $`G`$. Fix the offset in the shorter interval. It leaves at most $`F/G+1`$ choices in the other. For each compatible pair the Chinese remainder theorem gives one class modulo $`m^2l^2/G`$. Ignoring the quotient tests can only increase the count. Thus

```math
\mathbb E(Z_m Z_l)
\le d_m d_l(1+G/F)+w_m w_l/X.
\tag{4}
```

We now sum the error $`d_m d_l G/F`$. For $`0<t\le1`$, consider all pairs with $`G/F\ge t`$, oriented so $`d_m\ge d_l`$, breaking ties arbitrarily. Then

```math
u\le (t d_m)^{-1/2},\qquad d_l\le \min(d_m,1/(t v^2)).
```

For fixed $`m,u`$ the value of $`g`$ is fixed, so each $`v`$ gives at most one $`l`$. The sum of the displayed bound on $`d_l`$ over positive integers $`v`$ is at most the integral of the decreasing function over the positive real axis, namely $`2\sqrt{d_m/t}`$. Summing over $`u`$ therefore costs at most $`2/t`$ for each $`m`$. Multiplying by $`d_m`$ and allowing both orientations, the weight of all ordered pairs with $`G/F\ge t`$ is at most $`4M/t`$. It is also at most $`M^2`$. Integrating these bounds yields

```math
\sum_{\substack{m\ne l\\G\le F}} d_m d_l\frac{G}{F}
\le \int_0^1 \min(M^2,4M/t)\,dt
\ll M\log(2+M).
\tag{5}
```

The first inequality allows extra pairs with $`G>F`$ inside the integral.

### Pairs forced to have the same offset

Now take $`G>F`$ and $`m<l`$, so $`u<v`$. Both offsets are smaller than $`G`$, so they coincide. With $`b`$ their common value we have

```math
n-b=a_m m^2=a_l l^2,\qquad v^2\mid a_m,\qquad u^2\mid a_l .
```

Indeed $`u,v`$ are coprime. Thus $`Z_m Z_l=0`$ unless $`v\le R`$. Counting the possible positive multiples of $`v^2`$ in $`a_m`$ gives $`\mathbb E(Z_m Z_l)\le d_m/v^2`$. For fixed $`m,v`$ each $`u<v`$ gives at most one $`l`$. Consequently

```math
\sum_{\substack{m\ne l\\G>F}}\mathbb E(Z_m Z_l)
\le 2M\sum_{2\le v\le R}\frac{v-1}{v^2}
\le 2M\log R.
\tag{6}
```

This is where discarding the rare large square divisors matters. Summing the unrestricted pair bound would instead retain a dependence on the sizes of the bases.

### Completing the estimate

The diagonal contributes at most $`M`$. Add (4)–(6) to obtain

```math
\mathbb E Z^2
\le M^2+O\bigl(M\log(2+M)+M\log R+W^2/X\bigr).
```

Expanding $`(Z-M)^2`$ and using (3) and $`M\le W`$ now gives, for every $`M>0`$,

```math
\mathbb E (Z-M)^2
\ll_{a_0} M\log(2+M)+M\log R+M^2/R+W^2/X .
\tag{7}
```

Set $`R=\lceil M\rceil`$ for $`M\ge1`$. If $`|C_I-M|\ge\eta M`$, either $`|Z-M|\ge\eta M/2`$ or $`C_I-Z\ge\eta M/2`$. Apply the second-moment bound (7) to the first event and Markov's inequality with (3) to the second. This proves (2).

## Existence and sign of the density

Suppose first that the sum diverges. Apply (2) with $`I`$ all allowed bases up to $`\lfloor X^{1/5}\rfloor`$ and $`\eta=1/2`$. The lower threshold $`M/2`$ tends to infinity, and the exceptional proportion tends to zero.

If the sum converges, avoidance through any fixed cutoff $`Y`$ is eventually periodic, with density $`D_Y`$ given by counting residues modulo the least common multiple of the squares through the cutoff. The proportion lost to larger bases in any $`[1,X]`$ is at most $`\sum_{m>Y}d_m`$ by (3) applied to individual bases. Only $`m\le\sqrt X`$ can contribute. Hence the density exists and equals $`\lim_Y D_Y`$.

For positivity assume all widths are proper and choose $`Y`$ with $`\sum_{m>Y}d_m<1/2`$. Let $`L`$ be the least common multiple of the squares through $`Y`$. Every $`n\equiv-1\bmod L`$ avoids the first bases. For $`m>Y`$ put $`D=\gcd(m^2,L)`$. In that progression only the $`\lfloor w_m/D\rfloor`$ offsets congruent to $`-1\bmod D`$ can work, and each has conditional density $`D/m^2`$. Thus the union of any finite selection of later hits has conditional density at most $`\sum_{m>Y}d_m`$. It follows that every later finite cutoff has avoidance density at least $`1/(2L)`$. Passing to the limit proves positivity. A full width instead gives a hit for every sufficiently large integer. This proves Theorem 1.

## A simultaneous metric version

The same pair estimates give a strong law, including a uniform error along the sequence of cutoffs. Here the variable is a random profinite integer $`z`$. This means that one draws independent uniform digits at every place of each prime-adic expansion. For any positive integer $`h`$, reduction modulo $`h`$ is uniform, and these reductions are consistent under divisibility. Define $`A_m(z)`$ by the residue test $`z\bmod m^2\lt w_m`$ alone. Write $`M_Y=\sum_{m\le Y}d_m`$.

**Corollary 3.** If $`M_Y\to\infty`$, for each $`\varepsilon>0`$ and almost every $`z`$ we have

```math
\sum_{m\le Y} A_m(z)
=M_Y+O_{z,\varepsilon}\bigl(\sqrt{M_Y}\log^{2+\varepsilon}(2+M_Y)\bigr).
\tag{8}
```

The widths are fixed before drawing $`z`$. This is a statement in the probability space of consistent residues. The assertion for ordinary integers in long intervals is (2).

To prove (8), use the same truncation, excluding a hit with offset $`b`$ if $`z\equiv b\bmod (ms)^2`$ for any $`s>R`$. Its loss has probability at most $`d_m/R`$ by the union bound. Equation (4) holds without the finite interval error. For (6), a common offset requires $`z\equiv b\bmod (mv)^2`$, which has probability $`1/(mv)^2`$ and excludes the truncated pair when $`v>R`$. Thus (7) holds without its last term.

Omit zero widths. Fix $`T=2^j`$, $`j\ge1`$, and take the longest prefix of total mass at most $`T`$. Use $`R=T`$ throughout this prefix. Every consecutive block $`J`$ in it, of mass $`B=\sum_{m\in J}d_m`$, then satisfies

```math
\mathbb E\left|\sum_{m\in J}(Z_m-d_m)\right|^2
\ll B\log(2+T),
```

since $`B^2/T\le B`$. Put each term in bin $`i`$ if the total mass strictly before it has integer part $`i`$. The bins are consecutive, numbered $`0,\ldots,T-1`$ with empty bins allowed, each of mass at most two.

Any prefix ending at a bin boundary is a disjoint union of at most $`j+1`$ dyadic blocks of bins from the standard successive bisections of $`[0,T)`$. By Cauchy–Schwarz the maximum squared discrepancy of truncated counts at these boundaries is at most $`j+1`$ times the sum of squared discrepancies over **all** dyadic blocks. At each of the $`j+1`$ levels the masses sum to at most $`T`$. The maximum squared discrepancy therefore has expectation $`O(T(j+1)^3)`$. Inside a bin the absolute discrepancy is at most the maximum at its endpoints plus two, by monotonicity of both the counts and their target masses.

The number discarded in the whole prefix has expectation at most one. With $`H_j=\sqrt T(j+1)^{2+\varepsilon}`$, the probability of any prefix discrepancy for the original counts exceeding $`2H_j+2`$ is consequently

```math
O\bigl((j+1)^{-1-2\varepsilon}+H_j^{-1}\bigr).
```

This is summable over $`j`$. By Borel–Cantelli almost surely only finitely many such failures occur. Taking $`T`$ to be the smallest dyadic integer at least $`M_Y`$ proves (8).

## Transfer to real square denominators

The preceding estimate also controls a one-sided approximation count without a coprimality restriction.

**Corollary 4.** Let $`h_1,h_2,\ldots`$ be distinct positive integers in any order, and let $`0\le\delta_i\le1`$. Write $`S_N=\sum_{i\le N}\delta_i`$. If $`S_N\to\infty`$, then for each $`\varepsilon>0`$ and Lebesgue almost every real $`x`$,

```math
\#\{i\le N:\{h_i^2x\}\lt\delta_i\}
=S_N+O_{x,\varepsilon}\bigl(\sqrt{S_N}\log^{2+\varepsilon}(2+S_N)\bigr),
\tag{9}
```

where the inner braces denote fractional part.

For a finite prefix with rational $`\delta_i`$, choose $`L`$ so that $`m_i=L/h_i`$ are integers at least two and $`w_{m_i}=\delta_i m_i^2`$ are integers. One can take twice the product of all the $`h_i`$ and all the denominators. For uniform $`x\in[0,1)`$, $`z_0=\lfloor L^2x\rfloor`$ is uniform modulo $`L^2`$ and

```math
\{h_i^2x\}\lt\delta_i
\quad\Longleftrightarrow\quad
z_0\bmod m_i^2\lt w_{m_i}.
```

Thus the **joint** law for this prefix is that of the residue tests in Corollary 3. Its finite maximal estimate used only (7) for subsets and the order of the bins, so it holds in any prescribed order of distinct bases. For each $`T=2^j`$ apply it to the prefix ending just before the mass exceeds $`T`$, omitting zero terms. The failure probabilities are summable on the same real unit interval even though $`L`$ can vary with $`j`$. The same Borel–Cantelli argument proves (9).

For general widths take rational $`\delta'_i\le\delta_i`$ with $`\delta_i-\delta'_i\le2^{-i}`$. The difference in expected counts is bounded and, by Borel–Cantelli, only finitely many individual outcomes differ almost surely. This proves the general case. Periodicity extends it from the unit interval to the real line.
