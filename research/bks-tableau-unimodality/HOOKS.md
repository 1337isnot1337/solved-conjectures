# Short hooks without a shape restriction

Here $`m\to\infty`$, $`k\to\infty`$ and $`nt\to\infty`$. We verify [the tilted test](PROOF.md) for these remaining parameters. Keep the notation of (1) there. Write $`b_j`$ for the number of hooks of length $`j`$ in $`\nu`$, $`b_0=0`$, and $`H(v)=\sum_{1\le j\le v}b_j`$.

## Two facts on hook counts

For **any** diagram, hook multiplicities are subadditive:

```math
 b_{j+\ell}\le b_j+b_\ell,\qquad H(2v)\le4H(v)
 \quad(v\text{ a positive integer}).
 \tag{6}
```

Indeed mark the integers $`\nu_i-i`$ as occupied, including the zero rows. The remaining integers are $`j-1-\nu'_j`$ for $`j\ge1`$. This holds for the empty diagram and adding a cell exchanges a neighboring occupied and vacant site. An occupied site exceeding a vacant one corresponds to a cell and their difference is the hook length, directly from the formulas. In any interval whose left endpoint is vacant and right endpoint occupied, the site $`j`$ steps from the left is either occupied or vacant. Counting these two possibilities proves subadditivity. For the second inequality split $`2i`$ into two equal parts and $`2i-1`$ into $`i-1,i`$ and sum over $`1\le i\le v`$. Also $`H(v)\ge\min(m,v)`$ for integer $`v`$ by the row-order matching of hooks to dominating integers.

Assume first $`t\to0`$. Put $`v=\lfloor1/t\rfloor`$ and $`N=H(v)`$, so $`N\to\infty`$ and $`v=o(n)`$. For each fixed $`B\ge1`$ we claim

```math
 \#\{s\in S:s\le Bv\}=o(N).
 \tag{7}
```

If $`m\le v`$, every $`s`$ exceeds $`n-2m`$, which suffices. Otherwise $`N\ge v`$. Failure of (7) on a subsequence would force $`N=O(v)`$ since $`S`$ has distinct entries. It would also force $`L/v\to\infty`$. Indeed, on a further subsequence with $`L=O(v)`$ all hooks are at most $`2L`$, so (6) would give $`m=O(v)`$, contradicting $`n/v\to\infty`$. By (1), at least $`c v`$ rows of $`\nu`$ now have length at least $`L-Bv`$, for some $`c\gt0`$. Take the last $`v`$ columns among the first $`\lfloor L-Bv\rfloor`$. In each of them the bottom $`\min(v,\lceil c v\rceil)`$ cells have hook length at most $`(B+3)v`$. This contradicts $`H((B+3)v)=O_B(N)`$ from (6). This proves (7).

## Expansion and normalization

For $`d=1,2,3`$ define

```math
 B_d(j,t)=j^d\sum_{\ell\ge1}\ell^{d-1}e^{-\ell jt}.
```

This bounds the modulus of the $`d`$th derivative in real $`\theta`$ of $`\log(1-e^{-tj+\mathrm i j\theta})`$, by expansion of the logarithm. In particular

```math
 k=\sum_j b_j B_1(j,t)-\sum_{s\in S}B_1(s,t),
 \qquad V=\sum_j b_j B_2(j,t)-\sum_{s\in S}B_2(s,t).
```

The geometric series and its first two derivatives give $`B_d(j,t)\asymp t^{-d}`$ for $`j\le v`$ and $`B_d(j,t)\le C_d t^{-d} e^{-tj/2}`$ for all $`j`$. Thus

```math
 \sum_j b_j B_d(j,t)\asymp N t^{-d},\qquad
 \sum_{s\in S}B_d(s,t)=o(N t^{-d}).
```

For the first estimate sum over $`j\le v`$ and the dyadic intervals above $`v`$, using (6) and $`tv\ge1/2`$ eventually. For the second, if $`m\le v`$ use $`N=m`$ and $`s\gt n-2m`$. Otherwise use (7) through $`Bv`$ and bound the remaining sum after scaling by $`t^d`$ by $`O(v e^{-B/4})`$, then let $`B\to\infty`$. It follows that $`V\asymp N/t^2`$ and the third derivative of the logarithm is $`O(N/t^3)`$. Taylor expansion proves (3) with $`u=t`$.

We will use the nonnegative quantities

```math
 R_j=\log\frac{|1-e^{-tj+\mathrm i j\theta}|}{1-e^{-tj}}
 =\frac12\log\left(1+\frac{\sin^2(j\theta/2)}{\sinh^2(tj/2)}\right),
 \qquad
 \log|\phi|=\sum_{s\in S}R_s-\sum_j b_j R_j .
```

Uniformly in the angle,

```math
 \sum_{s\in S}R_s=o(N).
 \tag{8}
```

Indeed $`R_s\le\log\coth(ts/2)`$, a decreasing, integrable function of $`ts`$ with exponential decay. If $`m\le v`$ the argument is as before. Otherwise the sum through $`Bv`$ is at most the sum over the first $`o(N)`$ positive integers by (7). If their number is $`p`$ the bound by integration is $`t^{-1}\int_0^{tp}\log\coth(x/2)\,dx=o(N)`$. This follows for $`tp\to0`$ by integrability and $`t^{-1}=O(N)`$, and when $`tp`$ stays bounded below by $`t^{-1}=O(p)=o(N)`$. The tail is $`O(v e^{-B/2})`$ for large $`B`$.

## Dispersion of phases for $`m\ge v`$

We prove, for $`\delta t\le\theta\le\pi`$,

```math
 \sum_{j\le v}b_j R_j\ge c_\delta N .
 \tag{9}
```

Call $`1\le j\le v`$ good if either $`j\theta\le\pi`$ or $`|\sin(j\theta/2)|\ge1/32`$. For good $`j`$, $`R_j\ge c_\delta\gt0`$ since $`tj\le1`$, and in the first case $`\sin(j\theta/2)\ge j\theta/\pi`$.

For each other $`j`$, at least $`j/8`$ integers $`a\in[j/8,7j/8]`$ satisfy $`|\sin(a\theta/2)|\ge1/4`$. Indeed,

```math
 \sum_{a=0}^{j-1}\sin^2(a\theta/2)
 \ge \frac j2-\frac{|\sin(j\theta/2)|}{2\sin(\theta/2)}
 \ge \frac{31j}{64},
```

by $`\sin(\theta/2)\ge\theta/\pi\gt1/j`$. Restricting to the indicated interval loses at most $`j/4`$ since the term at zero vanishes. Terms with sine smaller than $`1/4`$ in modulus contribute at most $`j/16`$. For each selected $`a`$, also $`j-a`$ is good, by the sine subtraction inequality $`|\sin(a\theta/2)|\le|\sin(j\theta/2)|+|\sin((j-a)\theta/2)|`$. Applying (6) to every such split gives

```math
 b_j\le\frac{16}{j}\sum_{\substack{j/8\le a\le7j/8\\a\ \mathrm{good}}} b_a .
```

Sum over the bad $`j`$. Each good $`a`$ is charged at most $`16\sum_{a\le j\le8a}1/j=O(1)`$ times its own multiplicity. Thus a positive fraction of the total mass is good, proving (9). Together with (8) this gives $`|\phi|\le e^{-c_\delta' N}`$. Since $`t^{-1}=O(v)=O(N)`$ here, this is sufficient for (2).

## If $`m\lt v`$

In this case $`N=m`$. Through $`m`$ the numerator of the hook formula for $`\nu`$ has exponents $`1,\ldots,m`$. Its polynomial has nonnegative coefficients, whence

```math
 \sum_j b_j R_j\ge\sum_{j=1}^m R_j .
```

On $`\delta t\le\theta\le 1/m`$ we have $`\sin(j\theta/2)\ge j\theta/\pi`$ and $`\sinh(tj/2)\le tj`$ for $`j\le m`$. Therefore $`|\phi|\le e^{o(m)}(1+(\theta/(\pi t))^2)^{-m/2}`$ by (8). Integration with $`W\le\theta^2`$ gives $`O(t^3e^{-c_\delta m})`$ by substituting $`x=\theta/t`$ and retaining four powers of $`(1+(x/\pi)^2)^{-1/2}`$ for integrability.

For $`1/m\le\theta\le\pi`$ a fixed positive fraction of $`1\le j\le m`$ have $`|\sin(j\theta/2)|\ge c\gt0`$ by [the elementary sine estimate](https://github.com/1337isnot1337/solved-conjectures/blob/4299ea4f700ac03abe90d1ebba55b4e41779eb52/research/bks-tableau-log-concavity/TAILS.md). Thus

```math
 \log|\phi|\le o(m)-c' m\log(1+c^2/(mt)^2).
```

Since $`mt\le1`$, the negative term dominates $`\log m+\log(1/t)`$ by a divergent factor. This proves the required $`o(t^3m^{-3/2})`$ bound. The estimates for negative angles follow by symmetry.

## Tilt bounded below

Finally take $`t\ge\epsilon\gt0`$ and $`N=b_1 e^{-t}`$. The bounds $`b_j\le j b_1`$ and $`B_d(j,t)\le C_\epsilon j^d e^{-tj}`$ give $`\sum b_j B_d(j,t)=O_\epsilon(N)`$. Since $`k\to\infty`$ this forces $`N\to\infty`$. The length-one contribution is at least $`N`$ for each $`d`$, and the numerator in (1) contributes only $`O_\epsilon(1)`$ to the derivative sums because its entries are distinct. This proves (3) with $`u=1`$ and $`V\asymp_\epsilon N`$. For $`\delta\le|\theta|\le\pi`$ we have $`R_1\ge c_\delta e^{-t}`$ and $`\sum_{s\in S}R_s\le\sum_{j\ge1}\log\coth(\epsilon j/2)\lt\infty`$. Thus $`|\phi|\le e^{-c_\delta' N}`$ eventually. This completes the proof of (2) in the remaining cases.
