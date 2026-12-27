# Irrationality in Erdős Problem 168

**Partial results for [issue 1362](https://github.com/1337isnot1337/solved-conjectures/issues/1362).** These notes give continued fraction criteria for transcendence, prove a denominator bound for the actual density and identify what happens at almost every nearby ordering slope.

**Later work, checked 27 December 2026.** Yi Yu's [23 December preprint](https://zenodo.org/records/25554630) claims transcendence of the actual limit, which would also settle irrationality. The [26 December version](https://zenodo.org/records/25646723) credits the [14 December notes](https://github.com/1337isnot1337/solved-conjectures/tree/0751d0ba9a3d990616081fc184827636be71359d/research/erdos-168-density) and treats the remaining continued fraction cases in §§5–9 and Appendices A–D. The author reports AI-assisted checks and no human peer review. This is a record of the external claim. The results below retain their original scope.

Let $F(N)$ be the maximum size of a subset of $`\{1,\ldots,N\}`$ containing no triple $`\{m,2m,3m\}`$. Write

```math
\rho=\lim_{N\to\infty} F(N)/N,\qquad \alpha=\log_2 3.
```

Graham, Spencer and Witsenhausen proved existence in 1977. [Li, Li and Yang, v1, Theorems 1.1 and 1.2](https://arxiv.org/pdf/2612.11149v1) give an explicit formula. We use it to study the second question in [Erdős 168](https://www.erdosproblems.com/168).

## Results

1. **Denominator bound.** If $`\rho=A/B`$ with integers $A,B$ and $B>0$, then $`B>2^{10^{1000}}`$. Only a short continued fraction certificate is needed. No expansion of the density to that precision is involved.
2. **Criterion.** Let $p/q,r/s$ be successive regular continued fraction convergents of $`\alpha`$, in that order. If for some fixed $`\epsilon>0`$ infinitely many such pairs satisfy

```math
p+q+r+s\equiv0\pmod 3,\qquad r\ge(5+\epsilon)p,
```

then $`\rho`$ is transcendental. The weaker requirement that $r-5p$ be unbounded above among pairs satisfying the congruence suffices for irrationality. **We have no proof of either recurrence property for this specific logarithm ratio.**

3. **Metric result.** Varying only the order of the terms in the construction below gives a Liouville number at Lebesgue almost every slope in $`(19/12,8/5)`$. This does not single out $`\alpha`$.

4. **Bounded runs.** The [bounded-run criterion](bounded-runs.md) gives transcendence if there is one fixed bound on the partial quotients in arbitrarily long consecutive stretches. It applies in particular to every badly approximable ordering slope in the interval. The [arithmetic lemma](width.md) controls exact dependencies among the block sums. Run `python3 check_bounded_runs.py` for the separate finite checks. We do not know whether the actual logarithm ratio meets this hypothesis.

5. **Unbounded digits after nonexceptional convergents.** The [three-crossing argument](large-digits.md) proves transcendence if $`r/p`$ is unbounded for $`3\nmid p+q`$, without the second congruence. Run `python3 check_large_digits.py`. The two new criteria still leave a case in which every sufficiently large digit follows an exceptional convergent and no fixed bound permits arbitrarily long runs.

6. **Dominant digits at exceptional convergents.** The [third-return argument](exceptional.md) proves transcendence if the next digit divided by one plus the sum of all earlier digits is unbounded along convergents with $`3\mid p+q`$. It leaves the case of unbounded exceptional digits with bounded ratios and no arbitrarily long bounded runs, when the nonexceptional digits stay bounded. In particular, algebraicity of the density would force the irrationality exponent of $`\log_2 3`$ to be exactly two. Run `python3 check_exceptional.py` for the finite checks.

7. **Growth on every long digit window.** The [window theorem](digit-windows.md) shows that algebraicity forces $`(q_{m+L}/q_m)^{1/L}`$ to tend to infinity uniformly in $m$ as $L$ tends to infinity, where $q_i$ are the convergent denominators. In fact even the averages of $`(\log(1+a_k))^{199/200}`$ must diverge uniformly. This covers slopes with no arbitrarily long runs under a fixed digit bound. The growth of the actual logarithm ratio is unknown. Run `python3 check_windows.py` for the mark and mediant checks.

8. **Exact approximation rates.** The [three rates](two-scales.md) for the error in the rational-order approximations, on the negative base-two logarithm scale divided by the numerator times the next digit, are 1 in case 5, and 3 or 3/2 in case 6 according as the convergent is below or above the true slope. Either hypothesis would make the density a Liouville number. Even a [fixed next digit of 23 or more](two-scales.md#a-fixed-threshold-at-nonexceptional-convergents) infinitely often at nonexceptional convergents would force transcendence. The [quantitative consequence](two-scales.md#consequences-for-rational-approximation) relates very small errors for the logarithm ratio to those for the density. Run `python3 -B check_scales.py` for direct event comparisons.

The key is to preserve the original weights even when changing the ordering. Rational ordering slopes have short periods unless the two coordinates of the slope sum to zero modulo three. Precisely that exceptional congruence allows an explicit calculation of the first change of value when moving away from the rational order.

## 1. Replace the boundary correction by fixed labels

Order the events $`(i,j)\in\mathbb Z_{\ge0}^2`$ by increasing $i+\theta j$. For rational slopes, break ties by increasing $j$ for the right limit and decreasing $j$ for the left limit. We use one of these two orders throughout any tied calculation. At an event of ordinary colour $c=i-j\bmod 3$, use the following labels, read modulo three.

| Row | Labels added |
| --- | --- |
| 0 | none |
| 1 | $c-1$ |
| 3 | $c$ and $c-1$ |
| all others | $c$ |

Start the three counts at $`(1,0,0)`$. Let $e_\theta(i,j)$ be the increase of their minimum when adding the indicated labels. Since each coordinate rises by at most one, this is zero or one. Put

```math
T(\theta)=\sum_{i\ge0,\,j\ge1} e_\theta(i,j)2^{-i}3^{-j},
\qquad R(\theta)=\frac{49}{54}-\frac{T(\theta)}3 .
```

We claim $`R(\alpha)=\rho`$. Indeed, in the notation of Li, Li and Yang, $g(t)$ is the minimum of the ordinary colour counts with a correction subtracted from at most one coordinate. For $t\ge27$, let $`L=\lfloor\log_2 t\rfloor`$ and $`z=\log_2 t-L`$. Substituting the first four row lengths $`\lfloor\log_2 t-b\alpha\rfloor+1`$ into their equation (2), the correction is one unit of the indicated colour in the first two intervals below.

```math
\begin{array}{c|c}
0\le z\lt\alpha-1 & L
\\ \alpha-1\le z\lt 3\alpha-4 & L+1
\\ 3\alpha-4\le z\lt1 & \text{none}
\end{array}
```

At the wrap to $z=0$ the new correction cancels the row-zero event. At $z=\alpha-1$ the ordinary label $L-2$ cancels the new correction, releasing $L$. At $z=3\alpha-4$ the ordinary label $L-7$ is accompanied by the released $L+1$. These give exactly the table. At 27 the corrected vector is $`(4,4,4)`$ and ours is $`(3,3,3)`$, so all subsequent jumps agree. Up to and including 27 the only differences, subtracting our jump from the jump of $g$, are $+1,-1,+1$ at $3,6,9$ respectively. Thus the correction to $T$ is $1/3-1/6+1/9=5/18$. Their Theorem 1.2 gives the claim.

## 2. Periods of an auxiliary rational order

Suppose $`\beta=p/q\in(19/12,8/5)`$ in lowest terms, with $`3\nmid p+q`$. In either one-sided order,

```math
\begin{aligned}
e_\beta(i+3p,j)&=e_\beta(i,j) && (i\ge5),
\\ e_\beta(i,j+3q)&=e_\beta(i,j) && (j\ge4).
\end{aligned}
```

For the first equality, translate the events preceding the chosen event by $3p$ columns. Their labels are unchanged, including the tie convention. The remaining preceding events occupy columns $0,\ldots,3p-1$. First count ordinary colours there. The lengths of columns $a,a+p,a+2p$, for $0\le a\lt p$, are $l,l-q,l-2q$. Any tied column ends are treated alike because all these columns lie strictly left of the translated event. For $`\zeta=e^{2\pi\mathrm i/3}`$, column $a$ contributes

```math
\zeta^a (1-\zeta^{-l})/(1-\zeta^{-1})
```

to the sum of the colour characters. The starting terms cancel when summed over all $3p$ columns. The ending terms cancel in each triple by $`1+\zeta^{p+q}+\zeta^{2(p+q)}=0`$. Thus the three counts are equal. All first four rows span the entire strip since $i\ge5>3\beta$, so adjusting their labels changes the counts by equal amounts.

For the second equality first translate the ordinary colours by $3q$ rows. The extra rows occur in triples of lengths $l,l-p,l-2p$, and the identical character calculation with inverse powers of $`\zeta`$ gives three equal counts. In the original and the translated board each of rows $0,1,3$ is present, and its length increases by exactly $3p$, with the same tie convention since $j\ge4$. Thus the difference of the label adjustments is also constant across colours. In both translations the selected event has unchanged labels, so its jump is unchanged.

Summing the geometric series separately in each coordinate proves that $R(\beta)$ has a denominator dividing

```math
D=1728(2^{3p}-1)(3^{3q}-1).
```

Indeed the binary sums contribute at most $`2^4(2^{3p}-1)`$ to the denominator, and the ternary sums at most $`3^3(3^{3q}-1)`$. The factor 1728 also allows for the division by three and the constant in $R$.

## 3. Separating the first crossing

Take successive convergents $p/q,r/s$ of an irrational $`\theta\in(19/12,8/5)`$, both in that interval, with $q>16$. Use the side of $p/q$ facing $`\theta`$. Set

```math
u=p+r,\quad v=q+s,\quad M=\max(2^{-u},3^{-v}),\quad
d=\lvert 2^{-u}-3^{-v}\rvert,\quad \eta=\max(2^{-p},3^{-q}).
```

Assume $`3\mid u+v`$. The determinant of the two convergents is a unit, so $`3\nmid p+q`$ and $`3\nmid v`$. We prove

```math
\frac4{27}d-8M\eta
\ \le\ \lvert T(\theta)-T(p/q)\rvert
\ \le\ d+8M\eta. \tag{1}
```

An inversion exchanges events $`(i+h,j),(i,j+k)`$ where $h,k>0$ and $h/k$ lies strictly between $p/q$ and $`\theta`$. Row zero may be omitted. By unimodularity,

```math
(h,k)=m(p,q)+n(r,s),\qquad m,n\ge1.
```

This includes nonprimitive differences. The mediant $u/v$ is strictly between $p/q$ and $`\theta`$ because the next complete quotient after $p/q$ is greater than one. The case $m=n=1$ therefore occurs.

When two adjacent events exchange places, their total jump is unchanged, and the difference of the two orders' weighted sums is at most

```math
2^{-i}3^{-j}\lvert 2^{-h}-3^{-k}\rvert .
```

One can sweep the slope on a finite set of events, reversing each tied group by adjacent swaps in which each inverted pair crosses once. This argument passes to the infinite set by exhausting it with finite squares. Each fixed event has finitely many predecessors at either endpoint, and the summable weights bound its contribution. For $m+n>2$ the sum of all swap bounds is at most

```math
2M\big((1-\eta)^{-2}-1\big)\le8M\eta,
```

since $`\sum_{i\ge0,j\ge1}2^{-i}3^{-j}=1`$ and $`\eta\le1/4`$.

For $(h,k)=(u,v)$ retain the pairs with $`w=2^i3^j\le128`$. Their tie groups at $u/v$ have just two events since $i\lt u$ and $1\le j\lt v$. Write $W$ for the three counts just before the tie, $A,B$ for the two label vectors, and $f(W)$ for the minimum. The signed coefficient of the swap, up to one common orientation sign, is

```math
H=f(W+A+B)-f(W+A)-f(W+B)+f(W).
```

It belongs to $`\{-1,0,1\}`$. For $`\sigma=v\bmod3`$ the complete nonzero entries are

| $`\sigma`$ | $w$ with $H=1$ | $w$ with $H=-1$ | Sum of $H/w$ |
| --- | --- | --- | --- |
| 1 | none | 9, 18, 36, 54, 81, 108 | $-19/81$ |
| 2 | 3, 12, 96 | 9, 18, 36, 72, 81 | $535/2592$ |

Here are details for reproducing the table independently of the magnitudes of $u,v$. Write $`\lambda=u/v`$. Row $k$ before the tie has length $`\max(0,i+u-\lfloor\lambda(k-j)\rfloor)`$. Count ordinary colours first.

* For $k\lt j$ use this length modulo three, with $`u\equiv-\sigma\pmod3`$.
* In rows $j,\ldots,j+v-1$ the character sum equals that of just $`\sigma`$ rows starting at $j$, each of length $i+u$. In fact, after multiplying by $`(1-\zeta)\zeta^j`$ the sum is
```math
\sum_{h=0}^{v-1}\zeta^{-h}
-\zeta^{i+u}\sum_{h=0}^{v-1}\zeta^{-\lfloor (u+v)h/v\rfloor}.
```
  Both sums without their prefactors equal $`\sum_{h=0}^{\sigma-1}\zeta^{-h}`$. In the second sum multiplication by $`(u+v)/3`$ permutes the residues modulo $v$, giving the exponents $`-\lfloor3h/v\rfloor`$ modulo three.
* Row $j+v+h$ for $h\ge0$ has length $`\max(0,i-\lfloor\lambda h\rfloor)`$.
* Now apply the fixed label changes to the **actual** first four rows using their lengths modulo three, and include the initial $`(1,0,0)`$. All discarded vectors have equal coordinates and cannot affect $H$.

The few floors needed outside the middle sum have arguments $`\lambda h`$ with $`\lvert h\rvert\le5`$. They are constant on the stated interval since its endpoints are Farey neighbours. [The exact verifier](check.py) uses $27/17$ in these floors.

The omitted pairs of difference $(u,v)$ cost at most $`(151/2592)d`$, by subtracting the retained weights $1/w$ from one. The smaller absolute table sum minus this tail is $4/27$. Together with the other inversions this proves (1).

## 4. The actual slope and a finite certificate

Now let $`\theta=\alpha`$. Then $`\eta\le2^{1-p}`$, $`M\le2^{1-u}`$ and $`D\le 2^{6p+14}`$, since each convergent error in the linear form is smaller than one and the two errors have opposite signs. By (1),

```math
\lvert \rho-R(p/q)\rvert\le M\le2^{1-u}.
```

Whenever the left side is nonzero, a rational $`\rho=A/B`$ must satisfy

```math
\frac1{BD}\le\lvert \rho-R(p/q)\rvert,
\qquad B\ge 2^{r-5p-15}. \tag{2}
```

For the finite assertion suppose the partial quotient **after** $r/s$ is at least two. Then the error $`\lvert s\alpha-r\rvert`$ is less than half of $`\lvert q\alpha-p\rvert`$, by the continued fraction recursion. Also $`\lvert q\alpha-p\rvert>1/(q+s)`$. Hence

```math
1>\lvert u-v\alpha\rvert>\frac1{4s},
\qquad
d/M=1-2^{-\lvert u-v\alpha\rvert}>\frac1{8s}.
```

The last step uses concavity on $[0,1]$. If $`2^p>1024s`$, the lower bound in (1) is positive since $`(4/27)/(8s)>16\cdot 2^{-p}`$.

Index the convergents starting at zero. At indices 1952 and 1953 the two numerators and denominators $p,q,r,s$ end respectively in 76942, 25565, 35035, 79297. The partial quotients at 1953 and 1954 are 9 and 2. The [integer certificate](check.py) verifies the congruence on the full integers, $`2^p>1024s`$ by bit length, and $`r-5p-15>10^{1000}`$. Thus (2) gives the stated bound.

To reproduce this step, the certificate encloses $`2^{8192}\log((d+1)/(d-1))`$ for $d=3,2$ by summing the first 4097 terms of

```math
2^{8193}\sum_{k\ge0}\frac{d^{-2k-1}}{2k+1}.
```

Rounding down loses less than one per term and the omitted geometric majorant is smaller than two. The two rational endpoints for the log ratio have the same continued fraction digits through index 1954. A continued fraction cylinder is an interval, so these digits hold for $`\alpha`$. The finite conclusion uses neither a logarithmic forms estimate nor a distribution assumption on the digits.

## 5. The infinite criterion

For all sufficiently large pairs of convergents satisfying the congruence, the two quantities $\rho$ and $R(p/q)$ are distinct, even without a requirement on the following digit. Indeed the [Baker–Wüstholz bound, Theorem 5.2.3 here](https://webspace.science.uu.nl/~beuke106/diophantine/LinearForms.pdf) gives

```math
\lvert a\log 2-b\log 3\rvert\gg (\max(a,b))^{-C}
```

for positive integers $a,b$ and an absolute $C$, since powers of 2 and 3 cannot coincide. Applied at $(p,q)$ this gives $`s\ll p^C`$ by $`\lvert q\alpha-p\rvert\lt 1/s`$. Applied at $(u,v)$ it gives $`d/M\gg p^{-C'}`$ for a fixed $C'$. This dominates the exponentially small $8\eta$ in (1). Equation (2) proves the irrationality criterion.

Suppose now $`r\ge (5+\epsilon)p`$ infinitely often with the congruence. Assume for contradiction that $`\rho`$ is algebraic. Set $`X=2^{3p},\ Y=3^{3q},\ P=D R(p/q)\in\mathbb Z`$. For the integer vector

```math
\mathbf{x}=(P,XY,X,Y,1)
```

take the coordinate forms at 2 and 3. At infinity take the last four coordinates and

```math
P-1728\rho(XY-X-Y+1).
```

Each system is linearly independent. Since the last four entries have no prime factors outside 2 and 3, their products of absolute values over these three places are one. The nonarchimedean factors for $P$ are at most one. The full product is at most

```math
D\lvert R(p/q)-\rho\rvert \le 2^{15+5p-r}\le 2^{15-\epsilon p}.
```

This is at most $`\|\mathbf x\|_\infty^{-\delta}`$ for some fixed $`\delta>0`$ for all sufficiently large such pairs, since $`\|\mathbf x\|_\infty\ll 2^{6p}`$. The [p-adic Subspace Theorem, Theorem 9.2 here](https://pub.math.leidenuniv.nl/~evertsejh/dio17-9.pdf) puts infinitely many vectors in a single proper rational subspace. Take a fixed nonzero rational relation on it.

The coefficient of $P$ cannot vanish. Otherwise division by $XY$ and passage to the limit first remove the $XY$ term. A remaining relation $aX+bY+c=0$ would require $a+b=0$ since $X/Y\to1$. But $`\lvert X-Y\rvert\to\infty`$ by the same logarithmic forms bound at $(p,q)$, forcing all coefficients to vanish. Thus the relation involves $P$. Dividing by $XY$ now gives $`1728\rho\in\mathbb Q`$, contradicting (2).

## 6. Nearby orders

For almost every $`\theta\in(19/12,8/5)`$ the congruence in the criterion occurs with $r/p$ arbitrarily large. Here is a direct proof. Write $w_n=p_n+q_n$ modulo three. Two consecutive residues cannot both vanish by the determinant identity. If $w_n=0$, prescribe next digit 1 to obtain a nonzero residue. When $`w_n\ne0`$, choose the next digit $a$ in $`\{K,K+1,K+2\}`$ so that $`w_{n-1}+(a+1)w_n=0`$. This forces a desired pair with $`r/p\ge K`$ in at most two digits.

For any fixed $K$ this prescription has uniformly positive conditional probability in every continued fraction cylinder with respect to Lebesgue measure. Indeed the tail coordinate $z\in(0,1)$ parametrizes that cylinder by $`(p_n+p_{n-1}z)/(q_n+q_{n-1}z)`$, whose derivative in absolute value has maximum to minimum ratio at most four. Only finitely many prescribed words occur. Splitting into successive two-digit blocks, the measure of avoiding success for $m$ blocks decays geometrically. Applying this after every starting block and intersecting over integer $K\ge2$ proves the assertion.

For any such $`\theta\ne\alpha`$, $`d/M\to1`$ because $u/v$ tends to $`\theta`$. Thus (1) gives distinct-from-target rational approximations with error at most $`\exp(-c r)`$ and denominator at most $`\exp(C p)`$ for fixed positive $c,C$ and sufficiently large indices. Along a subsequence with $`r/p\to\infty`$ these imply irrationality by integer separation, then the Liouville property. The order used for the original problem is the exceptional point at which the two exponential rates agree. Almost-everywhere information does not settle that point.

## Verification and limits

Run `python3 check.py` in this directory. It checks the initial jumps, the two small swap tables and the continued fraction certificate with integer and rational arithmetic. The general arguments above are written proofs. There has been no independent review or Lean verification of this work.

[Screen and source notes](SOURCES.md) record the distinction from the earlier exact density formula.
