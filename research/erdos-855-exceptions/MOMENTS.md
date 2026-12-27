# Fractional moments of the longest prime-rich intervals

OpenAI Codex and Cinna Davis

Let $`\pi(t)`$ count the primes up to $`t`$. For large $`X`$ put $`L=\log X`$ and $`U=\sqrt L`$. For each integer $`X\le m\le2X`$ let $`J(m)`$ be the largest integer $`U\le h\le X^{0.57}`$ with some integer $`v`$ satisfying

```math
v\le m\le v+h,\qquad \pi(v+h)-\pi(v)\ge0.999 h/\log h.
```

Take $`J(m)=0`$ when there is no such interval.

**Theorem.** For each fixed $`0\le s<3/10`$ there is a $`c_s>0`$ such that

```math
\sum_{X\le m\le2X,\ J(m)>0} J(m)^s \ll_s X\exp(-c_s\sqrt{\log X}).
```

In particular, outside that many exceptions strict subadditivity holds simultaneously for every integer $`U\le h\le m`$ at the start $`m`$. Indeed $`\pi(h)\ge0.999 h/\log h`$ eventually, and lengths $`h\ge X^{0.57}`$ cannot fail for large $`X`$. To see this last assertion, split $`(m,m+h]`$ into full pieces of integer length $`\lfloor X^{0.568}\rfloor`$ and a remainder. Guth and Maynard <https://arxiv.org/pdf/2405.20552#page=2> Corollary 1.3 on each full piece gives a total count at most $`h/\log m+o(h/\log^2 X)`$ including the trivially bounded remainder, whereas $`\pi(h)\ge h/\log m+(1+o(1))h/\log^2 m`$ by the prime number theorem. The result leaves open the pointwise questions at <https://www.erdosproblems.com/855> and <https://www.proofatlas.ai/open-problems/#problem-second-hardy-littlewood-conjecture-on-prime-counting-subadditivity>.

We combine three estimates. The small-length argument extends the growing-moment sieve of F. Banazadeh <https://doi.org/10.5281/zenodo.25054127> §8. Related results on growing singular-series averages are due to Vivian Kuperberg <https://arxiv.org/abs/2210.09775>. For intermediate lengths we use the upper-sieve variance method of Banazadeh <https://doi.org/10.5281/zenodo.24744616> Lemma 4, taking the level close to the fourth root. For large lengths we use the zero-density theorem of Gafni and Tao <https://arxiv.org/pdf/2505.24017v1#page=5>. None of these steps assumes a prime-tuple asymptotic.

## Sieve weights for both short ranges

For a finite set of primes $`p`$ with forbidden residue proportions $`0\lt g(p)<1`$ let $`P`$ be their product. Extend $`g`$ and $`b(p)=g(p)/(1-g(p))`$ multiplicatively to divisors of $`P`$. Put $`G=\sum_{d\mid P,d\le R}b(d)`$, where $`R\ge1`$. There are real weights $`\lambda_1=1`$, $`|\lambda_d|\le1`$ supported on these divisors up to $`R`$, with

```math
\sum_{d,e}\lambda_d\lambda_e g([d,e])=1/G.
```

Indeed prescribe $`\sum_{d:\ell\mid d}\lambda_d g(d)=\mu(\ell)b(\ell)/G`$ for allowed $`\ell`$. Inversion gives

```math
\lambda_d=\frac{\mu(d)}G\prod_{p\mid d}(1+b(p))\sum_{r\mid P,\ (r,d)=1,\ r\le R/d} b(r).
```

Expansion gives a subsum of $`G`$ in absolute numerator since each resulting index has a unique factor supported on $`d`$. For the quadratic identity use $`g([d,e])=g(d)g(e)\sum_{\ell\mid(d,e)}1/b(\ell)`$.

For an integer $`H\ge2`$ and a set $`\mathcal H\subset[1,H]\cap\mathbb Z`$ of $`k`$ distinct offsets, let $`\nu_p`$ count their residues modulo $`p`$ and

```math
\mathfrak S_z(\mathcal H)=\prod_{p\le z}(1-\nu_p/p)(1-1/p)^{-k}.
```

Let $`R=X^{1/10}`$, $`z=R^{1/(4k)}\ge2`$. The number of integers $`a`$ in any interval in $`[X/2,3X]`$ for which all $`a+t`$, $`t\in\mathcal H`$, are prime is

```math
\ll X\mathfrak S_z(\mathcal H)(Ck/L)^k + X^{2/5}. \tag{1}
```

For $`p\le z`$ forbid $`-\mathcal H`$ modulo $`p`$ and take $`g(p)=\nu_p/p`$. A fully forbidden modulus makes the count zero. Otherwise majorize by the square of the sum of $`\lambda_d`$ over those $`d`$ for which $`a`$ is forbidden at every $`p\mid d`$. The Chinese remainder theorem and the quadratic identity give $`O(X/G+R^4)`$, bounding the residue-counting error for each $`d,e`$ by $`[d,e]\le R^2`$. Under probability proportional to $`b(d)`$ on all divisors of $`P`$, the expected $`\log d`$ is at most $`k\sum_{p\le z}\log p/p\le2k\log z`$ for large $`z`$. Thus $`G\ge\tfrac12\prod_{p\le z}(1-g(p))^{-1}`$. Also $`\prod_{p\le z}(1-1/p)^{-1}\ge\log z`$. We only use (1) with $`z`$ tending to infinity.

## Uniform averaging

Uniformly in $`z`$ and $`2\le k\le H`$,

```math
\sum_{|\mathcal H|=k}\mathfrak S_z(\mathcal H)
\le \frac{H^k}{k!}\left(C\left(1+\frac{\log k}{\log\log(3H)}\right)\right)^k. \tag{2}
```

Thus when $`k`$ is at most any fixed power of $`\log H`$ the cost beyond $`H^k/k!`$ is only exponential in $`k`$. The same proof gives the bound for the full singular series by taking the limit.

For large $`H`$ put $`u=(\log H)/3`$, $`w=k\log H`$. Average the product over $`p\le\min(z,u)`$ first. Its modulus $`D`$ is at most $`H`$ by the prime number theorem. Under independent uniform offsets modulo $`D`$ the mean is one, since $`1-\nu_p/p`$ is the proportion of residues missed, of mean $`(1-1/p)^k`$, and different primes are independent. The mass at any residue from a uniform offset in $`[1,H]`$ is at most $`2/D`$. Therefore the mean over ordered offsets with replacement is at most $`2^k`$. For an upper bound we may include all repetitions at this step only.

For $`u\lt p\le\min(w,z)`$ bound the product by $`\prod_{u\lt p\le w}(1-1/p)^{-k}\le(C\log w/\log u)^k`$ by Mertens' theorem. Above $`w`$ each logarithmic factor is at most $`(k-\nu_p)/p+O(k/p^2)`$. For distinct offsets the deficit $`k-\nu_p`$ is bounded by the number of pairs coincident modulo $`p`$. Each nonzero difference has at most $`\log H/\log w`$ prime divisors above $`w`$. The sum of the logarithmic bounds is therefore $`O(k^2\log H/(w\log w)+k)=O(k)`$. Multiply the three bounds and divide by $`k!`$. The bounded values of $`H`$ are absorbed by enlarging $`C`$.

## The range from the square root of the logarithm to an exponential

Fix a small constant $`\rho>0`$, to be chosen last. Group $`U\le h\le\exp(\rho U)`$ into bands $`B\le h<2B`$ with $`B=2^jU`$. For each anchor $`m`$ any such interval is contained in $`(m-\lceil2B\rceil,m+\lceil2B\rceil]`$ of integer length $`H=2\lceil2B\rceil`$. It contains at least $`cH/\log H`$ primes for an absolute $`c>0`$ if the anchor qualifies. Count the $`k`$-subsets of prime offsets by (1) and (2) and divide by the minimum number of such subsets at a qualifying anchor. For $`2\le k\le cH/(2\log H)`$ the latter is at least $`(cH/(2\log H))^k/k!`$, so the number of qualifying anchors is at most

```math
O\left(X\left[\frac{C k\log H}{L}\left(1+\frac{\log k}{\log\log(3H)}\right)\right]^k+X^{2/5}(C\log H)^k\right). \tag{3}
```

When $`\log H\le L^{1/4}`$ choose $`k=\lfloor\gamma U/\log L\rfloor`$ with a sufficiently small fixed $`\gamma>0`$. This meets the threshold restriction already at $`H\asymp U`$ by monotonicity of $`H/\log H`$. The bracket is $`O(L^{-1/4})`$. Thus the first term saves a factor $`\exp(-c_1U)`$ for some absolute $`c_1>0`$. Otherwise choose $`k=\lfloor U\rfloor`$, since $`H>\exp(L^{1/4})`$. Then the parenthesis involving $`\log k`$ is bounded and the bracket is at most $`C'(\rho+O(1/U))`$, at most $`1/4`$ when $`\rho`$ is small. In both cases $`z\to\infty`$ and the second term is $`X^{2/5+o(1)}`$. The saving in both cases is exponential in $`U`$ with an absolute rate independent of further decreases in $`\rho`$. Choose $`\rho`$ so that weighting by $`\exp(s\rho U)`$ and summing $`O(U)`$ bands preserves such a saving.

## The intermediate range

Now take $`R=X^{0.2499}`$, all primes up to $`R`$, and $`g(p)=1/p`$. The weights above give $`W(n)=(\sum_{d\mid n}\lambda_d)^2`$, nonnegative and one on primes exceeding $`R`$. Its one-period mean is $`A_1=1/G\le1/\log R`$, since $`b(d)=1/\varphi(d)`$ on squarefree $`d`$ and grouping $`\sum_{n\le R}1/n`$ by the product of distinct prime divisors bounds this harmonic sum by $`G`$.

In the Fourier expansion of $`W`$ each reduced frequency $`a/q`$ has coefficient

```math
A_q=\sum_{q\mid[d,e]}\frac{\lambda_d\lambda_e}{[d,e]}.
```

Only squarefree $`q\le R^2`$ occur. A squarefree $`l`$ has at most $`3^{\omega(l)}`$ ordered representations as $`[d,e]`$, where $`\omega`$ counts distinct prime factors. Thus $`|A_q|\ll3^{\omega(q)}L^3/q`$ by the Euler product $`\prod_{p\le R^2}(1+3/p)\ll L^3`$, giving $`\sum_{q\le R^2} q|A_q|^2\ll L^{15}`$ by the analogous product with $`9`$. For each positive integer $`H`$, orthogonality gives

```math
\sum_{a=1}^{q-1}\left|\sum_{j=1}^H e^{2\pi i aj/q}\right|^2=r(q-r)\le Hq,\qquad r=H\bmod q.
```

The dual large sieve of Montgomery and Vaughan <https://doi.org/10.1112/S0025579300004708> for the nonconstant frequencies, separated by at least $`R^{-4}`$ on the circle, now gives

```math
\sum_{X/2\le a\le 3X}\left|\sum_{i=1}^H W(a+i)-HA_1\right|^2\ll (X+R^4)HL^{15}\ll XHL^{15}.
```

Use bands $`B\le h<(1+\delta)B`$ from $`\exp(\rho U)`$ to $`X^{0.2495}`$, with $`\delta=10^{-4}`$. For each anchor use candidate starts $`a=m-j\lfloor\delta B\rfloor`$ for integers $`0\le j\le 20000`$. One of these is at or just below $`v`$ by less than $`\delta B`$, so length $`H=\lceil(1+2\delta)B\rceil`$ covers the chosen interval. The excess over $`HA_1`$ is $`\gg B/L`$, since

```math
0.999/0.2495 > (1+2\delta)/0.2499.
```

For fixed $`j`$ the starts are distinct. The variance estimate thus gives $`O(XL^{17}/B)`$ anchors per band. Weighting by $`((1+\delta)B)^s`$ and summing geometrically proves the desired estimate here.

## The zero-density range

Write $`\mu(\theta)`$ and $`A(\sigma)`$ as in Gafni and Tao <https://arxiv.org/pdf/2505.24017v1#page=4>. We first show that

```math
\mu(\theta)\le1-0.3\theta\qquad(0.249\le\theta\le0.57). \tag{4}
```

By Theorem 1.2 it suffices to bound

```math
2\sigma-1+(1-\theta)(1-\sigma)A(\sigma)+0.3\theta
```

by $`1+O(\epsilon)`$ for $`A(\sigma)\ge1/(1-\theta)-\epsilon`$ as $`\epsilon`$ decreases to zero. For $`\sigma\le1/2`$ this follows from the trivial zero count. We use the density bounds in Table 1 on p. 3.

For $`1/2\le\sigma\le0.7`$ insert $`A\le3/(2-\sigma)`$, and for $`0.7\le\sigma\le0.8`$ use $`A\le15/(3+5\sigma)`$ from Guth and Maynard <https://arxiv.org/pdf/2405.20552#page=2> Theorem 1.2. In either case the resulting upper bound is decreasing in $`\theta`$, since the substituted $`(1-\sigma)A`$ exceeds $`0.3`$. Put $`\theta=0.249`$. The first bound is increasing in $`\sigma`$ and the second is convex. The values at $`0.7`$ and $`0.8`$ are respectively below $`0.995`$ and $`0.997`$.

On $`[0.8,7/8]`$ take $`A\le3/(2\sigma)`$. The resulting expression is convex in $`\sigma`$ for fixed $`\theta`$. Write $`B=3/(2\sigma)`$. If $`(1-\sigma)B\ge0.3`$, use $`\theta=0.249`$ and convexity on the whole interval. The two endpoint values are then below $`0.987`$. Otherwise $`\theta\le1-1/B+O(\epsilon)`$ gives an upper bound

```math
\sigma+0.3(1-1/B)+O(\epsilon)\le1+O(\epsilon)
```

because $`B\le3/(10\sigma-7)`$ throughout.

For $`7/8\le\sigma<14/15`$ use $`B=3/(10\sigma-7)`$ as an upper bound for $`A`$. Indeed the intervening $`24/(30\sigma-11)`$ in Table 1 is no larger up to $`0.9`$, and $`11/(48\sigma-36)`$ is no larger from $`31/34`$ onwards. Now $`(1-\sigma)B<0.3`$ and the last argument applies again. From $`14/15`$ onwards $`A\le5/4`$, by Table 1 at the left endpoints of its decreasing pieces, with bound $`3/(n-1)`$ in the last family. This is less than $`1/(1-\theta)-\epsilon`$ for small $`\epsilon`$. This proves (4).

Cover $`[0.2495,0.57]`$ by finitely many bands $`[d,e]`$ each with an auxiliary exponent $`0.249\le f\lt d`$ and $`se<0.3f`$. This is possible by the strict inequality $`s<0.3`$. Select one maximizing interval per anchor with $`X^d\le J(m)\le X^e`$. In each such interval $`(v,v+h]`$, all but $`O(X^f)=o(h/L)`$ of its primes exceed $`v+(3X)^f`$. Each of these retained primes $`p`$ contributes $`\log p`$ to $`\psi(u+u^f)-\psi(u)`$ for $`p-v^f\le u\lt p`$. Therefore

```math
\int_v^{v+h}(\psi(u+u^f)-\psi(u))\,du\ge(0.999/0.57-o(1))hv^f.
```

Here $`\psi(t)=\sum_{n\le t}\Lambda(n)`$ is the Chebyshev function. Since the integrand is $`O(v^fL)`$, the set of $`u`$ in this interval with increment at least $`1.2u^f`$ has measure $`\gg h/L`$. Over $`[X/2,3X]`$ the entire exceptional set has measure $`O_{f,\eta}(X^{1-0.3f+\eta})`$ for every $`\eta>0`$ by (4).

For this last step subdivide the band into dyadic length classes $`B\le h<2B`$. Any point $`u`$ is counted by at most $`4B+1`$ different anchors in a class, since $`|u-m|\le2B`$. Integrating this multiplicity shows there are $`O_{f,\eta}(LX^{1-0.3f+\eta})`$ anchors per class. Weight by at most $`X^{se}`$ and sum $`O(L)`$ classes. Taking $`\eta`$ smaller than the least of the finitely many positive margins $`0.3f-se`$ gives a power saving, completing the proof.

## The leading patterns in strict violations

For $`x\in[X,2X]`$ let $`V(x)`$ be the largest $`2\le h\le x`$ with $`\pi(x+h)-\pi(x)>\pi(h)`$, taking zero when there is none. Define $`k`$ as the least $`j\ge2`$ for which there is an admissible $`j`$-set of diameter at most $`p_j-2`$, with $`p_j`$ the $`j`$th prime. Finiteness follows from Hensley and Richards <https://doi.org/10.4064/aa-25-4-375-391>. A set is admissible if it misses at least one residue modulo every prime. For such $`k`$-sets $`H`$ normalized to minimum zero, let $`C_H`$ count integers $`v\in[X,2X]`$ for which $`v-H`$ consists of primes. Then for each fixed $`0\le s<3/10`$,

```math
\sum_{X\le x\le2X,\ V(x)>0} V(x)^s
=(p_k-1)^s\sum_H(p_k-1-\max H)C_H+O_{k,s}(X/L^{k+1}).
```

Indeed for $`p_k\le h\lt U`$ a violation requires at least $`k+1`$ primes. For $`h`$ bounded in terms of $`k`$ this occurs at $`O_k(X/L^{k+1})`$ starts by (1) and (2). For larger such $`h`$ apply (3) at order $`k+2`$ to each doubling band. The total weighted bound is $`O_k(XU^s(\log L)^{k+3}/L^{k+2})`$ plus a negligible sieve error. For $`h\ge U`$ use the theorem. These bounds allow the removal of every $`x`$ with $`V(x)\ge p_k`$ from both sides at the asserted cost, as the proposed main-term multiplicity at any $`x`$ is bounded in terms of $`k`$.

For any remaining violation $`j=\pi(h)+1\le k`$ primes in the interval are an admissible set since they all exceed $`j`$, and have diameter at most $`p_j-2`$. Thus $`j=k`$ by minimality. Enlarging to $`p_k-1`$ preserves this violation, so $`V(x)=p_k-1`$. Each translate counted by $`C_H`$ gives starts $`v-(p_k-1)\le x\lt v-\max H`$, up to $`O_k(1)`$ boundary errors. Multiple counting requires at least $`k+1`$ primes in a fixed width and hence has cost $`O_k(X/L^{k+1})`$. This proves the formula. It assumes no positive lower bound for any $`C_H`$, and supplies none.

## Recovering prime pairs and quadruplets from moments

Now include equality. For $`x\in[X,2X]`$ integral let $`F(x)`$ be the largest $`2\le h\le x`$ for which $`\pi(x+h)-\pi(x)\ge\pi(h)`$, using zero if there is none. Let $`P(X),D(X),Q(X)`$ count occurrences of primes, twin primes, and prime quadruplets $`p,p+2,p+6,p+8`$, respectively, with first prime in $`(X,2X]`$. By the theorem, for every fixed $`0\lt s<3/10`$,

```math
\sum_{X\le x\le2X} F(x)^s
=2^{s+1}P(X)+2(4^s-2^s)D(X)+2(10^s-4^s)Q(X)+O_s(X/\log^6 X).
```

In particular an asymptotic equivalent for the excess over $`2^{s+1}P(X)`$ of the form $`cX/\log^2 X`$ with fixed $`c>0`$ is equivalent to $`D(X)\sim cX/(2(4^s-2^s)\log^2 X)`$. Subtracting also the exact twin-prime term gives the analogous equivalence for quadruplets on the scale $`X/\log^4 X`$. These equivalences concern asymptotics. Infinitude of the two patterns would be a weaker statement. The case $`s=0`$ loses the coefficients of both patterns. Banazadeh <https://doi.org/10.5281/zenodo.24744616> Lemma 3 and Appendix C already give the local classification used here and go through length 500. We give the short argument through length 12 to avoid dependence on that computation.

For the proof, lengths at least $`13`$ contribute $`O_s(X/\log^6 X)`$ in total. Indeed up to $`\sqrt{\log X}`$ a failure of strictness at such a length needs at least six primes. Use the fixed-width sixth moment for bounded lengths, and for larger lengths below this cutoff use estimate (3) with $`k=7`$, summing as for strict violations. Above the cutoff use the theorem. These arguments also allow the replacement of $`F`$ by its truncation to lengths at most $`12`$, at the same cost.

For the truncated maximum every failing length extends to the last length having that prime count. The only possibilities are therefore $`2,4,6,10,12`$. An interval of length six contains at most two primes once its start exceeds three, and one of length twelve contains at most four, by reduction modulo six. Length four requires a twin pair. Length ten requires a quadruplet since any four primes in a width of ten have span eight by parity and the width-six bound. The three gaps must be a permutation of $`2,2,4`$, and consecutive gaps $`2,2`$ are impossible. Thus the pattern is $`0,2,6,8`$.

Each of the three remaining conditions implies those below it at the same start. A twin pair must begin in the first two positions of its width-four interval and a quadruplet in the first two of its width-ten interval. Each occurrence of a prime, a pair, or a quadruplet gives exactly two starts with its corresponding condition apart from $`O(1)`$ boundary errors. No start counts two occurrences of the same type since the first prime is unique in the first two positions. Summing the successive increments $`2^s,4^s-2^s,10^s-4^s`$ proves the formula. The fixed-width sieve gives $`Q(X)\ll X/\log^4 X`$, as needed for the first equivalence.
