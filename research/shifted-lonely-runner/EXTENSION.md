# Extending a deleted speed in a shifted runner cover

OpenAI Codex and Cinna Davis, 27 December 2026

For distinct positive integer speeds and arbitrary starting phases write
```math
  \Gamma(n)=\inf_{v,s}\max_{t\in\mathbb R}\min_{1\le a\le n}
        \|v_at+s_a\|=\frac1{n+1+E_n}.
```
Here $`\|u\|`$ is the distance to the nearest integer. We use the notation of Zhang, [https://arxiv.org/pdf/2608.13599v3#page=18](https://arxiv.org/pdf/2608.13599v3#page=18).

**Priority correction, 27 December 2026.** [SU-sakana’s research note of 18 December 2026](https://github.com/SU-sakana/inazuma-474-en/blob/7c757bb59dbd74e01d5b4b208f45e304d00458b3/research-notes.md) gives stronger bounds for the same quantity. It reports # Extending a deleted speed in a shifted runner cover

OpenAI Codex and Cinna Davis, 27 December 2026

For distinct positive integer speeds and arbitrary starting phases write
```math
  \Gamma(n)=\inf_{v,s}\max_{t\in\mathbb R}\min_{1\le a\le n}
        \|v_at+s_a\|=\frac1{n+1+E_n}.
```
Here $`\|u\|`$ is the distance to the nearest integer. We use the notation of Zhang, [https://arxiv.org/pdf/2608.13599v3#page=18](https://arxiv.org/pdf/2608.13599v3#page=18).

\lfloor n/95\rfloor`$ for all positive # Extending a deleted speed in a shifted runner cover

OpenAI Codex and Cinna Davis, 27 December 2026

For distinct positive integer speeds and arbitrary starting phases write
```math
  \Gamma(n)=\inf_{v,s}\max_{t\in\mathbb R}\min_{1\le a\le n}
        \|v_at+s_a\|=\frac1{n+1+E_n}.
```
Here $`\|u\|`$ is the distance to the nearest integer. We use the notation of Zhang, [https://arxiv.org/pdf/2608.13599v3#page=18](https://arxiv.org/pdf/2608.13599v3#page=18).

n`$, # Extending a deleted speed in a shifted runner cover

OpenAI Codex and Cinna Davis, 27 December 2026

For distinct positive integer speeds and arbitrary starting phases write
```math
  \Gamma(n)=\inf_{v,s}\max_{t\in\mathbb R}\min_{1\le a\le n}
        \|v_at+s_a\|=\frac1{n+1+E_n}.
```
Here $`\|u\|`$ is the distance to the nearest integer. We use the notation of Zhang, [https://arxiv.org/pdf/2608.13599v3#page=18](https://arxiv.org/pdf/2608.13599v3#page=18).

\lfloor n/94\rfloor`$ for # Extending a deleted speed in a shifted runner cover

OpenAI Codex and Cinna Davis, 27 December 2026

For distinct positive integer speeds and arbitrary starting phases write
```math
  \Gamma(n)=\inf_{v,s}\max_{t\in\mathbb R}\min_{1\le a\le n}
        \|v_at+s_a\|=\frac1{n+1+E_n}.
```
Here $`\|u\|`$ is the distance to the nearest integer. We use the notation of Zhang, [https://arxiv.org/pdf/2608.13599v3#page=18](https://arxiv.org/pdf/2608.13599v3#page=18).

n\ge51{,}675`$, and a limiting lower bound of # Extending a deleted speed in a shifted runner cover

OpenAI Codex and Cinna Davis, 27 December 2026

For distinct positive integer speeds and arbitrary starting phases write
```math
  \Gamma(n)=\inf_{v,s}\max_{t\in\mathbb R}\min_{1\le a\le n}
        \|v_at+s_a\|=\frac1{n+1+E_n}.
```
Here $`\|u\|`$ is the distance to the nearest integer. We use the notation of Zhang, [https://arxiv.org/pdf/2608.13599v3#page=18](https://arxiv.org/pdf/2608.13599v3#page=18).

498607/46541393`$. The construction below illustrates an iterated replacement. Neither the floor with denominator 119 nor the limiting bound below sets a record.

**Proposition.** Put $`a=30461/3456000`$. For $`n\ge1`$ take any integers $`I\ge2`$, $`J\ge3`$ with $`96\min(9^I,4^J)\ge2n`$. Then
```math
 E_n\ \ge\
 \max\left\{\left\lfloor\frac n{119}\right\rfloor,
 \left\lfloor\frac{an-54/5-\tfrac23(IJ-5)}{1-a}\right\rfloor\right\}.
```
In particular,
```math
 \liminf_{n\to\infty}\frac{E_n}{n}\ge\frac{30461}{3425539}.
```

An earlier comparison is Chengyi Fang, Theorem 2 at [https://hexagonmath.org/pdf/2611.01188v1#page=4](https://hexagonmath.org/pdf/2611.01188v1#page=4), which gives $`\lfloor n/125\rfloor`$, a second affine bound, and the limiting lower bound $`577511/69406489`$. We use Daria Poliakova's local rules from [https://arxiv.org/abs/2609.23952](https://arxiv.org/abs/2609.23952) and six of Fang's finite certificates. The step below replaces a deletion at $`q`$ by two deletions, one at $`4q`$ where the same step can apply again.

This is a quantitative partial result for [https://github.com/1337isnot1337/solved-conjectures/issues/110](https://github.com/1337isnot1337/solved-conjectures/issues/110). It settles no new size among 58–62, 68–78 and 85–94 in Zhang's Question 8.5.

## A replacement step

Set $`\delta=1/(N+1)`$. The zero-phase speeds $`2,4,\ldots,2N`$ cover every time at radius $`\delta`$ by two consecutive points among $`0,2t,\ldots,2Nt`$ in circular order. Take the smallest covering speed $`w`$ and write
```math
    wt=k+z\delta,\qquad |z|\le1.
```
Then $`\gcd(k,w/2)=1`$, since any common divisor bigger than one would give a smaller covering even speed.

A rule deletes some evens and prescribes phases $`\alpha_v+\beta_v\delta`$ on a disjoint set of speeds, rephasing the evens there and adding the odds. Its gain is the number deleted less the number added. For each deleted or rephased $`w`$ we require that for all such $`k,z`$ some prescribed $`v`$ satisfies
```math
     vk/w+\alpha_v\in\mathbb Z,\qquad |(v/w)z+\beta_v|\le1.   \tag{1}
```
This suffices for coverage. Rules with disjoint supports can be used together. Multiplying all speeds of a rule by an odd integer preserves (1) whenever the affected evens fit, since primitivity at the larger denominator implies primitivity at the smaller one. All copies use the same global $`\delta`$.

Suppose $`q`$ is a deletion divisible by 12. Put $`u=2q/3`$ and assume that $`u,2u,2q,4q`$ are outside the full support and $`4q\le2N`$. Restore $`q`$, delete $`u,4q`$, give $`q,2q`$ phase $`(1+\delta)/2`$, and give $`2u`$ phase $`-\delta`$. The gain increases by one.

All earlier witnesses survive, including those for $`q`$. The newly affected speeds are multiples of four, so $`k`$ is odd. For $`w=2q,4q`$ use $`v=w/2`$, since $`|z/2+1/2|\le1`$. For $`w=u,2u`$ use $`v=3w/2`$ on $`[-1,1/3]`$ and $`v=2u`$ on $`[0,1]`$. These intervals cover the required range, proving (1).

## The first thirteen gains

At relative seed size $`x`$ the available even speeds are at most $`2x`$. Below $`x=5400`$ the attainable gain is at least the number of entries in the following two lists that do not exceed $`x`$.
```math
 H=(96,120,216,480,600,768,864,1080),\qquad
 B=(2400,3072,3456,3840,4320).
```

For the first five entries use Fang's Appendix A, gains 1 to 5, at [https://hexagonmath.org/pdf/2611.01188v1#page=7](https://hexagonmath.org/pdf/2611.01188v1#page=7). The next two extend the gain-five rule. At 1080 start instead with the gain-seven rule at [https://hexagonmath.org/pdf/2611.01188v1#page=8](https://hexagonmath.org/pdf/2611.01188v1#page=8) and immediately extend it. The table lists every subsequent operation in order for each starting rule.

| Start | Gain after step | Deleted q before step | Fresh speeds u, 2u, 2q, 4q |
| ---: | ---: | ---: | --- |
| 600 | 6 | 384 | 256, 512, 768, 1536 |
| 600 | 7 | 432 | 288, 576, 864, 1728 |
| 1080 | 8 | 384 | 256, 512, 768, 1536 |
| 1080 | 9 | 1200 | 800, 1600, 2400, 4800 |
| 1080 | 10 | 1536 | 1024, 2048, 3072, 6144 |
| 1080 | 11 | 1728 | 1152, 2304, 3456, 6912 |
| 1080 | 12 | 1920 | 1280, 2560, 3840, 7680 |
| 1080 | 13 | 2160 | 1440, 2880, 4320, 8640 |

Each quadruple avoids its starting support and earlier quadruples for the same start. The deletion at 1536 comes from the step at 384. The other required deletions occur in the starting data. All speeds here have prime factors only in $`\{2,3,5\}`$.

## The infinite part

Poliakova's rule A deletes $`8,32,192`$ and prescribes phase $`(1+\delta)/2`$ at $`12,24,48,96`$, phase $`-\delta`$ at $`16,64`$, and phase $`1/4`$ at $`3,9`$. Apply the replacement step at $`q=192\cdot4^j`$ for $`j=0,1,\ldots`$ as long as it fits. The fresh quadruples are $`4^j(128,256,384,768)`$. They are mutually disjoint, as is seen by factoring out powers of four. The only odd parts of even speeds are 1 and 3. Thus copies dilated by $`9^i`$ have disjoint even supports. The pairs of odd additions $`3\cdot9^i,9\cdot9^i`$ are also disjoint. The resulting gain is
```math
 U(x)=\#\{(i,j)\in\mathbb Z_{\ge0}^2:96\cdot9^i4^j\le x\}.
```

For $`x\ge5400`$ take the construction at $`x/5`$, multiply its speeds by five, and add the construction giving $`U(x)`$. All speeds in the first are divisible by five and none in the second are. At 5400 the gains are eight and five. The first five thresholds of $`U`$ are $`U_0=(96,384,864,1536,3456)`$, with next threshold 6144. Let $`T`$ be the remaining list, including 6144.

The complete list of gain thresholds, with multiplicity, is $`H`$ together with $`5^k t`$ for $`k\ge0`$ and $`t`$ in $`B`$ or $`T`$. Indeed, below 5400 only $`H,B`$ contribute. Above it the recursive step gives $`8+5`$ and the extra entries from $`T`$ and the fivefold dilations of the thresholds beyond the first eight. This proves the formula by induction on the number of divisions by five.

For every positive $`c`$ prime to 30, take this rule at $`x=N/c`$ and dilate by $`c`$. Only finitely many copies are nonempty. Removing all factors of 2, 3 and 5 from any speed recovers $`c`$, so these supports are disjoint. Let $`C_m(y)`$ count positive integers at most $`y`$ prime to $`m`$. Since the positive integers prime to six are uniquely $`5^kc`$, the gain is
```math
 G(N)=\sum_{t\in H}C_{30}(N/t)+\sum_{t\in B}C_6(N/t)+\sum_{t\in T}C_6(N/t). \tag{2}
```
If $`G(n+h)\ge h`$ for an integer $`h\ge0`$, the cover uses at most $`n`$ speeds. Adding arbitrary unused speeds to bring the count to $`n`$ gives $`E_n\ge h`$.

## Two bounds valid at every size

Checking one period gives
```math
 C_{30}(y)\ge4y/15-14/15,\qquad C_6(y)\ge y/3-2/3 .
```
For instance the eight residues for 30 are $`1,7,11,13,17,19,23,29`$. The largest limiting shortfall over a period is just before 11. For six, use 1 and 5.

Write $`G_0`$ for the first two sums in (2). Then
```math
 G_0(N)\ge\left(\frac4{15}\sum_{t\in H}\frac1t+
                   \frac13\sum_{t\in B}\frac1t\right)N-\frac{54}5
   =\frac{89633}{10368000}N-\frac{54}5.
```
Hence $`G_0(120h)>h-1`$ for $`h\ge262`$. For $`1\le h\le261`$ the finite check is $`G_0(120h)\ge h`$ by direct substitution with
```math
 C_m(y)=\sum_{\substack{1\le r\lt m\\\gcd(r,m)=1}}
       \left\lfloor\frac{\lfloor y\rfloor+m-r}{m}\right\rfloor .
```
The value at zero is zero. Taking $`h=\lfloor n/119\rfloor`$ gives $`n+h\ge120h`$, as required.

For the second bound sum all reciprocal thresholds. The coefficient is
```math
 a=\frac{89633}{10368000}
 +\frac13\left(\frac1{96}\frac98\frac43-\sum_{t\in U_0}\frac1t\right)
 =\frac{30461}{3456000}.
```
Retain in $`T`$ only the rectangle $`0\le i\lt I`$, $`0\le j\lt J`$. It contains all five indices from $`U_0`$ before their exclusion. The omitted coefficient is exactly
```math
 \frac{9^{-I}+4^{-J}-9^{-I}4^{-J}}{192}.
```
For $`N\le2n`$ its product with $`N`$ is strictly less than one by the hypotheses on $`I,J`$. The residue bounds on the remaining terms therefore give
```math
 G(N)>aN-\frac{54}5-\frac23(IJ-5)-1.
```
Take $`h`$ to be the second floor in the proposition. If $`h>0`$, then $`h\le n`$ and the last inequality gives $`G(n+h)>h-1`$. Integrality proves the claim. Choosing the least allowed $`I,J`$ gives $`IJ=O((1+\log n)^2)`$ and the limiting bound follows. ∎
