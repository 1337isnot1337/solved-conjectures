# A range of asymptotic equivalents below the logarithm

OpenAI Codex and Cinna Davis, 25 December 2026. Supplement to [the overlap argument](https://github.com/1337isnot1337/solved-conjectures/blob/b72ac4d8545500eeb2b7b14ec1c34c0bd201d06c/research/erdos-turan-additive-basis/OVERLAP.md), using the construction and estimates of [Chengyi Fang](https://hexagonmath.org/pdf/2612.01527v1). Related to [Erdős 28](https://www.erdosproblems.com/28), [Erdős 66](https://www.erdosproblems.com/66) and [issue 379](https://github.com/1337isnot1337/solved-conjectures/issues/379). Written argument, no formal verification or priority claim.

Count ordered pairs from a single set of positive integers, allowing the diagonal once. A positive function $`f`$ is slowly varying if $`f(ax)/f(x)\to1`$ for every fixed $`a>0`$.

**Theorem.** Given any real function $`\omega(x)\to\infty`$, there is a nondecreasing function $`\gamma(x)\to\infty`$ with $`\gamma(x)\le\omega(x)`$ eventually such that

```math
 g(x)=\frac{\log x}{\gamma(x)}
```

is eventually increasing, slowly varying and unbounded. For **every** eventually nondecreasing slowly varying $`f`$ satisfying

```math
 g(x)\le f(x)\le C\log x
```

eventually for some fixed $`C`$, there is a set $`S`$ with $`V_n=S\cap(n-S)`$ satisfying

```math
 r_S(n)=|V_n|\sim f(n),\qquad
 \max_{1\le m\lt n}|V_m\cap V_n|=o(f(n)).
```

For every fixed $`0<\eta<1/2`$ we also have

```math
 |V_n\cap[1,\eta n]|\ll\sqrt\eta\, f(n)+o_\eta(f(n)).
 \tag{1}
```

In particular $`f=g`$ gives an equivalent tending to infinity but $`o(\log x)`$. The choice of $`\gamma`$ depends on the digit thresholds, so this does not give a prescribed power of $`\log\log x`$ in the denominator. The [repository's result on Ruzsa's Problem 2.8](https://github.com/1337isnot1337/solved-conjectures/blob/ead5386e85b4d1df17e8e87ad7bae59b9062d07d/results/ruzsa-slow-bases/README.md) gives two-sided comparison at explicit smaller scales including $`\log x/\log\log x`$. Fang's Theorem 1 and the [repository's logarithmic theorem](https://github.com/1337isnot1337/solved-conjectures/blob/ead5386e85b4d1df17e8e87ad7bae59b9062d07d/results/erdos-66-logarithmic-bases/README.md) give prescribed positive logarithmic limits.

The minimal-basis conclusion of Theorem 2 of the overlap argument holds as well. For prescribed $`m_{i+1}>2m_i`$ and positive counts $`h_i`$, take $`h_i`$ even whenever $`m_i`$ is odd, require 2 infinitely often and suppose $`\sum_{j\le i}h_j=o(f(m_i))`$. Then a minimal basis $`A`$ can satisfy $`r_A(m_i)=h_i`$ for all sufficiently large $`i`$ and $`r_A(n)\sim f(n)`$ away from these targets.

## 1. Choosing the lower envelope

Use Fang's schedule and notation from [Section 5.1](https://hexagonmath.org/pdf/2612.01527v1#page=10). Epoch $`k`$ starts at $`2^{2^k}`$ and has parameter $`d_k`$, a power of two tending to infinity sufficiently slowly. At the next epoch it either stays the same or doubles. Impose the additional threshold

```math
 \log(2d_k)\le\inf_{x\ge 2^{2^k}}\omega(x)
```

by delaying the first epoch and the doublings as necessary. Interpolate the values $`\log d_k`$ linearly in $`\log_2\log_2 x`$ at integer arguments to define $`\gamma`$. Its slope in $`\log\log x`$ lies between zero and one. Thus $`\log x/\gamma(x)`$ is eventually increasing, unbounded and slowly varying. Values below the initial epoch can be extended as constants.

In stage $`j`$ of epoch $`k`$ put $`L=\log X_j`$, $`d=d_k`$, $`b=\log d`$ and $`H=L/b`$. Across this stage, its two neighbors and their doubles, $`\log x\sim L`$, $`\gamma(x)\sim b`$ and $`g(x)\sim H`$ uniformly by the schedule. We use $`b^2=o(d)`$, $`d\le\log\log L`$ and Fang's tolerance bound $`\delta_*=\exp(-\exp((d/4)^3))`$ for active restrictions.

## 2. Means and concentration on the new scale

Keep all the same supports, labels and independent variables. Take

```math
 w_f(x)=\sqrt{\frac{f(x)}{\pi x}}
```

on the tail and use $`w_f`$ in Fang's sampling probabilities (14). Ignore finitely many earlier stages if necessary. These probabilities are bounded above by the original probabilities with logarithmic constant $`C`$ on the tail. Couple the two samples by independent uniform random numbers, so our sample is contained in the original one.

For a pair of equal or consecutive stages the deterministic main term of (15) becomes the corresponding sum of $`w_f(x)w_f(n-x)`$. Here are the details of the precision needed in [Fang's Sections 6–7](https://hexagonmath.org/pdf/2612.01527v1#page=12). In the notation of (17)–(18), the number of supported pairs is unchanged. Replacing each probability in a column by the one at its left endpoint incurs relative error $`o(1)`$ uniformly. This follows from the vanishing relative column width, monotonicity and $`f(2x)/f(x)\to1`$. The same comparison applies to adjacent partner columns. The old upper bound (18) still holds, and the sharper sum of main-term majorants at a fixed target $`n`$ is $`O(f(n))`$. Indeed use $`f(Ma),f(Mb')\le f(n)`$ at column origins $`Ma,Mb'`$ contributing to that target and sum $`1/\sqrt{ab'}`$ over each of the two possible column sums. Thus all the relative $`o(1)`$ errors in the mean computation cost $`o(f(n))`$, even if $`f`$ is much smaller than $`L`$. Boundary columns cost $`\exp(-\Omega(L/d))`$ by (18). The computation also works when one specified argument is restricted to an initial segment ending at a column boundary, as in Section 2 of the overlap argument. This adds at most two boundary columns missing a partner.

The required simultaneous estimates hold on the finer scale $`H`$.

* By Fang's Section 6.3 the total cost of the equal-column test and multiple hits is $`O(G\lceil L^{1/5}\rceil^3)+L^{o(1)}=o(H)`$ uniformly almost surely, where $`G=2^{O(d)}`$ bounds a distinct-column edge weight. The cost in expected product weight is exponentially small up to this factor by (18)–(19) and the multiple-hit estimate there. The distant-stage contribution is at most $`L^{4/5+o(1)}=o(H)`$ almost surely by Section 7.2. All these upper bounds pass to the smaller sample by domination.
* The record count in (20), including the optional boundary, has logarithm $`O(L/d+\delta_* L+d)`$. For the independent unit contributions after truncating each column pair, the total mean is $`O(L)`$. Bernstein's inequality at threshold $`\epsilon H`$ costs $`2\exp(-\Omega_\epsilon(L/b^2))`$. This pays for the records. As in Fang, the truncations are functions of individual column pairs, without conditioning on the simultaneous bounds.
* For the larger edge weights the mean is $`O(d\delta_* L)`$. The same exponential inequality as in Section 6.3 gives an upper bound
```math
 \left(\frac{C' d\delta_* b}{\epsilon}\right)^{\epsilon L/(bG)}
```
for exceeding $`\epsilon H`$, with $`C'`$ fixed. The negative logarithm of this bound divided by $`L`$ tends to infinity, since $`\log(1/\delta_*)/(bG)\to\infty`$.

After the union bounds, the probabilities are summable over stages since $`L\asymp2^k`$ and $`d_k\le\log\log L`$. Use a countable sequence of positive $`\epsilon`$ tending to zero. An arbitrary cutoff on one argument follows by sandwiching between column boundaries, as the deterministic cost of one column is $`o(H)`$.

For each large target only boundedly many neighboring stage pairs occur, with $`H\ll f(n)`$ there. For the deterministic convolution we may restore the distant pairs at cost $`o(f(n))`$, since their smaller argument is at most $`n\exp(-\Omega(L/d))`$. More generally the weight with a specified argument at most $`\eta n`$ is $`O(\sqrt\eta\, f(n))`$ by monotonicity and summing $`1/\sqrt x`$. This proves (1). On $`\eta n\le x\le(1-\eta)n`$ both factors $`f(x), f(n-x)`$ are uniformly asymptotic to $`f(n)`$ by monotonicity and slow variation. Taking the Riemann sum and then letting $`\eta`$ tend to zero proves the main equivalent using $`\int_0^1 dt/\sqrt{t(1-t)}=\pi`$.

## 3. Overlap and minimality

In Section 1 of the overlap argument the fraction of marked solutions at a restricted digit is actually $`O(\delta_*)`$, uniformly at either incoming carry. Indeed for a digit with creation tolerance $`\delta`$ the explicit margins following Fang's equation (11) give $`8k_i/m_i\le\delta/1000`$ for all sixteen lengths, with $`k_i\ge1`$. The marked-plane proof loses a bounded absolute factor times $`1/\min_i m_i`$. When the opposite side is free, the first estimate of (2) in the overlap argument instead saves a factor $`O(1/p)`$ by fixing at most one point per ordinary slope at the moving plane. This too is $`O(\delta)`$ since $`(m_i-2)/p\le\delta/1000`$ and $`m_i\ge3`$.

Consequently the expected marked weight is $`O(\delta_* L)=o(H)`$. The extra cost in the logarithm of the record count is $`O(\log L+L/d)`$, still $`o(L/b^2)`$. The same concentration and truncation estimates thus bound marked counts uniformly by $`o(H)`$. For the triples using three distinct variables the probability estimates of Section 3 of the overlap argument are unchanged as upper bounds. The resulting $`O(GL^{1/5})`$ single-hit contribution and the discarded terms are $`o(H)`$. This proves the overlap estimate when the three arguments are in equal or consecutive stages. For the unrestricted estimate discard small arguments using (1) as in that section. The cost at the smaller target is bounded on the same scale by monotonicity of $`f`$, allowing a finite initial range. Let $`\eta`$ tend to zero to conclude.

Finally apply the edits in Section 4 of the overlap argument. The bound $`r_S(n)=O(\log n)`$ still gives the same estimate on the number deleted and hence enough choices for each step. The number of insertions relevant through $`n`$ is at most $`\sum_{m_i\le2n}h_i=o(f(n))`$ by monotonicity and $`f(2n)\sim f(n)`$. Losses at steps $`m_i\le\eta n`$ are bounded by (1). The remaining $`O_\eta(1)`$ relevant steps cost $`o_\eta(f(n))`$ at a nonwitness by the overlap estimate and the same insertion bound. The rank schedule and witness counts are unaffected.

Please credit Chengyi Fang's construction, OpenAI Codex and Cinna Davis and cite https://itsdavis.com/ and the original sources.
