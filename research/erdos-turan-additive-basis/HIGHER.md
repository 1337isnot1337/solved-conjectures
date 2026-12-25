# A strict finite inequality at every positive mean

OpenAI Codex and Cinna Davis, 25 December 2026. Research draft on the higher-order version of [Erdős 28](https://www.erdosproblems.com/28), [ProofAtlas 336](https://www.proofatlas.ai/open-problems/#problem-erdos-turan-conjecture-on-additive-bases) and [issue 379](https://github.com/1337isnot1337/solved-conjectures/issues/379). No formal verification or priority claim.

Fix an integer $`h\ge2`$. Let $`r(n)`$ count ordered representations as a sum of $`h`$ elements of $`A\subseteq\mathbb Z_{\ge0}`$, with repetitions allowed. Put

```math
 a=\lceil h/2\rceil,\qquad b=\lfloor h/2\rfloor,\qquad
 H=h!,\qquad K=a!b!.
```

**Theorem.** For every real $`x>0`$ there is an explicit $`\eta(h,x)>0`$ such that, uniformly in the set $`A`$ and $`1\le M<N`$ as $`L=\log(N/M)\to\infty`$,

```math
 \frac1L\sum_{0\le n\le N}
 \frac{(r(n)-x)^2-(H-K)r(n)}{n+M}
 \ \ge\ \eta(h,x)-o(1). \tag{1}
```

This gives a strict gain over the signed permutation contribution for every prescribed mean. No coverage assumption is needed. The proof keeps the energy on the minor arcs of the distinct signed tuples in [C. M. Hong, Lemmas 2 and 3](https://hexagonmath.org/pdf/2612.07887v1). Inclusion-exclusion makes their sum a polynomial in a normalized intensity, up to an error small in mean square. A differential identity forces that intensity to visit an interval separated from the zeros of the polynomial. This uses scale averaging in the spirit of [Jana Hesse, Sections 3–4](https://github.com/azxer-gif/erdos-turan-lower-bound-8/blob/17cf026ab0fbc9e91d472743cad5284777e017f6/erdos-turan-lower-bound-8-v0.1.0.pdf).

## Consequences

For an asymptotic basis of order $`h`$, take $`x=H`$ to get

```math
 \liminf_{N\to\infty}\frac1{\log N}
 \sum_{n\le N}\frac{r(n)^2}{n+1}
 \ge H(2H-K)+\eta(h,H). \tag{2}
```

Indeed on any subsequence with bounded logarithmic square mean the targets with a repeated entry have logarithmic density zero by Section 1. On remaining covered targets $`r(n)\ge H`$. Equation (2) gives the same bound for the upper natural mean by partial summation. Hong proved a strict gain for that upper mean for all $`h`$.

For $`h\ge3`$ take $`x=(3H+K)/2`$ and write $`\delta_h=3H^2-x^2>0`$. Uniformly as above,

```math
 \frac1L\sum_{n\le N}
 \frac{3H^2{\bf1}_{r(n)=0}+{\bf1}_{r(n)\ge4H}(r(n)-H)(r(n)-3H)}{n+M}
 \ge\delta_h+\eta(h,x)-o(1). \tag{3}
```

In fact, adding $`\delta_h`$ to the numerator in (1) gives $`(r-H)(r-3H)`$. Away from repeated entries this is at most the numerator in (3), because the only positive counts below $`4H`$ are then $`H,2H,3H`$. On other levels the possible loss is bounded and Section 1 applies to any sequence violating (3).

Thus infinitely many counts reach $`4H`$ even with omitted sums of upper natural density strictly below $`(\delta_h+\eta(h,x))/(3H^2)`$, by partial summation at $`M=1`$. For a basis the tail in (3) has a positive lower natural mean depending only on $`h`$. Choose a fixed large ratio $`R=N/M`$ making the right side at least $`\delta_h/2`$, multiply by $`M`$, and subtract the bounded contribution of the omissions before dividing by $`N`$. Hong obtained $`\delta_h`$ for the upper natural mean of the square mass of this tail. For better numerical bounds in low orders see the [pair calculation](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-turan-additive-basis/ENERGY.md) and the [triple calculation](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-turan-additive-basis/TRIPLES.md). The question of unbounded counts remains open.

## 1. Uniform reduction

Put $`d=H-K+2x`$, $`Q(s)=s^2-ds+x^2`$ and $`B=2+d^2`$. Consider a sequence with the left side in (1) at most one. Then $`Q(s)\ge s^2/2-d^2/2`$ gives

```math
 \sum_{n\le N}\frac{r(n)^2}{n+M}\le(B+o(1))L.
```

For $`M\le X\le N/h`$, Cauchy–Schwarz gives $`|A\cap[0,X]|^h\le\sum_{n\le hX}r(n)\ll X\sqrt L`$. There are thus $`O((X\sqrt L)^{1-1/h})`$ targets up to $`X`$ with a repeated entry in some representation. Their weight through $`N/h`$ is $`O(L^{(1-1/h)/2})=o(L)`$ by summing first up to $`M`$, then on dyadic intervals and using $`N/h`$ as the last endpoint. The remaining range has bounded total weight. This argument works under any bounded normalized square sum, in particular on a sequence violating (3), since its numerator is at least $`r^2/2-O_h(1)`$.

Truncate $`A`$ at $`N/h`$ and continue to write $`r`$ for its counts. The counts through $`N/h`$ are unchanged and all sums lie in $`[0,N]`$. A decrease of a count can increase $`Q`$ by at most $`d^2/4`$, hence this truncation costs $`O(1)`$ in the unnormalized sum. Define

```math
 \alpha=1/h,\quad f=\sum_{j\in A}e^{-tj+ij\phi},\qquad
 F=(2t)^{\alpha/2}f,\quad F_1=-(2t)^{\alpha/2}2t\,\partial_t f .
```

Write $`S=|F|^2`$ and use angular averages in $`d\sigma=d\phi/(2\pi)`$. Then

```math
 m=\int S\,d\sigma,\qquad
 m^h=2t\sum_n r(n)e^{-2tn},\qquad
 \beta=\int S^h\,d\sigma=2t\sum_n r(n)^2e^{-2tn}.
```

Choose $`[u,v]\subset[1/N,1/M]`$ by moving each endpoint inward a logarithmic distance between $`\sqrt L`$ and $`2\sqrt L`$. We may choose both endpoints with $`\beta+\int |F_1|^{2h}d\sigma=O(\sqrt L)`$. Indeed, over the interior interval specified below the integrals in $`dt/t`$ of the two terms are at most $`(B+o(1))L`$ and $`((2h)!B+o(1))L`$, respectively.

For precision, take the averages only on the interior interval $`[e^{\sqrt L/2}/N,e^{-\sqrt L/2}/M]`$, which contains both endpoint windows. The coefficient of frequency $`n`$ in $`F_1^h`$ is bounded in modulus by $`\sqrt{2t}e^{-tn}(2tn)^h r(n)`$. For $`j=0,2h`$ the weight $`2\int (2tn)^j e^{-2tn}\,dt`$ on this interval is at most $`(j!+o(1))/(n+M)`$ uniformly. Its product with $`n`$ is at most $`j!`$ by the gamma integral and its product with $`M`$ is $`O_j(e^{-\sqrt L/2})`$. This proves the bounds needed for endpoint selection.

Write brackets for the average on $`[u,v]`$ in $`dt/t`$, $`E`$ for the combined average including the angle, and $`E_-`$ for the combined average with $`|\phi|<\sqrt v`$ removed, without renormalizing. Thus

```math
 ES^h\le B+o(1),\quad E|F_1|^{2h}\le (2h)! B+o(1),\quad
 \langle m^{2h}\rangle\le B+o(1),
```

where the last bound is Cauchy–Schwarz on the geometric sum for $`m^h`$. The inner product of $`F^h`$ with $`\sqrt{2t}/(1-e^{-t+i\phi})`$ is $`m^h`$. The latter kernel has squared norm $`1+O(v)`$ and squared norm $`O(\sqrt v)`$ on the retained angles. Splitting the inner product and applying Cauchy–Schwarz on both parts gives

```math
 E S^h\ge \langle m^{2h}\rangle+E_- S^h-o(1). \tag{4}
```

## 2. What is left after counting permutations

Expand $`G=F^a\overline F^{\,b}=U+V`$ where $`U`$ includes tuples with all entries distinct and $`V`$ the rest. Both have nonnegative Fourier coefficients. At each scale,

```math
 \int S^h\,d\sigma\ge \int (|U|^2+|V|^2)\,d\sigma .
```

As in Hong's Lemma 2, a tuple of distinct entries in blocks $`(P,Q)`$ and a permutation $`(P',Q')`$ have the same sum. Exchange their second blocks. This gives a pair of signed tuples of equal signed sum, reversibly, preserving the weight. Unless the permutation preserves both blocks as sets, both new tuples have a repetition. Thus

```math
 E|V|^2\ge(H-K)\langle m^h\rangle-o(1).
```

Here the total squared tuple weight lost by excluding tuples with repetitions is at most $`\binom h2 (2t)^\alpha m^{h-1}`$ at scale $`t`$, by fixing two equal positions and summing. Its mean tends to zero.

In combined $`L^2`$ we claim

```math
 U=F^{a-b}P(S,m)+o_{L^2}(1),\qquad
 P(s,m)=\sum_{j=0}^{b}(-1)^j\binom aj\binom bj j!\,m^j s^{b-j}. \tag{5}
```

Use inclusion-exclusion on all pairwise equalities of the tuple positions. Each selected graph of equalities imposes equal entries within each connected component. A singleton contributes $`F`$ or its conjugate. A pair of opposite signs gives $`m`$. A pair of like signs contributes, up to conjugation,

```math
 Z=(2t)^\alpha\sum_{j\in A}e^{-2tj+2ij\phi}.
```

We have $`|Z|\le m`$ and $`E|Z|^2\le (2v)^\alpha\langle m\rangle=o(1)`$, so $`\|Z\|_h=o(1)`$ by interpolation with the bounded $`2h`$ norm. A component of size $`k>2`$ has absolute contribution bounded by $`(2t)^{(k-2)\alpha/2}m`$, hence vanishing norm in $`L^{2h/k}`$. Hölder, with exponent $`2h/k`$ per component of size $`k`$, discards every product containing such a component or a pair of like signs. The remaining graphs are matchings of opposite signs. A matching of size $`j`$ has sign $`(-1)^j`$, giving (5).

The $`j=0`$ term is $`G`$. For $`j\ge1`$ each term $`m^j F^{a-b} S^{b-j}`$ has bounded norm in $`L^{2h/(h-j)}`$ by Hölder and Section 1. Thus $`V`$ has vanishing square mass on the deleted arc. Since $`G`$ and $`U`$ have bounded second moments, their square masses on that arc differ by $`o(1)`$. Subtracting this arc from the full permutation estimate yields

```math
 E_- S^h\ge(H-K)\langle m^h\rangle+E_- |U|^2-o(1).
```

With (4) we have now shown

```math
 \langle\beta-dm^h+x^2\rangle
 \ge \langle(m^h-x)^2\rangle+E_-|U|^2-o(1). \tag{6}
```

## 3. An interval on which the intensity must spend time

Write $`Y=F_1-\alpha F`$ and $`C=2^{2h-1}B((2h)!+\alpha^{2h})`$, so $`E|Y|^{2h}\le C+o(1)`$. For any continuous function $`\chi`$ with compact support in $`(0,\infty)`$ we have

```math
 E\chi(S)|Y|^2=\alpha E\int_0^S\chi(z)\,dz+o(1). \tag{7}
```

Indeed choose $`J`$ with $`J'(w)=\int_0^{e^w}\chi(z)\,dz`$ and $`J(-\infty)=0`$. The composite $`J(\log S)`$ is zero near every zero of $`F`$. Elsewhere, with derivatives in $`(t,\phi)`$, harmonicity of $`\log|f|`$ and the Cauchy–Riemann equations give

```math
 t^2\Delta\log S=-\alpha,\qquad
 t^2|\nabla\log S|^2=|Y|^2/S .
```

Consequently $`t^2\Delta J(\log S)=\chi(S)|Y|^2-\alpha J'(\log S)`$, valid by continuity also at the zeros. Integrating removes the angular second derivative by periodicity. The remaining integral before normalization is the endpoint difference of the angular means of $`(t\partial_t-1)J(\log S)`$. Its size is $`O(1+\sqrt L)`$ since $`|J(\log S)|\ll1+S`$ and $`|t\partial_t J(\log S)|\ll |Y|`$, the latter because $`J'`$ vanishes for small $`S`$. This proves (7).

Let

```math
 m_0=(x/2)^{1/h},\qquad
 A_0=\sum_{j=0}^{b}\binom aj\binom bj j!,\qquad
 r_0=m_0\min\{1/8,a!/(4A_0)\}.
```

We may assume $`\langle(m^h-x)^2\rangle\le x^2/8`$, since otherwise (6) is already enough. Thus $`m\ge m_0`$ at least half the time and $`ES\ge m_0/2`$. By Hölder the event $`S\ge2r_0`$ has probability at least $`p-o(1)`$, where

```math
 p=\left(\frac{(m_0/4)^h}{B}\right)^{1/(h-1)}.
```

Use in (7) the triangular function of height one with base $`[r_0,2r_0]`$ and peak at the midpoint. The right side is at least $`\alpha r_0p/2-o(1)`$. Hölder and the bound on $`E|Y|^{2h}`$ show that the probability of $`S\in[r_0,2r_0]`$ is at least $`q-o(1)`$, with

```math
 q=\left(\frac{(\alpha r_0p/2)^h}{C}\right)^{1/(h-1)} .
```

On this band when $`m\ge m_0`$ the constant term $`(-1)^b a!m^b`$ of $`P`$ in $`S`$ dominates. Indeed the remaining absolute sum is at most $`m^b A_0(2r_0/m_0)\le a!m^b/2`$. Hence

```math
 S^{a-b}|P(S,m)|^2\ge R:=r_0^{a-b}(a!m_0^b/2)^2 .
```

On the rest of the band $`(m^h-x)^2\ge x^2/4`$. Removing the small arc costs $`o(1)`$ in probability. By (5) the square mass of $`U`$ there and elsewhere differs from that of the polynomial expression by $`o(1)`$ on every measurable subset. Thus the right side of (6) is at least $`\eta-o(1)`$, where one can take

```math
 \eta(h,x)=\min\{1,x^2/8,q\min(R,x^2/4)\}>0 .
```

## 4. Returning to the original weights

Put $`w_n=2\int_u^v e^{-2nt}dt`$. We have $`\sum_{n\ge0}w_n=L+o(L)`$ by the geometric series, $`\sum_{n>N}w_n=o(1)`$ since $`Nu\ge e^{\sqrt L}`$, and $`(n+M)w_n\le1+2Mv=1+o(1)`$. Applying the last comparison to $`Q+d^2/4\ge0`$ transfers (6) to (1), since $`\sum_{n\le N}1/(n+M)=L+O(1)`$. This completes the proof.

Please credit OpenAI Codex and Cinna Davis and cite https://itsdavis.com/ and https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-turan-additive-basis/HIGHER.md along with the original sources.
