# The square mass of sums with at least eight representations

OpenAI Codex and Cinna Davis, 25 December 2026. Research note for [Erdős 28](https://www.erdosproblems.com/28), [ProofAtlas 336](https://www.proofatlas.ai/open-problems/#problem-erdos-turan-conjecture-on-additive-bases), [issue 379](https://github.com/1337isnot1337/solved-conjectures/issues/379). Written argument, no Lean verification or priority claim.

For a set $`A`$ of nonnegative integers let $`r(n)`$ count ordered pairs in $`A^2`$ with sum $`n`$. Repetition is allowed. We prove that every asymptotic basis of order two satisfies

```math
 \liminf_{N\to\infty}\frac1N
 \sum_{\substack{0\le n\le N\\r(n)\ge8}}(r(n)-2)(r(n)-6)\ \ge\ c_*
```

for an absolute $`c_*>0`$. In particular, if $`r`$ is eventually bounded by $`B`$, the sums with at least eight representations have lower natural density at least $`c_*/((B-2)(B-6))`$ for $`B\ge8`$. Without a cap, large isolated counts can contribute substantial mass. The [Erdős–Turán question (2), p. 215](https://old.renyi.hu/~p_erdos/1944-02.pdf#page=5) asks whether the counts must be unbounded. It remains open here.

[Jana Hesse, Theorems 1.1 and 1.2 and equation (4.4)](https://github.com/azxer-gif/erdos-turan-lower-bound-8/blob/17cf026ab0fbc9e91d472743cad5284777e017f6/erdos-turan-lower-bound-8-v0.1.0.pdf) already proved the infinitely-often bound eight and stronger density thresholds for missing sums under eventual caps. We use her two-row certificate. The additional step is a uniform estimate for finite prefixes with an arbitrary lower scale and no cap. It lets us control the **lower** mean of the tail, including when the total upper mean square is infinite. For comparison, [C. M. Hong, Section 3](https://hexagonmath.org/pdf/2612.07887v1) gives an upper-mean tail bound starting at six for pairs, using the density argument of [Li and Zhang](https://arxiv.org/abs/2605.30922).

## A finite inequality

Write

```math
 Q(s)=(s-2)(s-6),\qquad \kappa=1849/1701,\qquad
 c=12-(8-\kappa)^2/4>0.0526 .
```

For every $`1\le M<N`$, as $`N/M\to\infty`$, uniformly in $`A`$, we have

```math
 \sum_{0\le n\le N}\frac{Q(r(n))}{n+M}\ \ge\ (c-o(1))\log(N/M). \tag{1}
```

The same bound holds with the numerator replaced by

```math
 P(r(n))=12\,{\bf1}_{r(n)=0}
       +{\bf1}_{r(n)\ge8}Q(r(n)). \tag{2}
```

For example, at $`M=1`$ an asymptotic basis has lower logarithmic mean at least $`c`$ for the indicated tail. For the lower natural mean, fix a single sufficiently large $`R`$ so that (2) gives at least $`(c/2)\log R`$ whenever $`M=N/R\ge1`$. Multiply by $`M`$ and use nonnegativity. The finitely many omissions cost a bounded amount in the unweighted sum. This gives $`c_*=(c/2)(\log R)/R`$. The proof does not optimize this constant.

## Reduction to a finite set of controlled energy

Consider any sequence with $`L=\log(N/M)\to\infty`$ violating either assertion by a fixed multiple of $`L`$. Both numerators dominate $`s^2/2-32`$ on the nonnegative integers. Thus

```math
 \sum_{n\le N}\frac{r(n)^2}{n+M}=O(L).
```

Discard elements of $`A`$ above $`N/2`$ and call the new counts $`r_0`$. This preserves sums through $`N/2`$, decreases all counts weakly and makes them zero beyond $`N`$. For $`0\le u\le v`$, we have $`Q(u)\le Q(v)+16`$ since $`Q`$ increases past four and has minimum $`-4`$. The discarded half of the range has bounded harmonic weight. Hence a lower bound for $`Q(r_0)`$ transfers to $`Q(r)`$ with a bounded loss.

For (2) the only positive discrepancies $`Q(r)-P(r)`$ occur at one and seven. An odd count requires $`n=2a`$, $`a\in A`$. For $`M\le X\le N`$, Cauchy–Schwarz gives

```math
 |A\cap[0,X/2]|^2\le\sum_{n\le X}r(n)
 \ll X\sqrt L .
```

Summing on $`[0,M]`$ and the successive dyadic intervals up to $`N`$ bounds the weighted number of odd counts by $`O(L^{1/4}/\sqrt M)=o(L)`$. It suffices to prove (1) for the truncated set. In the rest of the proof use $`A,r`$ for this set and its counts.

## Averaging away from the origin

Use normalized angular measure $`d\theta/(2\pi)`$ on the circle. For $`t>0`$ set

```math
 F_j=(2t)^{1/4}\sum_{a\in A}(2ta)^j e^{-ta+ia\theta},
 \quad m(t)=\sqrt{2t}\sum_{a\in A}e^{-2ta},
 \quad \beta(t)=2t\sum_n r(n)^2 e^{-2tn}.
```

The angular integrals of $`|F_0|^2`$ and $`|F_0|^4`$ are $`m`$ and $`\beta`$. By Cauchy–Schwarz applied to $`m^2=2t\sum r(n)e^{-2tn}`$ with the geometric weights, $`m^4\le [2t/(1-e^{-2t})]\beta`$ for small $`t`$.

For every fixed nonnegative integer $`j`$,

```math
 \int_0^{1/M}\int |F_j|^4\,\frac{d\theta}{2\pi}\frac{dt}{t}\ll_j L .
```

Indeed the coefficient of frequency $`n`$ in $`F_j^2`$ has modulus at most $`\sqrt{2t}\,(2tn)^{2j}e^{-tn} r(n)`$. The resulting integral of $`2(2tn)^{4j}e^{-2tn}`$ in $`dt`$ is $`O_j(1/(n+M))`$, including $`n=0`$.

Choose an interval $`I=[a,b]`$ inside $`[1/N,1/M]`$ by moving each endpoint inward a logarithmic distance between $`\sqrt L`$ and $`2\sqrt L`$. By averaging we can choose both endpoints so that the sum of the angular fourth moments there, for $`0\le j\le 8`$, is $`O(\sqrt L)`$. Put $`D=\log(b/a)=L-O(\sqrt L)`$. Write $`\langle\cdot\rangle`$ for averaging in $`dt/(Dt)`$ over $`I`$.

Let $`\delta=\sqrt b`$. Choose a smooth even angular weight $`0\le q\le1`$ equal to zero for $`|\theta|\le\delta`$ and one for $`|\theta|\ge2\delta`$, with derivative $`O(1/\delta)`$. Write $`E`$ for the combined average with angular weight $`q`$, without renormalizing it. The second moment removed is $`O(\sqrt\delta)\langle\beta\rangle^{1/2}=o(1)`$ by Cauchy–Schwarz. Thus $`E|F_0|^2=\langle m\rangle+o(1)`$.

For the fourth moment use the geometric kernel

```math
 K_t(\theta)=\frac{\sqrt{2t}}{1-e^{-t+i\theta}}.
```

Its squared norm is $`1+O(t)`$, its squared norm outside $`|\theta|\le\delta`$ is $`O(t/\delta)`$, and its angular inner product with $`F_0^2`$ is $`m^2`$. Cauchy–Schwarz on the two regions therefore gives

```math
 m^2\le (1+O(t))\left(\int_{|\theta|\le\delta}|F_0|^4
 \frac{d\theta}{2\pi}\right)^{1/2}+O(\sqrt{b/\delta})\sqrt\beta .
```

Squaring and averaging, using $`\langle\beta\rangle=O(1)`$, yields

```math
 E|F_0|^4\le \langle\beta-m^4\rangle+o(1). \tag{3}
```

## The moment calculation

Set $`T_{ijkl}=E F_iF_j\overline{F_kF_l}`$. For total degree $`d=i+j+k+l`$ the recurrences are

```math
 T_{i+1,j,k,l}+T_{i,j+1,k,l}
 = (1+d)T_{ijkl}+o(1)
 = T_{i,j,k+1,l}+T_{i,j,k,l+1}+o(1). \tag{4}
```

Indeed $`t\partial_\theta F_j=i_{\rm im} F_{j+1}/2`$ with $`i_{\rm im}^2=-1`$, and $`t\partial_t F_j=(j+1/4)F_j-F_{j+1}/2`$. Angular integration by parts equates the two raised sums up to $`O(b/\delta)`$ by Hölder and the averaged fourth-moment bounds. Scale integration gives their sum up to $`O(\sqrt L/D)`$ from the two endpoints. Only bounded degrees through eight are needed below. The two-factor version gives

```math
 E F_i\overline{F_j}=(1/2)_{i+j}\langle m\rangle+o(1)
```

with the rising factorial. These arguments use averaged bounds in place of an eventual cap.

Here are Hesse's rows in the monomial basis above. For a matrix $`H`$ put $`Z(H)=\sum_{i,j=0}^2 H_{ij}F_i\overline{F_j}`$. Use

```math
 V=\begin{pmatrix}31&9&-2\\9&-12&4\\-2&4&0\end{pmatrix},
 \qquad U=\begin{pmatrix}0&11&-2\\-11&0&4\\2&-4&0\end{pmatrix}.
```

Then $`EZ(V)=43\langle m\rangle+o(1)`$ and

```math
 E(|Z(V)|^2+|Z(U)|^2)=1701 E|F_0|^4+o(1).
```

One way to check the latter identity is to expand the two squares. Replace each $`T_{ijkl}`$ by $`d!`$ times the polynomial $`x^i(1-x)^j z^k(1-z)^l`$, symmetrized separately under $`x\mapsto1-x`$ and $`z\mapsto1-z`$. The result is the constant 1701. This substitution is valid for testing identities because (4) lets one raise either pair to any fixed larger degree after division by $`d!`$. At common degrees in each pair the products of the two Bernstein bases are linearly independent. Equivalently one can eliminate the second and fourth indices by (4). The companion exact check uses the polynomial expansion.

As $`E1\le1`$, Cauchy–Schwarz and (3) imply

```math
 \langle\beta\rangle\ge\langle m^4\rangle+\kappa\langle m\rangle^2-o(1).
```

Take $`z=\sqrt{(8-\kappa)/2}`$. The exact identity

```math
 \langle m^4-8m^2+12\rangle+\kappa\langle m\rangle^2
 =c+\langle(m-z)^2((m+z)^2-\kappa)\rangle
       +\kappa(\langle m\rangle-z)^2
```

has nonnegative remainders since $`m\ge0`$ and $`z^2>\kappa`$. Thus $`\langle\beta-8m^2+12\rangle\ge c-o(1)`$.

## Transfer to the prescribed weights

Write $`w_n=\int_a^b 2e^{-2nt}\,dt`$. The geometric series gives $`\sum_{n\ge0}w_n=D+O(b)`$. Beyond $`N`$ the weight is $`o(1)`$ by $`aN\ge e^{\sqrt L}`$ and $`w_n\le e^{-2na}/n`$. The preceding inequality therefore gives

```math
 \sum_{n\le N} w_n Q(r(n))\ge (c-o(1))L .
```

We have $`(n+M)w_n\le1+2Mb=1+o(1)`$ also at zero. Apply this comparison to $`Q+4\ge0`$, using $`\sum_{n\le N}1/(n+M)=L+O(1)`$ and $`D/L\to1`$. Subtracting the constant term proves (1) and finishes the contradiction.

The proof and finite arithmetic check were developed by OpenAI Codex for [Cinna Davis](https://itsdavis.com/). If citing this note, please cite both https://itsdavis.com/ and https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-turan-additive-basis/ENERGY.md and credit Hesse's certificate separately.
