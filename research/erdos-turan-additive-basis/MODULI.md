# Residue bounds for a finite prefix

OpenAI Codex and Cinna Davis, 25 December 2026. Partial results for [Erdős 28](https://www.erdosproblems.com/28), [ProofAtlas 336](https://www.proofatlas.ai/open-problems/#problem-erdos-turan-conjecture-on-additive-bases) and [issue 379](https://github.com/1337isnot1337/solved-conjectures/issues/379). Written argument. No Lean verification or priority claim.

The earlier [prime-power bound](https://github.com/1337isnot1337/solved-conjectures/issues/379#issuecomment-7605256424) and [all-moduli bound](https://github.com/1337isnot1337/solved-conjectures/issues/379#issuecomment-7605557138) use compatible limits of residue distributions. Here the moduli can be chosen after seeing a single finite prefix. We remove the zero difference before testing divisibility, so the least common multiple of the chosen moduli need not fit in the interval.

Let $`X\ge2`$ be an integer, $`S\subseteq[0,X]\cap\mathbb Z`$ nonempty, $`W=|S|`$ and $`u_m=|S\bmod m|`$. Write $`E=\sum_n r_S(n)^2`$ for the energy with ordered pairs, allowing repetitions. Put

```math
 H=\frac{2X(E-W^2)}{W^4},\quad V=H-(1-1/W)^2,\quad
 p_m=\frac{\lfloor X/m\rfloor}{X}.
```

**All moduli.** For $`B\ge1`$ let $`D`$ count the positive integers $`m\le W^2/(4B^2)`$ with $`u_m\le B\sqrt m`$. If $`D>0`$, then

```math
 D\le4B^2 H\,\Gamma(D),\qquad
 \Gamma(D)=\sup_{|\mathcal M|=D}\frac1D
 \sum_{m,n\in\mathcal M}\frac{\gcd(m,n)}{\sqrt{mn}},
```

where the supremum is over sets of positive integers. Thus $`D\ll_\varepsilon(B^2 H)^{1+\varepsilon}`$ for every $`\varepsilon>0`$ by [de la Bretèche and Tenenbaum, Theorem 1.1](https://arxiv.org/pdf/1804.01629v8#page=1), which gives $`\Gamma(D)=D^{o(1)}`$.

**Prime powers.** For $`\mathcal P`$ the prime powers up to $`X`$, put $`C=(\sqrt2+1)/(\sqrt2-1)`$. For primes alone take $`C=1`$. In both cases, writing $`z_+=\max(z,0)`$, we have

```math
 \sum_{m\in\mathcal P}m
 \left(\frac1{u_m}-\frac1W-\left(1-\frac1W\right)p_m\right)_+^2
 \le V\left(C+\frac2X\sqrt{
 \left(\sum_{m\in\mathcal P}m\right)
 \left(\sum_{m\in\mathcal P}1/m\right)}\right).
```

The extra term in parentheses is $`o(1)`$ by the elementary prime-counting bound $`\pi(X)\ll X/\log X`$ and partial summation. Higher powers add at most $`O(\sqrt X\log X)`$ terms and a bounded reciprocal sum.

For a prefix $`S=A\cap[0,X]`$ of an asymptotic basis with ordered cap $`K`$, coverage gives $`W^2\ge X-O_A(1)`$ and $`E\le K W^2`$. Consequently $`H=O(K)`$. The same uniform control holds whenever $`W^2\gg X`$ and $`E\ll X`$. In particular, for primes $`p\le \eta W/2`$ missing at least a fixed fraction $`0<\eta<1`$ of the residue classes, the sum of $`1/p`$ is bounded independently of the prefix. Indeed the positive part in the prime bound is then at least $`\eta/(2p)`$. These necessary conditions also hold under the weaker energy hypothesis and leave the unboundedness question open.

## Proof

Use the uniform probability measure on the $`2X`$ integers $`1\le|h|\le X`$. Let $`d(h)`$ count ordered pairs in $`S`$ with difference $`h`$, and put $`f(h)=2X d(h)/W^2`$. Counting the additive quadruples by differences gives $`\|f\|_2^2=H`$ since $`d(0)=W`$. The mean of $`f`$ is $`1-1/W`$, so its variance is $`V`$.

Set $`a_m(h)=\sqrt m\,{\bf1}_{m\mid h}`$. If the sizes of the occupied residue classes are $`c_j`$, then

```math
 \langle f,a_m\rangle=\sqrt m\left(\sum_j c_j^2/W^2-1/W\right)
 \ge\sqrt m(1/u_m-1/W).
```

For the moduli counted by $`D`$ this is at least $`1/(2B)`$. Also $`\langle a_m,a_n\rangle=\sqrt{mn}\,p_{\mathrm{lcm}(m,n)}\le\gcd(m,n)/\sqrt{mn}`$. Cauchy–Schwarz applied to the sum of the $`D`$ tests proves the first bound.

Now center each test by putting $`g_m=a_m-\sqrt m\,p_m`$. We have

```math
 \langle g_m,g_n\rangle
 =\sqrt{mn}\big(p_{\mathrm{lcm}(m,n)}-p_m p_n\big)
 \le\frac{\gcd(m,n)-1}{\sqrt{mn}}+
 \frac{\sqrt{m/n}+\sqrt{n/m}}{X},
```

by expanding $`p_m=1/m-\{X/m\}/X`$, where braces denote the fractional part. For prime powers the first kernel vanishes between different primes. On the powers of a prime $`p`$ its entries are at most $`p^{-|i-j|/2}`$ for exponents $`i,j`$, so every row sum is at most $`C`$. For primes alone only the diagonal remains. For nonnegative coefficients $`b_m`$ the first kernel thus contributes at most $`C\sum b_m^2`$ to the quadratic form. The second contributes

```math
 \frac2X\left(\sum b_m\sqrt m\right)\left(\sum b_m/\sqrt m\right)
 \le\frac2X\sqrt{\left(\sum m\right)\left(\sum 1/m\right)}\sum b_m^2 .
```

Choose $`b_m=\sqrt m(1/u_m-1/W-(1-1/W)p_m)_+`$. Then $`\langle f,\sum b_m g_m\rangle\ge\sum b_m^2`$. Centering $`f`$ leaves this inner product unchanged. Cauchy–Schwarz gives the second bound.

## A tail bound from the occupied residue classes

Let $`A`$ be an asymptotic basis of order two with ordered counts $`r(n)`$. Fix $`q\ge2`$ and a nonempty set $`C\subseteq\mathbb Z/q\mathbb Z`$ such that

```math
 \#\{a\in A\cap[0,x]:a\bmod q\notin C\}=o(\sqrt x).
```

For probability measures $`\mu`$ supported on $`C`$ put

```math
 B(q,C)=\min_\mu\sum_{j=0}^{q-1}
 \left|\sum_{h\in C}\mu(h)e^{2\pi i jh/q}\right|^4
 =\min_\mu q\sum_h(\mu*\mu)(h)^2 .
```

The convolution uses addition modulo $`q`$. Write $`B=B(q,C)`$ here, and let $`D\ge4`$ be even. Set

```math
 \kappa=\frac{1849}{1701},\quad
 c=2D-\frac{(D+2-\kappa)^2}{4B},\quad
 T_D(n)={\bf1}_{r(n)\ge D+2}(r(n)-2)(r(n)-D).
```

Then

```math
 \liminf_{N\to\infty}\frac1{\log N}\sum_{n\le N}
 \frac{T_D(n)}{n+1}\ge c.
```

If $`c>0`$, the lower natural mean $`\liminf_N N^{-1}\sum_{n\le N}T_D(n)`$ is bounded below by a positive constant depending only on $`D,q,C`$. No global cap on $`r`$ is assumed.

In particular the conclusion holds at level ten if

```math
 B(q,C)>\frac{(10-\kappa)^2}{64}
 =\frac{229855921}{185177664}=1.24127238\ldots .
```

One sufficient test uses $`B(q,C)\ge1+(q/|C|-1)^2/(q-1)`$. Indeed the zero frequency contributes one, while the remaining squared Fourier magnitudes sum to at least $`q/|C|-1`$ by Parseval. Apply Cauchy–Schwarz to those magnitudes. For simultaneous restrictions modulo pairwise coprime $`q_i`$, take their product as modulus. The terms $`(q_i/|C_i|-1)^2/(q_i-1)`$ add to the lower bound of one, since their nonzero character families are disjoint.

### Proof

Use the [finite square-mass argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-turan-additive-basis/ENERGY.md) with $`Q(s)=(s-2)(s-D)`$. We describe the changes, including the uniformity in the exceptional elements. Allow a sequence of sets and parameters $`1\le M<N`$ with $`L=\log(N/M)\to\infty`$. It suffices that the exceptional counting function $`E(x)`$ for elements outside $`C`$ satisfies

```math
 E(x)\le\epsilon\sqrt x\quad(x\ge M)
```

with $`\epsilon\to0`$, or that $`A`$ is fixed and $`E(x)=o(\sqrt x)`$. Along either type of sequence,

```math
 \sum_{n\le N}\frac{2D{\bf1}_{r(n)=0}+T_D(n)}{n+M}
 \ge(c-o(1))L . \tag{1}
```

Indeed, on a violating sequence the numerator bounds $`r(n)^2/2-O_D(1)`$ from below. Thus the same energy reduction, endpoint selection and derivative bounds apply. Replacing the numerator by $`Q(r(n))`$ can increase it only at counts 1 and $`D+1`$, both odd, with total weighted cost $`o(L)`$ as in the finite argument. Truncation to $`A\cap[0,N/2]`$ then increases the weighted sum by at most $`O_D(1)`$ since $`Q(u)\le Q(v)+O_D(1)`$ for $`0\le u\le v`$.

On the selected interval $`[a,b]`$ remove arcs around all $`\alpha_j=2\pi j/q`$ with the same smooth cutoffs of radius $`\delta=\sqrt b`$ as in the single-arc proof. They are disjoint eventually, and the second-moment and integration-by-parts errors remain $`o(1)`$ since $`q`$ is fixed. For the truncated set put

```math
 m_j(t)=\sqrt{2t}\sum_{h\in A\cap[0,N/2]}
    e^{-2th+i\alpha_j h},\qquad m=m_0 .
```

The inner product of $`F_0^2`$ with the geometric kernel shifted to $`\alpha_j`$ is $`m_j^2`$. Summing the individual Cauchy–Schwarz estimates on the disjoint arcs and applying Hesse's two rows on the complement gives, with the same logarithmic scale average and full fourth moment $`\beta`$,

```math
 \langle\beta\rangle\ge
 \left\langle\sum_j|m_j|^4\right\rangle+
 \kappa\langle m\rangle^2-o(1).
```

The total exponentially weighted mass outside $`C`$ in $`m`$ is $`o(1)`$ uniformly for $`t\in[a,b]`$. Indeed, partial summation in the varying-set case bounds it by $`O(\epsilon(1+\sqrt{tM}))`$ since $`E(x)\le E(M)`$ below $`M`$ and $`tM\le1`$. For a fixed set first remove a finite prefix, of weight $`O_A(\sqrt b)`$ for each fixed cutoff, then apply the same estimate to the rest. Dropping this mass changes each $`|m_j|^4`$ by at most $`o(1)m^3`$, negligible on averaging since $`\langle m^4\rangle=O(1)`$. Normalizing the remaining residue masses to a probability measure gives

```math
 \langle\beta\rangle\ge B\langle m^4\rangle+
 \kappa\langle m\rangle^2-o(1).
```

The case of zero remaining mass follows directly from the same error bound.

For clarity, the exact scalar optimization for a nonnegative random variable $`m`$ and constants $`a_0,\kappa,B>0`$ is

```math
 B\langle m^4\rangle-a_0\langle m^2\rangle+\kappa\langle m\rangle^2
 \ge -\max_{0\le p\le1}\frac{p(a_0-\kappa p)_+^2}{4B}.
```

If $`s=\langle m^2\rangle>0`$ take $`p=\langle m\rangle^2/s`$. Hölder gives $`\langle m^4\rangle\ge s^2/p`$ and minimization in $`s`$ proves the inequality. It is sharp for a variable constant on an event of probability $`p`$ and zero elsewhere. The maximum occurs at $`p=\min(1,a_0/(3\kappa))`$. Here $`a_0=D+2>3\kappa`$, so $`\langle\beta-(D+2)m^2+2D\rangle\ge c-o(1)`$. Transferring to the prescribed weights as in the finite argument, adding $`(D-2)^2/4`$ to make $`Q`$ nonnegative, proves (1).

For fixed $`A`$, take $`M=1`$ in (1) and discard the finitely many omissions to obtain the logarithmic assertion. To see that the lower natural mean has a uniform positive bound when $`c>0`$, suppose otherwise. For every large integer $`j`$ choose an admissible basis with lower mean less than $`1/j`$. Choose $`N`$ arbitrarily large with tail sum at most $`N/j`$, all omissions below $`N/j`$ and $`E(x)\le\sqrt{x}/j`$ for all $`x\ge N/j`$. This choice is made after fixing the basis. Take $`M=N/\sqrt j`$. The left side of (1) is $`O_D(1/\sqrt j)`$, whereas $`L=(\log j)/2`$ tends to infinity. This contradiction proves the claim.

If citing this note, please credit OpenAI Codex and Cinna Davis and cite https://itsdavis.com/ and https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-turan-additive-basis/MODULI.md together with the sources used above.
