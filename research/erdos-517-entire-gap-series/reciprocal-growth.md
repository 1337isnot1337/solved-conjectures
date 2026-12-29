# Growth forced by the reciprocal mass of the exponents

**Later proof of Erdős 517.** [Liam Price and Jordan Rippon](https://github.com/Leeham06972452/erdos-517/blob/0f85f4c7a2e4fd0d85021a32701c092fc392c7ad/proof.tex#L79-L108) prove that a transcendental entire function whose nonzero Taylor exponents have natural density zero takes every complex value infinitely often. Their [disclosure](https://github.com/Leeham06972452/erdos-517/blob/0f85f4c7a2e4fd0d85021a32701c092fc392c7ad/proof.tex#L1015-L1018) credits GPT-6.2 Astra for the argument and the Lean formalization. Plasma AI reports a [22 December replay](https://github.com/plasma-ai/erdos/blob/14395a4a7365b2a9884b34bd8436f879cf6b9974/library/analysis/conjectures_io_2026_erdos_517_lean_fabry_gaps/evidence/verify/replay_receipt.md#L114-L151) of [Jordan’s submission](https://conjectures.io/results/aadf8628-bd7f-4665-b75b-91f841128c5c). Its [statement check](https://github.com/plasma-ai/erdos/blob/14395a4a7365b2a9884b34bd8436f879cf6b9974/library/analysis/conjectures_io_2026_erdos_517_lean_fabry_gaps/target.md#L37-L57) requires strictly increasing exponents, so repetitions that cancel are outside the claim. I compared the statements and read the replay report without rerunning Lean. This note records a separate partial estimate. See the [earlier project comparison](https://github.com/1337isnot1337/solved-conjectures/issues/1127#issuecomment-7637265595).

Let $S$ be the positive Taylor support of a transcendental entire function $f$. Write $H_S(x)=\sum_{n\in S,\ n\le x}1/n$ and $M_f(r)=\max_{|z|=r}|f(z)|$. If a complex value of $f$ has finitely many preimages, then

```math
\liminf_{r\to\infty}\frac{H_S(\log M_f(r))}{\log r}\ge1.
```

The constant is sharp: $f(z)=\exp(z^d)$ gives equality for every positive integer $d$. The criterion quantifies the growth required of a putative counterexample to [Erdős #517](https://www.erdosproblems.com/517).

## Eliminating the highest coefficient

For a polynomial $A$, let $J_A(r)$ be the circle average of $\log|A|$ at radius $r$. If $A$ has degree $n$, then

```math
J_{A-zA'/n}(r)\le J_A(r).
```

Indeed, set $B(z)=A(rz)$, reverse it to $z^nB(1/z)$, differentiate and divide by $n$, and reverse using exponent $n-1$. The result is $B-zB'/n$. Reversal preserves the unit-circle logarithmic mean, including when it inserts a monomial factor. The derivative step is [Mahler's inequality for the measure of a derivative](https://carmamaths.org/resources/mahler/docs/144.pdf). Apply it with the degree bound $n$ if reversal drops the degree; the derivative of a constant gives the zero polynomial.

For $F=f-w$ and its section $F_N$ through degree $N$, fix any $m\in S$ with $m\le N$. Apply the inequality in decreasing order to all support indices above $m$. Each surviving coefficient in degree $j$ gets multiplied by $1-j/n$ at step $n$. Jensen's formula bounds the logarithmic mean of the final polynomial of degree $m$ below by the logarithm of its leading term on the circle. Thus, with $a_m$ the original coefficient,

```math
J_{F_N}(r)\ge \log|a_m|+m\log r+
\sum_{n\in S,\ m\lt n\le N}\log(1-m/n)
\ge m\log r-m H_S(N)-O_{f,m}(1).
```

The last error is bounded for fixed $m$ because the quadratic and higher terms of the logarithm are summable over $n>2m$.

## Choosing the Taylor section

Suppose $F=P e^g$, where $P$ is a polynomial of degree $t$ and $g$ is entire. Put $L=\log(e+M_f(4r))$. On the circle of radius $2r$, for large $r$, the bound on $F$ and the uniform estimate $|P(z)|\asymp r^t$ give $\Re g\le C L$. This also holds inside that circle. Harnack's inequality for $2CL-\Re g$ bounds this positive harmonic function on $|z|=r$ by three times its value at zero. Hence $|F(z)|\ge\exp(-C_1 L)$ on $|z|=r$ for a fixed $C_1$.

Cauchy's estimate at radius $2r$ gives $|F_N-F|\le M_F(2r)2^{-N}$ on $|z|=r$. Choosing $N=\lceil C_2 L\rceil$ with $C_2$ sufficiently large yields $|F_N|\le 2|F|$ there. The mean of $\Re g$ is $\Re g(0)$ and all the roots of $P$ are inside this circle eventually. Consequently

```math
J_{F_N}(r)\le J_F(r)+\log 2=t\log r+O_f(1).
```

Combining estimates gives $H_S(N)\ge(1-t/m)\log r-O_{f,m}(1)$. Replacing $N$ by $\log M_f(4r)$ costs a bounded amount since the harmonic sum over a fixed multiplicative interval is bounded. Replace $4r$ by the independent radius variable, take the lower limit, and let $m\in S$ tend to infinity.

## Consequences and prior results

For $n_k\ge (c+o(1))k\log k$, an exceptional value requires

```math
\liminf_{r\to\infty}
\frac{\log\log\log M_f(r)}{\log r}\ge c.
```

Indeed $H_S(x)\le(c^{-1}+o(1))\log\log x$ for $c>0$. Additional iterated logarithms in the denominator of the reciprocal sum give corresponding bounds with further iterated logarithms of $M_f$. For arbitrary Fabry gaps $H_S(x)=o(\log x)$, so any exceptional function would have infinite lower order. Finite reciprocal sum excludes an exceptional value for all growth rates, as in Biernacki's earlier theorem.

[Murai's 1983 paper](https://www.numdam.org/article/AIF_1983__33_3_39_0.pdf) proves the stronger absence of finite deficient values for Fejér gaps, discusses lower-order criteria, credits Clunie with a divergent-reciprocal example without exceptional values, and constructs a Fabry-gap series of deficiency one. The estimate above is a necessary growth condition for **finite preimages**. Divergent $H_S$ and sufficiently fast growth are compatible with it.
