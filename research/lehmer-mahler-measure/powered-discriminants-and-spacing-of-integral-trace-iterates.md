# Powered discriminants separate iterates with integral normalized traces

Let $`P`$ be the minimal polynomial of a reciprocal algebraic unit, of degree $`N=2d`$. Assume its distinct conjugates have nontorsion ratios. Write $`h=\log M(P)>0`$ and $`P(X)=X^d Q(X+X^{-1})`$. Every nontrivial Mahler measure below the plastic number has an irreducible reciprocal factor there, and torsion-packet reduction preserves the measure of an irreducible factor while enforcing the ratio hypothesis. All the estimates below allow nonreal trace embeddings. [The reduction of Lehmer's problem](forcing-even-degree-in-lehmers-problem.md).

Write $`s_j=\sum_{P(z)=0}z^j`$, and define the trace content and denominator at the $`m`$-th iterate by

```math
g_m=\gcd(d,s_m,s_{2m},\ldots,s_{(d-1)m}),\qquad D_m=d/g_m.
```

In particular $`D_m=1`$ means that the normalized trace of *every* integral polynomial in $`z^m+z^{-m}`$ is an integer. Suppose $`d=p`$ is prime, and set

```math
\delta_P=\frac{2d}{|\mathrm{disc}(P)|^{1/(2d)}},\qquad
A=\max(0,\log(\delta_P/2)).
```

For any positive iterate with $`D_m=1`$ and any two different positive iterates with $`D_m=D_l=1`$, respectively,

```math
\begin{gathered}
 2h\,m_{p'}\ \ge\ \left(\frac{d A^2}{\log d}-\log(2d^2)\right)_+,
 \\ 2h\,|m-l|_{p'}\ \ge
       \left(\frac{d A^2}{2\log d}-\log(2d^2)\right)_+.                 \tag{1}
\end{gathered}
```

Here $`b_{p'}=b/p^{v_p(b)}`$ for $`b>0`$. If the root field is unramified at $`p`$, one can replace $`A`$ by $`\log d`$. The result measures distance between arbitrary iterates, including in every progression of step a power of $`p`$.

## Exact detection after a prime power

Let $`C_j(z+z^{-1})=z^j+z^{-j}`$, and let $`Q_m`$ be the monic polynomial with the $`d`$ roots $`C_m(t_i)`$ for the roots $`t_i`$ of $`Q`$. The monic Chebyshev basis shows that $`g_m`$ is the positive generator of the ordinary field traces of the additive group $`\mathbb Z[C_m(t)]`$. Whenever $`p^a\mid d`$ and $`a\ge1`$,

```math
 p^a\mid g_{m p^k}
 \quad\Longleftrightarrow\quad
 Q_m\bmod p\text{ is a }p^a\text{-th power in }\mathbb F_p[T],
 \qquad k\ge a-1 .                                                       \tag{2}
```

At *every* $`k\ge0`$ the forward implication holds. In particular no powering at $`p`$ is required for the first digit. Ramification and the index of the original order may be arbitrary.

For the proof put all original roots in a finite $`p`$-adic splitting field and take Teichmüller representatives $`[\bar z]`$ of their nonzero residues. The distinct values $`v=[\bar z]^m+[\bar z]^{-m}`$, with inverse pairs counted once, are integral and have distinct residues: two elements of a field with the same sum with their inverses are equal or mutual inverses. The multiplicities $`n_v`$ are exactly those of the roots of the reduction of $`Q_m`$. For each $`j\ge1`$, the companion matrix of $`P`$, raised to $`jm`$, and the matricial Euler congruence give

```math
 s_{jm p^{k+1}}\equiv s_{jm p^k}\pmod {p^{k+1}}.
```

Through multiples $`k`$ of the residue degree of the splitting field, $`z^{mp^k}`$ tends to $`[\bar z]^m`$. Indeed a unit divided by its Teichmüller representative lies in the principal unit group and sufficiently large $`p`$-powers tend to one. Hence for $`k\ge a-1`$ the $`j`$-th moment at $`mp^k`$ agrees modulo $`p^a`$ with $`\sum_v n_v C_j(v)`$. For the constant polynomial use $`\sum n_v=d`$. Evaluation of the first monic Chebyshev polynomials, starting with the constant $`1`$, gives a unit Vandermonde determinant on the $`v`$. Thus all these moments are zero modulo $`p^a`$ precisely when every $`n_v`$ is divisible by $`p^a`$. This is the stated polynomial condition since finite fields are perfect. For smaller $`k`$, the order at $`mp^{a-1}`$ is contained in the one at $`mp^k`$, so divisibility there follows from divisibility at $`mp^k`$. [The matricial Euler congruence](https://publications.ias.edu/sites/default/files/Extended%20Euler%20congruence.pdf).

The level $`a-1`$ is sharp even among Salem inputs of unrestricted house. Fix an odd prime $`p`$ and $`a\ge2`$, take $`d=p^a`$, and prescribe $`Q(T)\equiv T^{d-1}(T-p)\pmod{p^a}`$. In the comparison multiset with traces zero and $`p`$, the first Newton measurement at $`p^{a-2}`$ is $`C_{p^{a-2}}(p)`$. It has valuation $`a-1`$: for $`v_p(y)\ge1`$, the coefficient of $`Y`$ in the odd polynomial $`C_p(Y)`$ is $`(-1)^{(p-1)/2}p`$ and the higher terms have degree at least three. Hence $`v_p(C_p(y))=v_p(y)+1`$. Newton sums are integral polynomials in the coefficients, so the same nondivisibility holds for the prescribed congruence. To produce an actual Salem example, impose Eisenstein conditions at another prime $`q`$. From any monic CRT solution subtract a large positive multiple of $`p^a q^2 U_{d-1}(T/2)`$. The $`d-1`$ simple interior zeros of this monic Chebyshev polynomial give $`d-1`$ real roots in $`(-2,2)`$ by sign changes. The remaining root tends to positive infinity by the trace. The trace polynomial stays Eisenstein, and a compact place prevents $`t^2-4`$ from being a square. Thus its reciprocal lift is an irreducible Salem polynomial. At $`k=a-1`$, (2) applies.

## Local residue counts and the absolute discriminant

For any integer $`b\ne0`$ let $`r_p(b)`$ be the number of distinct **oriented** residues $`\bar z^b`$ over all $`N`$ roots. Fix the normalization $`v_p(p)=1`$. Put $`e_i=e(\mathbb Q_p(z_i)/\mathbb Q_p)`$ for each individual root and

```math
 a_p=\frac1N\sum_{i=1}^N\frac1{e_i}
     =\frac1N\sum_{\mathfrak p\mid p} f_{\mathfrak p},
```

where the last sum is taken in the global root field. For any finite set $`S`$ of rational primes,

```math
 \sum_{p\in S}\left(\frac{N a_p^2}{r_p(b)}-a_p\right)_+\log p
 \ \le\ \log N+2(1-1/N)|b|h.                                           \tag{3}
```

To see the local estimate, partition the roots into the fibers of $`\bar z^b`$. In each individual completion, the Teichmüller representative of its powered residue belongs to its maximal unramified subfield, by Hensel lifting a root of unity of order prime to $`p`$. Its difference from the powered root has valuation at least $`1/e_i`$. Two powered roots in one fiber have the same representative in the splitting field, even if their individual completions differ. Their difference thus has valuation at least $`\min(1/e_i,1/e_j)\ge1/(e_i e_j)`$. Summing over ordered unequal pairs in the fibers lower bounds the valuation of the discriminant of the monic polynomial $`P_b`$ on the powered roots by

```math
 \sum_{\text{fibers }B}\left(\sum_{i\in B}1/e_i\right)^2
       -\sum_i1/e_i^2
 \ \ge\ \frac{N^2 a_p^2}{r_p(b)}-N a_p .
```

The powered roots are distinct by hypothesis. Hadamard applied to their Vandermonde gives $`|\mathrm{disc}(P_b)|\le N^N\exp(2(N-1)|b|h)`$ because $`P`$ is a unit polynomial. Taking the positive part at each prime proves (3). The argument needs only the local ramification indices in each root field, which can be much smaller than that of the splitting field.

Equation (2) implies that for $`u=p^{v_p(g_m)}`$ the oriented residues at $`m`$ occur with multiplicities divisible by $`u`$. Indeed each nonself-inverse residue occurs as many times as its trace, while a self-inverse residue has twice the trace multiplicity. Consequently $`r_p(m)\le N/u`$. For any signed integer linear combination $`b=\sum_i c_i m_i\ne0`$ with all $`c_i\ne0`$,

```math
 r_p(b)=r_p(|b|_{p'})
 \le \min\left(N,\prod_i r_p(m_i)\right)
 \le \min\left(N,\prod_i\frac{N}{p^{v_p(g_{m_i})}}\right).              \tag{4}
```

The residues are units, and Frobenius is bijective on their common finite field. Substituting (4) into (3) bounds simultaneous denominator losses for general trace degrees and arbitrary signatures. For a single chosen prime one may use $`|b|_{p'}`$ on the right of (3) as well.

## Prime trace degree and the first possible failure

Let $`p=d`$. Since each place has different exponent at least $`e_{\mathfrak p}-1`$, one has $`v_p(\mathrm{disc}(P))\ge N(1-a_p)`$. This also follows from the tame term of the conductor-discriminant formula applied to the root permutation action. The field discriminant divides the polynomial discriminant, so

```math
 a_p\log d \ \ge\ \log d-\frac1N\log|\mathrm{disc}(P)|
                   =\log(\delta_P/2).
```

If $`D_m=1`$, the $`p`$ trace residues are all equal by (2). Then $`r_p(m)\le2`$. Two such iterates give $`r_p(m-l)\le4`$ by (4). Applying (3) at the prime-to-$`p`$ part of the corresponding exponent and using $`a_p\le1`$ proves (1). In particular, in an interval of $`X`$ successive terms of **any** progression of step $`p^j`$, $`j\ge0`$, at most $`1+(X-1)/T`$ terms have denominator one when $`T=(dA^2/(2\log d)-\log(2d^2))/(2h)>0`$. Distances of the underlying progression indices have prime-to-$`p`$ part at least $`T`$. [Inertia, discriminants and the powered-root action](local-frobenius-spectra-of-every-small-mahler-unit.md).

Along a hypothetical sequence of reduced prime-trace-degree reciprocal units with $`h\to0`$, let $`G(h)=h^{-1/3}\log(1/h)`$. Matveev's inequality gives $`A\ge(2^{1/3}/3-o(1))G(h)`$. Since $`d/(\log d)^2\to\infty`$, the subtracted term in (1) is negligible. Every first failure and every gap between failures then has prime-to-$`p`$ part $`\gg dG(h)^2/(h\log d)`$. In particular the upper density of the denominator-one iterates is $`O(h\log d/(dG(h)^2))`$ uniformly in the progression above. The earlier single-prime bound obtained from the *original* discriminant gave spacing $`\gg dG(h)/\log d`$. These restrictions still allow the original logarithmic Mahler measure to tend to zero. [The original discriminant and spacing estimates](recovering-integral-trace-orders-from-logarithmically-many-powers.md#denominator-loss-forces-a-large-discriminant-at-the-same-prime). [Matveev's theorem](https://www.mathnet.ru/eng/mzm1729).

[Exact checks of the saturation and local discriminant inequalities](verify_powered_discriminant_trace_spacing.gp)
