# The symmetric affine return at cubic logarithmic time

On $`\mathbb F_p`$ choose one of $`z\mapsto xz`$ and $`z\mapsto xz+1`$ with equal probability, where $`x\ne0`$. Write $`P_x`$ for this forward walk and $`S_x=(P_x+P_x^*)/2`$ for the walk choosing the two maps and their inverses equally. Put $`R_t(x)=S_x^t(0,0)`$. There are two time scales for polynomially small symmetric return. At each exact order $`q\to\infty`$ almost all generators attain it, measured relative to $`q`$, at time $`(\log q)^3/(\log\log q)^2`$. A uniform bound at every eligible multiplier, measured relative to $`p`$, at time $`2\lceil C_0\log p\rceil^3`$ is equivalent to Lehmer's conjecture. By reversing the bits, the time-$`t`$ forward endpoint from zero at $`x^{-1}`$ has the law of $`x^{1-t}`$ times that at $`x`$. Choosing the orientation afresh at each step changes the return probability. Base two requires cubic logarithmic time even though its forward binary sums cover the field in $`\lceil\log_2p\rceil`$ steps.

## The contribution common to every multiplier

Record a simple random walk $`s_0=0,s_1,\ldots,s_t`$ on $`\mathbb Z`$ by writing $`+1`$ for a forward map and $`-1`$ for an inverse. Independently choose a fair bit at each step to distinguish the two maps of a given orientation. If the affine endpoint after $`j`$ steps is $`Z_j`$, then $`x^{-s_j}Z_j`$ gains the signed bit times $`x^{-e}`$ when the step crosses the edge $`\{e-1,e\}`$. Its sign is positive on an upcrossing and negative on a downcrossing. Write $`L_e`$ for the number of crossings of that edge. Its upcrossing and downcrossing counts differ by at most one, regardless of the final height or the parity of $`t`$. By symmetry of a fair bit, the probability their signed digit total is zero is a central binomial probability. Different edges use independent bits. The probability that the Laurent polynomial is identically zero is therefore

```math
 R_t^*=\mathbb E\prod_{e:L_e>0}2^{-L_e}
              \binom{L_e}{\lfloor L_e/2\rfloor},\qquad
 R_t(x)\ge R_t^*.                                                       \qquad (1)
```

For $`t<p`$ a nonzero polynomial produced this way stays nonzero modulo $`p`$ since each coefficient is at most $`t`$ in absolute value. Cancel a monomial. Its degree is at most the height range $`\max s_j-\min s_j`$. The expected range is at most $`4\sqrt t`$ by the maximal inequality for the simple random walk. Summing the polynomial root bound over paths gives the first inequality below at each prime.

```math
 \sum_{x\in\mathbb F_p^\times}(R_t(x)-R_t^*)\le4\sqrt t,\qquad
 -\log R_t^*\asymp t^{1/3}\log^{2/3}(2t)\quad(t\ge2).                  \qquad (2)
```

For the second estimate set $`A=t^{1/3}\log^{2/3}(2t)`$ and $`h=\lceil A/\log(2t)\rceil`$. The probability the height stays in $`[-h,h]`$ for $`t`$ steps is at least $`\cos(\pi/(2h+2))^t\ge\exp(-Ct/h^2)`$, by the killed-walk cosine eigenfunction with maximum one at zero. On this event at most $`2h`$ edges are visited and each central binomial factor is at least $`c/\sqrt{1+t}`$. This gives $`R_t^*\ge e^{-CA}`$.

For the upper bound, a path visiting at least $`A`$ edges contributes at most $`2^{-A}`$. If at least $`h`$ edges are crossed at least $`t^{1/4}`$ times apiece, the corresponding factors are at most $`C t^{-1/8}`$ each, again giving $`e^{-cA}`$ for large $`t`$. Otherwise, with fewer than $`A`$ visited edges, the edges crossed less than $`t^{1/4}`$ times account for at most $`At^{1/4}=o(t)`$ steps. The remaining steps start in a set of at most $`2h`$ vertices incident to the heavily crossed edges. These edges lie within distance $`\lceil A\rceil`$ of zero. Choosing at most $`h`$ edges there costs $`\exp(O(h\log(2+A/h)))=\exp(o(A))`$ possibilities.

For any fixed set of at most $`2h`$ vertices, the probability of spending at least half the time there is $`\ll\exp(-ct/h^2)`$. Indeed over a block of $`m=\lceil Bh^2\rceil`$ steps the expected occupation, from any initial vertex, is $`O(h\sqrt m)`$ by the binomial kernel bound. Choose the absolute $`B`$ large enough that the conditional probability of occupation at least $`m/4`$ is at most $`1/1000`$. Half the total time forces at least a quarter of the complete blocks to have this much occupation for large $`t`$. Summing over their possible indices and conditioning successively gives $`\exp(-c t/m)`$. This beats the cost of choosing the edges since $`t/h^2\asymp A`$. This proves (2) for odd and even times. The same exponent is familiar for random walks on the wreath product $`\mathbb Z\wr\mathbb Z`$. Formula (1) imposes no return condition on the height. [Pittet and Saloff-Coste, *On random walks on wreath products*](https://pi.math.cornell.edu/~lsc/papers/wreath-aop.pdf)

All summands in (2) are nonnegative. Among the $`\varphi(q)`$ generators of each subgroup of order $`q`$, the proportion with $`R_t(x)>(1+\epsilon)R_t^*`$ is at most $`4\sqrt t/(\epsilon\varphi(q)R_t^*)`$ when $`t<p`$. In particular at $`t=\lceil(\log q)^3/(\log\log q)^2\rceil`$ we have $`R_t^*\le q^{-c_0}`$ for an absolute $`c_0>0`$. For any fixed $`0<c<\min(c_0,1)`$ the proportion with $`R_t(x)>2q^{-c}`$ tends to zero as $`q\to\infty`$, uniformly in $`p`$, by (2) and $`\varphi(q)=q^{1-o(1)}`$. At every time of smaller asymptotic order, (1) gives $`R_t(x)\ge q^{-o(1)}`$ for all generators.

## The cubic time for the worst multiplier

Let $`m_\ell(x)`$ be the largest atom of a fair binary sum on $`1,x,\ldots,x^{\ell-1}`$. Conditioning on a height path that crosses at least $`\ell`$ distinct edges, retain one bit on each of $`\ell`$ consecutive edges. Their signs translate the binary sum and its directions form a scaled, possibly reversed, list of consecutive powers. Conditional on all other bits its largest atom is $`m_\ell(x)`$. A path that crosses fewer edges stays in $`[-\ell,\ell]`$. The binomial kernel bound at the end of each block of $`B\ell^2`$ steps gives a uniform probability less than $`1/2`$ of remaining in that interval throughout the block, for an absolute $`B`$. Consequently

```math
                    R_t(x)\le m_\ell(x)+C e^{-c t/\ell^2}.             \qquad (3)
```

Fix $`n=\lceil C_0\log p\rceil`$ with $`C_0>0`$ and call $`x`$ eligible when $`\mathop{\mathrm{ord}}_p(x)\ge(\log_2p)^2`$. **Lehmer's conjecture holds if and only if** there is an $`\epsilon>0`$ for which $`R_{2n^3}(x)\le p^{-\epsilon}`$ for every eligible $`x`$ at every sufficiently large prime. Requiring this only on a density-one set of primes is also equivalent. Put $`E=-\log m_n(x)`$. When $`E/n`$ is sufficiently small, the all-prime lifting estimate gives a marked algebraic unit of degree $`O_{C_0}(n)`$ and logarithmic measure $`O_{C_0}(E/n)`$. For a nontorsion source Lehmer gives $`E\gg_{C_0}n`$. For a root of unity the same lifting result and its cyclotomic prefix bound give $`E\gg\min(\mathop{\mathrm{ord}}_p(x),n)`$. Now apply (3) with $`\ell=n`$. This also proves the equivalence with the eligibility cutoff lowered to $`\mathop{\mathrm{ord}}_p(x)\ge\kappa n`$ for any fixed $`\kappa>0`$. [All-prime lifting with the observed atom](binary-growth-from-the-order-or-a-moving-rational-return.md#lifting-with-the-observed-atom)

For the converse there is a two-sided fixed-source estimate. Let $`\alpha`$ be a fixed nontorsion algebraic unit of degree $`d`$ and $`H=\log M(\alpha)`$ its logarithmic Mahler measure. For $`0<H<H_0(C_0)`$ and every root $`x`$ of its minimal polynomial at every sufficiently large prime,

```math
                 -\log R_{2n^3}(x)\asymp n H^{2/3}.                    \qquad (4)
```

The comparison constants are absolute, and the starting prime may depend on $`C_0,\alpha`$. Put $`t=n^3`$ and $`L=\lceil nH^{-1/3}\rceil`$. The norm of a nonzero signed binary difference at $`\alpha`$ of width $`L`$ is at most $`L^d e^{(L-1)H}<p`$ for all sufficiently large $`p`$, after choosing $`H_0(C_0)`$ so that $`C_0 H_0^{2/3}<1/2`$. Thus the binary partition at $`x`$ is exact at width $`L`$. The native maximal-atom bound is $`m_L(\alpha)\le e^{-L I(H)}`$ with $`I(H)/H\to1`$ at zero. Applying (3) with $`\ell=L`$ proves the lower bound on $`-\log R_{2t}`$. [Native maximal-atom inequality](the-sharp-lehmer-bound-and-signed-polynomial-gcds.md#a-bound-on-the-largest-binary-word-fiber)

For the upper bound, confine the height through time $`t`$ to $`[-L,L]`$ at probability at least $`e^{-Ct/L^2}`$. Every endpoint then lifts to a Laurent polynomial at $`\alpha`$ with exponents in $`[-2L,2L]`$ and coefficient norm $`\ell^1\le t`$, also after multiplying the normalized endpoint by $`\alpha^{s_t}`$. Multiply all these values by $`\alpha^{2L}`$. In the conjugate embeddings they lie in disks or intervals of radii $`t\max(1,|\alpha_i|^{4L})`$. After dividing by $`\max(1,|\alpha_i|^{4L})`$ in each coordinate, the nonzero integer norm of a difference makes the scaled points at least $`e^{-4LH/d}`$ apart in the maximum of the real and complex absolute values. Packing in real dimension $`d`$ bounds the number of endpoints by $`(C(1+t))^d e^{4LH}`$ for an absolute $`C`$. Reduction can only decrease this count. By reversibility $`R_{2t}(x)=\sum_z S_x^t(0,z)^2`$, so Cauchy–Schwarz on this set gives

```math
 R_{2t}(x)\ge\exp[-C t/L^2-4LH-d\log(C(1+t))].                       \qquad (5)
```

At fixed $`\alpha`$ the last cost is $`o(nH^{2/3})`$, proving (4). If Lehmer fails there are such fixed units of arbitrarily small positive $`H`$. Each has a positive density of split primes. Removing those primes where a reduction root has order below $`(\log_2 p)^2`$ costs density zero. On $`X<p\le2X`$ each removed prime divides the product of nonzero norms of $`\alpha^j-1`$ through $`j\le(\log_2(2X))^2`$, whose log absolute value is $`O_\alpha((\log X)^4)`$. Equation (5) on the remaining primes proves the converse, including its density-one version.

Finally, the cubic scale is necessary for any uniform polynomial return bound even at $`x=2`$. On the same confinement event each endpoint is rational with denominator dividing $`2^{2L}`$, and its numerator over that denominator has magnitude at most $`t2^{4L}`$. The Cauchy–Schwarz argument for (5) applies at every odd prime, giving $`R_{2t}(2)\ge\exp[-C(t^{1/3}+\log(2t))]`$ by taking $`L=\lceil t^{1/3}\rceil`$. For odd times the self-loop at zero has probability at least $`1/2`$ and gives $`R_{2t+1}(2)\ge R_{2t}(2)/2`$. Hence $`R_s(2)\ge p^{-o(1)}`$ for $`s=o((\log p)^3)`$. Base two meets the order cutoff outside a density-zero set by the same order-product argument with $`2^j-1`$. At its forward covering width $`m=\lceil\log_2 p\rceil`$ the forward return is exactly $`P_2^m(0,0)=\lceil 2^m/p\rceil/2^m\asymp1/p`$, since the forward binary outputs before reduction are the consecutive integers $`0,\ldots,2^m-1`$. On a nonzero multiplicative orbit of frequencies, the forward Fourier operator is a cyclic shift with weights $`(1+e_p(h))/2`$. Its characteristic polynomial depends only on the product of these weights around the orbit, so all generators of the same subgroup have identical forward spectra.

## An unconditional estimate at the cubic time

Put $`N=\log p`$, $`B=\log N/\log\log N`$, and $`n=\lceil C_0 N\rceil`$. Uniformly at all sufficiently large primes and all multipliers of order at least $`\kappa n`$, for fixed $`C_0,\kappa>0`$,

```math
               -\log R_{2n^3}(x)\gg_{C_0,\kappa} N/B^2 .              \qquad (6)
```

The longer binary window $`\ell=\lceil NB\rceil`$ makes both terms in (3) small. To check the lifting constants at this width, write $`E=-\log m_\ell(x)`$. Suppose $`E\le\eta N/B^2`$ with $`\eta>0`$ sufficiently small. In the observed-atom lift use $`w=(\log2)N/(8E)`$, so $`w\gg B^2`$ and $`\lfloor N/w\rfloor+1<\ell`$. If the high lattice quotient vanished at any of the tested widths $`\ell\le j\le\ell+\lfloor N/w\rfloor+1`$, use a uniform digit alphabet of size the least power of two $`2^a\ge K e^w(\ell/N)^2`$, with $`K`$ a large absolute constant. At $`j\le2\ell`$ the finite cube bound $`p^{-1}\exp(2j\sqrt{2A e^w/2^a})`$ would be at most $`p^{-3/4}`$, with $`A`$ the absolute constant of that lift. But $`a\le 2w/\log2`$ since $`\log(\ell/N)=o(w)`$. Splitting into $`a`$ binary planes and the width into two blocks bounds the maximum atom below by $`\exp(-2aE)\ge p^{-1/2}`$. Thus the positive high quotient persists to a plateau. Its log projection loss $`O(\ell(1+w)e^{-2w})`$ is at most $`E`$ since $`\ell/N=O(B)`$ and $`E=(\log2)N/(8w)`$. The remaining finite argument gives a marked unit of degree $`d\le N/w`$ with native width-$`\ell`$ exponent $`E_\alpha\le2E`$. [Finite cube and projection bounds in the observed-atom proof](binary-growth-from-the-order-or-a-moving-rational-return.md#lifting-with-the-observed-atom)

In the cyclotomic case that proof gives $`E_\alpha\gg\min(\ell,\mathop{\mathrm{ord}}_p x)\gg_{C_0,\kappa}N`$. Otherwise $`d=O(N)`$ and Dobrowolski's theorem gives $`H\gg B^{-3}`$, including bounded degrees after decreasing the constant. Then $`E_\alpha\ge\ell I(H)\gg N/B^2`$. Both alternatives contradict the assumed bound for small enough $`\eta`$. In (3), $`n^3/\ell^2\asymp_{C_0}N/B^2`$ as well, which proves (6). [Dobrowolski, *On a question of Lehmer and the number of irreducible factors of a polynomial*](https://doi.org/10.4064/aa-34-4-391-401)
