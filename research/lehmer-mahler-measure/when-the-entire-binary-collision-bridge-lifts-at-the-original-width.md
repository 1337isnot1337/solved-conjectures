# When the entire binary collision bridge lifts at the original width

Fix a prime $`p`$, put $`n=\lceil\log_2p\rceil`$, and take $`x\in\mathbb F_p^\times`$ of order at least $`n^2`$. Two independent fair binary words $`U,V`$ give the polynomials of the two walks started at zero by the recursion $`W_0=0`$, $`W_{j+1}=TW_j+w_j`$. Write $`u_n(x)=\Pr(U_n(x)=V_n(x))`$. Conditioning the two digit strings on this meeting gives the length-$`n`$ collision bridge. The observations below retain the digits and record which states of either walk coincide, even across different times.

Put $`N=\lceil\log_2 X\rceil`$ on $`X<p\le2X`$. There are absolute constants $`c,C>0`$. For $`1\le E\le cN`$ and $`0<\epsilon\le1/2`$, with at most

```math
 C\epsilon^{-1}N^2\ln(2N)\exp\!\left(E+C(1+E^2/N)\right)                  \tag{1}
```

exceptional prime–multiplier pairs, every eligible mark satisfying $`u_n(x)\ge e^{-E}`$ has one monic minimal polynomial $`P`$ of a nontorsion algebraic unit $`\alpha`$, with $`P(x)=0\bmod p`$, having the following properties.

- The bridge digit strings and their entire labeled partition of the $`2(n+1)`$ states by equality can be coupled at $`x`$ and $`\alpha`$ with disagreement probability at most $`\epsilon`$.
- In that coupling, every pairwise state difference has the same vanishing order at $`x`$ modulo $`p`$ as its multiplicity at $`P`$ over the rationals, with the same overall error probability. This records the first nonzero Hasse derivative index. Identically zero polynomials have order infinity.
- Before conditioning, the joint records disagree with probability at most $`\epsilon e^{-E}`$. Consequently every event determined by the record, including a first meeting at any specified time, has additive probability error at most $`\epsilon e^{-E}`$. This gives relative error at most $`\epsilon`$ for every such event whose modular probability is at least $`e^{-E}`$.

With only the terminal difference and its full sequence of derivative tests, the factor $`N^2`$ in (1) can be omitted. For fixed sufficiently small $`\delta>0`$ and $`E=\delta\ln X`$, the exceptional count for fixed $`\epsilon`$ is $`X^{\delta+O(\delta^2)+o(1)}`$. The two-independent-word discriminant sieve for the single terminal equality has exponent $`2\delta`$. Here a list of candidate algebraic sources allows one to test a single sampled word against each source. Breuillard and Varjú's finite-field criterion concerns a fixed positive growth exponent. The exceptional-set estimate here transfers the return data at slow marks. [Breuillard and Varjú, Theorem 4](https://arxiv.org/abs/1810.13363)

## One sampled polynomial per source

Let $`b_n(x)`$ be the largest number of sites on which all binary subsums are distinct. Conditioning on every other digit gives a largest atom at most $`2^{-b_n(x)}`$, which also bounds the collision probability. Hence $`b_n(x)\le E/\ln2`$ at the marks in question. For each of the at most two widths on the dyad, the source catalogue gives a list of at most $`\exp(C(1+E^2/N))`$ irreducible monic nontorsion unit polynomials. Every eligible mark has a source from this list, provided $`b_n(x)\le E/\ln2`$. Every listed polynomial has degree $`O(E)`$ and log Mahler measure $`O(E/N)`$. This is the catalogue of candidate polynomials before any primes are removed to protect a dissociated set. Its cardinality uses the uniform Dubickas–Konyagin count for bounded Mahler measure. [Finite rank and the source catalogue](how-many-algebraic-sources-can-explain-a-small-dissociated-rank.md#one-native-witness-per-source) · [Dubickas and Konyagin, equation (5)](https://matwbn.icm.edu.pl/ksiazki/aa/aa86/aa8643.pdf#page=4)

Fix one such $`P`$ and any nonzero signed polynomial $`F`$ of degree below $`n`$. Normalize its leading sign. If $`x`$ is a reduction root of $`P`$, then $`\mathrm{ord}_x\overline F\ge\mathrm{ord}_P F`$. Strict inequality requires either a marked factor of $`F`$ different from $`P`$, or ramification of $`P`$ at $`x`$ when $`P\mid F`$. In either case $`x`$ is a repeated root of the reduction of the monic squarefree part $`D`$ of $`PF`$. For $`m=\deg D`$ the Vandermonde bound gives

```math
 \ln|\mathrm{disc}(D)|\le m\ln m+(2m-2)\ln M(D)=O(N\ln(2N)).
```

Indeed $`m=O(N)`$ and $`M(D)\le M(P)M(F)\le e^{O(1)}\sqrt n`$. Every distinct repeated root modulo $`p`$ costs a separate factor $`p`$ in the discriminant. Multiplication by $`D'`$ in the integral power basis has determinant equal up to sign to the discriminant, and each such root contributes at least one to its rank loss modulo $`p`$. It follows that at most $`O(\ln(2N))`$ pairs on this dyad can misread the multiplicity of this *one* signed polynomial at this source. For $`F=0`$ no pair misreads it. [Integral multiplicity accounting](how-many-derivatives-distinguish-all-binary-power-words.md#accounting-for-multiplicity-at-every-prime)

Sample the two digit strings once, before specifying the prime. Each of the fewer than $`2(n+1)^2`$ pairwise differences of the formal walk states is a signed polynomial of degree below $`n`$. Dependence among them does not affect the sum of the preceding bounds. Average over the strings, then sum over the two lists of sources. At each marked triple $`(p,x,P)`$, let $`\Delta`$ be the unconditional probability of at least one multiplicity discrepancy anywhere in the record. The sum of all these $`\Delta`$ is at most $`CN^2\ln(2N)\exp(C(1+E^2/N))`$. Remove every pair for which some available source has $`\Delta>\epsilon e^{-E}`$. Markov's inequality gives (1).

Native terminal equality implies modular terminal equality. Under the modular bridge, keep the sampled digit strings if their terminal meeting is native and otherwise resample from the native bridge. The resulting native marginal has exactly its conditioned law. Resampling, or any mismatch with the retained strings, requires that the original modular bridge had a discrepancy. Its probability is at most $`\Delta/u_n(x)\le\epsilon`$. The same coupling records the two digits at every step and all pairwise vanishing orders.

## A single source across all heavy derivative depths

At each surviving mark let $`u_{n,r}(x)=\Pr((T-x)^r\mid\overline{U_n-V_n})`$ and $`H=\ln M(P)`$. For every $`r\ge1`$ with $`u_{n,r}(x)\ge e^{-E}`$, the same $`P`$ satisfies

```math
 \begin{aligned}
 &(1-\epsilon)u_{n,r}(x)
 \le \Pr(P^r\mid U_n-V_n)\le u_{n,r}(x),
 \\ &r\deg P\,\ln2\le-\ln\!\big((1-\epsilon)u_{n,r}(x)\big),
 \\ &n I(rH)\le-\ln\!\big((1-\epsilon)u_{n,r}(x)\big),\qquad
 I(t)=v\,\mathrm{arctanh}(v)-t,\quad v=\sqrt{1-e^{-2t}} .
 \end{aligned}                                                            \tag{2}
```

The first line uses the unconditional coupling for the terminal test. The native probability exceeds $`2^{-n}`$ for large $`X`$ after fixing $`c<\ln2`$, so $`r\deg P<n`$. The first $`r\deg P`$ powers are independent modulo $`P^r`$, giving the second line. The last line uses the finite largest-atom bound at the monic unit polynomial $`P^r`$, whose log Mahler measure is $`rH`$. No union over depths enters (1). At a fixed slow exponent the argument gives a dyadic exceptional set. Its estimates leave open the size of the collision probability at the worst individual high-order multiplier. [Largest fair binary atom](the-sharp-lehmer-bound-and-signed-polynomial-gcds.md#a-bound-on-the-largest-binary-word-fiber)

## Return times at every prime

Write $`E_n=-\ln u_n(x)`$ and assume $`E_n\le c_0 n`$ for a sufficiently small absolute $`c_0`$. At *every* sufficiently large eligible prime there is a marked nontorsion unit $`\alpha`$ for which the following holds. Choose any family $`\mathcal I`$ of masks of the digits including the full mask. The modular and native terminal bridges admit a coupling of their digit strings and all their masked return indicators with disagreement probability at most

```math
 \min\!\left(1,\ C|\mathcal I|\,n
        \exp\!\left[-c_1\exp(c_2 n/E_n)\right]\right).                    \tag{3}
```

In particular the entire sequence of times when the two walks meet has this bound with $`|\mathcal I|=n`$. All contiguous subblocks, each tested from zero, have it with $`|\mathcal I|=n(n+1)/2`$. In both cases the error tends uniformly to zero when $`E_n\le c_3 n/\ln\ln(3n)`$ for a sufficiently small fixed $`c_3>0`$. These every-prime observations concern the return indicators. Estimate (1) also observes multiplicities and meetings across different times.

Indeed, write $`G_I`$ for the terms of $`U_n-V_n`$ with digit indices in $`I`$ and $`u_I(z)=\Pr(G_I(z)=0)`$. The all-mask comparison supplies one marked $`\alpha`$ with $`1-u_I(\alpha)/u_I(x)\le\theta`$ simultaneously for every mask, where $`\theta=Cn\exp[-c_1\exp(c_2 n/E_n)]`$. Its hypothesis uses the negative log largest atom, which is at most $`E_n`$. Conditional on the modular terminal bridge, a modular mask return that fails at $`\alpha`$ has probability exactly

```math
 \frac{(u_I(x)-u_I(\alpha))u_{I^c}(x)}{u_n(x)}
 \le \theta\,\frac{u_I(x)u_{I^c}(x)}{u_n(x)}\le\theta .
```

The two masked digit lists are independent before conditioning, and the sum of their polynomials is the full difference. Sum this inequality over the chosen masks and use the same native-bridge resampling as before. For a prefix, $`G_I`$ is the current difference multiplied by a power of the nonzero mark, so its vanishing records exactly a meeting. [All-mask collision comparison, (1)](when-a-modular-binary-collision-is-already-an-algebraic-collision.md#the-projection-supplied-by-the-lift)
