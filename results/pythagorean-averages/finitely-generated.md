# Characteristic factors for two Pythagorean averages with finitely many prime maps

OpenAI Codex and Cinna Davis · 27 December 2026. Written argument for https://github.com/1337isnot1337/solved-conjectures/issues/3049 .

## Questions and conclusions

A multiplicative action on a probability space consists of commuting invertible measure-preserving transformations $`T_n`$, with $`T_1`$ the identity and $`T_{mn}=T_m T_n`$. The action is **finitely generated** in the sense used here if there are only finitely many distinct $`T_p`$ at primes. We use the extension to positive rationals by division and write $`T_s F=F\circ T_s`$.

Let $`\mathcal X_p`$ denote the pretentious factor of this action. Its $`L^2`$ space consists of the vectors whose spectral measures are supported on pretentious characters. See Frantzikinakis, Theorem 2.4 at https://arxiv.org/pdf/2503.15175 and Frantzikinakis and Mountakis, Remark 2 at https://arxiv.org/pdf/2508.09778#page=3 . Write $`F_p=\mathbb E(F\mid\mathcal X_p)`$. All test functions below are bounded. No ergodicity assumption is made.

The argument answers the following two questions affirmatively.

- Frantzikinakis and Mountakis, §1.4, https://arxiv.org/pdf/2508.09778#page=6 . For a finitely generated action, if $`F_p=0`$ or $`G_p=0`$, then

```math
\lim_{N\to\infty}\mathbb E_{1\le n\lt m\le N}
\int T_{mn}F\ T_{m^2-n^2}G\ T_{m^2+n^2}H\,d\mu=0 .
\tag{1}
```

- Frantzikinakis, §9.4, Problem 5 at https://arxiv.org/pdf/2503.15175#page=47 . For a finitely generated action, if **any** of $`F_p,G_p,H_p`$ vanishes, then

```math
\lim_{N\to\infty}\mathbb E_{1\le 2n\lt m\le N}
\int T_{mn}F\ T_{m^2-n^2}G\ T_{m^2-4n^2}H\,d\mu=0 .
\tag{2}
```

In particular (1) gives positive-measure Pythagorean recurrence for finitely generated actions. We prove positivity of the limiting average at the end. This is the finitely generated case discussed after (92) at https://arxiv.org/pdf/2411.17523#page=34 . It leaves the arbitrary finite-color problem and Frantzikinakis's more general Problem 4 at https://arxiv.org/pdf/2503.15175#page=46 open.

## A norm estimate

Take the polynomials $`P_1,P_2,P_3`$ and the averaging triangle from either row of https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pythagorean-averages/prime-count-bound.md . Allow any permutation in the second row. We prove the stronger assertion

```math
\left\|\mathbb E_{m,n}
 (T_{P_1/P_3}F)(T_{P_2/P_3}G)\right\|_2
 \longrightarrow 0
\quad\text{if } F_p=0\ \text{or }G_p=0 .
\tag{3}
```

Here and below the average is uniform on the appropriate integer triangle. Shifting each integral by $`T_{1/P_3}`$ and pairing with the remaining test gives (1) and (2). For (2) choose a permutation placing an orthogonal test in a numerator. The roles of the two numerators in the proof are interchangeable, including for (1), since both are split with disjoint simple linear factors.

Partition the primes into classes $`\mathcal P_i`$ having a common map $`U_i=T_p`$ within each class. This prime-count parametrization for finitely generated actions also appears for one argument in the work of Charamaras, Koutsogiannis and Tsinas, https://arxiv.org/abs/2609.00405 , and Shmalo, https://doi.org/10.5281/zenodo.25167876 . Here we need joint control for different polynomial arguments.

Retain the index sets $`I,J`$ and the counts $`a,b,a',b'`$ of the arithmetic lemma at the link above. Thus $`I`$ indexes the classes with divergent reciprocal sum. Write $`U^u=\prod_{i\in I}U_i^{u_i}`$ and $`V^r=\prod_{i\in J}U_i^{r_i}`$. The two transformations in (3) are

```math
U^a V^{a'},\qquad U^b V^{b'} .
```

We prove (3) for $`F_p=0`$. For fixed bounded $`G`$ the norm of the averaging operator applied to any $`F\in L^2`$ is at most $`\|F\|_2\|G\|_\infty`$. This permits approximation in the first function.

### Continuous spectrum of the active transformations

Suppose first that the spectral measure of $`F`$ for the $`\mathbb Z^I`$-action $`U`$ has no atoms. For any sequence of integer boxes $`Q_N\subset\mathbb Z^I`$ with all sides tending to infinity,

```math
\sup_{\|w\|_2\le1}\mathbb E_{u\in Q_N}
|\langle U^u F,w\rangle|^2\longrightarrow0 .
\tag{4}
```

Indeed the positive operator averaging the rank-one operators with vectors $`U^u F`$ has Hilbert–Schmidt norm squared

```math
\mathbb E_{u,v\in Q_N}|\langle U^{u-v}F,F\rangle|^2
=\iint\left|\mathbb E_{u\in Q_N}(\xi/\zeta)(u)\right|^2
             \,d\sigma_F(\xi)d\sigma_F(\zeta).
```

Here $`\sigma_F`$ is the active spectral measure. The integrand tends to zero off the diagonal by the geometric sum formula, even for moving boxes. The diagonal is null. Operator norm is bounded by Hilbert–Schmidt norm, proving (4). The same assertion holds for $`V^r F`$ since the actions commute.

Fix $`\epsilon>0`$ and use the boxes $`U_N,V_N`$, finite set $`D`$, bound $`C`$ and good event of the arithmetic lemma. Pair the average in (3) with an arbitrary $`w`$ of $`L^2`$ norm at most one. Bad inputs contribute at most $`\epsilon\|F\|_2\|G\|_\infty`$. The remaining contribution in absolute value is bounded by

```math
C\sum_{r,s\in D}\mathbb E_{v\in V_N}\mathbb E_{u\in U_N}
\left|\left\langle U^u V^r F,\ w\,\overline{U^v V^s G}\right\rangle\right|.
```

For each fixed $`v,s`$ the testing vector has norm at most $`\|G\|_\infty`$. By Cauchy–Schwarz and (4) the last display tends to zero uniformly in $`w`$. Now let $`\epsilon`$ decrease to zero. This proves (3) in the continuous case.

### Active eigenfunctions

For an active character $`\rho\in\widehat{\mathbb Z^I}`$, define the completely multiplicative phase $`\widetilde\rho`$ to have value $`\rho(e_i)`$ on primes of class $`i\in I`$ and 1 on the remaining primes. A phase $`f`$ is pretentious if

```math
\sum_{p\ \mathrm{prime}}\frac{1-\Re(f(p)\overline{\chi(p)}p^{-it})}{p}
\lt\infty
```

for some Dirichlet character $`\chi`$ and real $`t`$. Changing its values on primes of $`J`$ cannot affect this property, since those primes have finite reciprocal sum.

The spectral measure for the full multiplicative action is the image of the joint $`(U,V)`$ spectral measure under the dual of the prime-count map. This follows by comparing Fourier coefficients. Consequently the active spectral measure of a function orthogonal to $`\mathcal X_p`$ gives zero mass to the set of $`\rho`$ for which $`\widetilde\rho`$ is pretentious. This set is Borel by the spectral description of the factor or directly by bounding the nonnegative partial sums in the definition and projecting compact sets for bounded $`t`$ and fixed $`\chi`$.

Decompose $`F`$ using the countably many point atoms of its active spectral measure and the continuous remainder. The remainder was handled above. Each atom gives an active eigenfunction of character $`\rho`$ with $`\widetilde\rho`$ nonpretentious. It is enough to treat one such eigenfunction, truncated to be bounded if necessary, since its modulus is $`U`$-invariant.

Suppose, then, that $`U^u F=\rho(u)F`$. Tightness of $`a',b'`$ in the arithmetic lemma lets us restrict them to a fixed finite set at arbitrarily small cost in norm. For each fixed $`r,s\in\mathbb Z^J`$ the corresponding contribution is

```math
(V^r F)\ \mathbb E_{m,n}
    1_{\{a'=r,\ b'=s\}}\rho(a)\ U^b(V^s G).
\tag{5}
```

We show that the average on the right tends to zero in norm. By the spectral theorem for $`U`$ on $`V^s G`$, it suffices by dominated convergence to show for each $`\psi\in\widehat{\mathbb Z^I}`$ that

```math
\mathbb E_{m,n}1_{\{a'=r,\ b'=s\}}\rho(a)\psi(b)\longrightarrow0 .
```

Use character orthogonality on the two copies of $`\mathbb Z^J`$ to expand the indicator by integrating $`\eta(a'-r)\theta(b'-s)`$ over their dual tori. Up to constants of modulus one the resulting averages are

```math
\mathbb E_{m,n}
\alpha(P_1)\beta(P_2)\overline{\alpha\beta}(P_3),
```

where $`\alpha`$ agrees with $`\widetilde\rho`$ on all the active primes and $`\beta`$ similarly extends $`\psi`$ with the chosen inactive phases. Thus $`\alpha`$ is nonpretentious and hence aperiodic by the Daboussi–Delange criterion, as stated in Lemma 2.5 at https://arxiv.org/pdf/2607.04903#page=6 .

Apply Frantzikinakis, Klurman and Moreira, Theorem 3.1 at https://arxiv.org/pdf/2407.08360#page=12 . Use the even extensions of the multiplicative functions, with value zero at zero. In the first row the independent linear forms are $`m,n,m-n,m+n`$, with the additional irreducible quadratic $`m^2+n^2`$. In the second row add $`m-2n,m+2n`$ and use the trivial multiplicative function on the auxiliary irreducible form $`m^2+n^2`$. The aperiodic function occurs on a linear form nonproportional to all other linear forms. The domains are homogeneous convex sectors intersected with the box, of positive limiting relative size. The result gives zero in both cases. Integrating over the two tori by dominated convergence proves (5) tends to zero. This finishes (3).

## Convergence and the positive-measure consequence

We include the details giving an actual limit, since a positive upper density of good parameters alone would not establish a positive lower limit.

For any finitely generated action and either row, the averages in (3) with arbitrary bounded $`F,G`$ converge in $`L^2`$. By (3) replace both functions by $`F_p,G_p`$. We explain why for these functions the averages admit approximation by periodic data.

A pretentious character taking finitely many values at primes agrees with some Dirichlet character away from a prime set of finite reciprocal sum. Indeed, in the pretentious model one must have $`t=0`$. Otherwise the points $`p^{it}`$ in a fixed closed arc of positive length disjoint from the finite set of values $`f(p)\overline{\chi(p)}`$ would contribute a divergent sum. To see the divergence, take disjoint intervals

```math
[\exp((2\pi j+c)/|t|),\ \exp((2\pi j+d)/|t|)]
```

mapping into that arc, with $`0\lt d-c\lt 2\pi`$. The prime number theorem gives reciprocal prime mass at least a positive constant times $`1/j`$ on each sufficiently late interval. With $`t=0`$, nonzero summands apart from the weight $`1/p`$ are bounded below by a positive constant, giving the assertion.

It follows that each active coordinate of such a character is a root of unity, since its prime class has divergent reciprocal sum. Thus the possible active characters form a countable set. The active spectral measures of $`F_p,G_p`$ are supported on that set by the joint spectral description above, so each function can be approximated in $`L^2`$ by finite sums of bounded active eigenfunctions with pretentious active characters. For products, first approximate one test with the other fixed, then the second with the first approximation fixed. The elementary product estimate used after (3) controls both errors.

Fix one of these eigenfunctions $`f`$. Outside a prime set $`S`$ of finite reciprocal sum containing all inactive primes, we have $`T_p f=\chi(p)f`$ for some Dirichlet character $`\chi`$ of period $`q`$. Include primes dividing $`q`$ in $`S`$. We claim that, uniformly as $`N`$ tends to infinity, the probability that any of $`P_1,P_2,P_3`$ is divisible by a prime of $`S`$ greater than $`M`$ tends to zero as $`M\to\infty`$.

For a linear factor this follows by the union bound, since each such prime divisor is at most $`3N`$ and has probability $`O(1/p)`$ by counting a residue class in one variable. For $`m^2+n^2`$ we need the same estimate through $`2N^2`$. For each odd prime with a root of $`-1`$, the solutions lie on at most two lattices $`m\equiv z n\pmod p`$ with $`z^2\equiv-1\pmod p`$. Distinct points on a single such lattice are separated by Euclidean distance at least $`\sqrt p`$ since the sum of squares of their difference is a positive multiple of $`p`$. The same separation holds for the zero residue pair if there is no root. Packing disks bounds the number of points in the box by $`O((1+N/\sqrt p)^2)=O(N^2/p)`$ in the relevant range. This proves the claim since the triangle has area comparable to $`N^2`$.

Only finitely many primes remain to be treated individually. Discard the event that any valuation at a prime at most $`M`$ exceeds a large fixed bound. The tightness proof for small primes in the arithmetic lemma shows that the discarded probability can be made arbitrarily small. For a retained input and $`t`$ equal to any one of the polynomial values put $`d_t=\prod_{p\le M}p^{v_p(t)}`$, taking $`M`$ at least as large as every prime dividing $`q`$. We have

```math
T_t f=\chi(t/d_t)\,T_{d_t} f.
```

For a ratio of two such values the same rule uses the quotient of the phases and the quotient of the small-prime parts. This follows because the operators commute, including their inverses. These models, set to zero on violations of the small-prime bounds, are periodic in $`m,n`$. Indeed residues modulo $`q`$ times a sufficiently large fixed product of prime powers determine each bounded valuation and the remaining unit modulo $`q`$. On the event of an exceptional large prime the model may be wrong but is still bounded. Its mean norm error can thus be made arbitrarily small in the limit. Any fixed periodic model has a limit on the triangle by counting each residue pair. This proves norm convergence.

Finally take a measurable set $`E`$ of measure $`\delta>0`$ and put $`f=1_E`$, $`h=\mathbb E(f\mid\mathcal X_p)`$. For the first row the limit of

```math
\mathbb E_{1\le n\lt m\le N}
\int T_{2mn}f\ T_{m^2-n^2}f\ T_{m^2+n^2}f\,d\mu
\tag{6}
```

equals the limit with all three tests replaced by $`h`$. For the first two positions apply (3), using $`T_2 f`$ in the first and the invariance of the factor. The third replacement is then exact by conditioning on the factor.

On the pretentious factor apply Frantzikinakis and Mountakis, Theorem 4.1 at https://arxiv.org/pdf/2508.09778#page=17 , with parameters $`a=b=1`$ and nonnegative test $`h`$. For a set of pairs of positive upper density with $`m>n`$, the last integral with all three tests $`h`$ is at least $`\delta^3/2`$. Since those integrals are nonnegative and the triangle average converges, its limit is strictly positive. This proves (6) has a positive limit and supplies a Pythagorean triple with a positive-measure intersection.

The finite number of prime maps is essential to this argument. It gives finitely many count coordinates and allows the primes in all classes with convergent reciprocal sum to be treated together. Neither reduction has been established here for arbitrary multiplicative actions.
