# How much of a small cut can lie in arithmetic progressions?

Fix $`0<c_0\le C_0`$, $`\epsilon>0`$ and an integer $`t\ge1`$. Let $`c_0\log p\le n\le C_0\log p`$ and let $`x\in\mathbb F_p^\times`$ have order at least $`n`$. In the additive Cayley graph take the $`2n`$ labeled jumps $`\pm x^i`$ for $`0\le i<n`$ with equal probabilities. Write $`\Phi(A)`$ for the probability of leaving $`A`$ in one step from a uniform point of a nonempty set $`A`$. Let $`b=b_n(x)`$ be the largest number of these positive powers on which all binary subset sums are distinct.

There are constants $`c,\eta>0`$ and $`K<\infty`$ depending only on the four fixed parameters such that, outside $`O(X^\epsilon)`$ primes in each sufficiently large dyad $`[X,2X]`$, the following holds simultaneously for all such $`n,x`$. Let $`|A|\le p^\eta`$ and let $`U`$ be a union of $`J`$ generalized arithmetic progressions. Each may use its own translate, steps and lengths. Write each as $`u+\sum_{j=1}^t[0,L_j-1]a_j`$ with positive integer lengths and require $`\prod_jL_j\le p^\eta`$. Then

```math
 \frac{|A\cap U|}{|A|}
 \le K\Phi(A)+2J e^{-cb}.
 \tag{1}
```

For a proper progression the volume $`\prod_jL_j`$ equals its size. In particular (1) applies to a union of any $`J`$ ordinary arithmetic progressions of size at most $`p^\eta`$. The all-prime dissociation bound gives $`b\gg_{C_0}n(\log\log n/\log n)^3`$ for large $`n`$. Hence a small cut covered to any fixed positive fraction by such progressions must use exponentially many in this last quantity, provided its conductance is sufficiently small compared with the fraction. The proof controls the mass reaching each progression by a walk whose jumps are selected from the original list. [Dissociation bound at logarithmic width](three-fixed-block-constructions-for-every-prime-cycle.md#an-unconditional-product-at-logarithmic-width)

## A simultaneous sieve for short integer combinations

Put $`g_i=x^i`$ and $`e_i=|(A+g_i)\setminus A|/|A|`$. A jump and its negative have the same escape probability, so $`\sum e_i=n\Phi(A)`$. If $`Z`$ is a sum of the $`g_i`$ with independent fair bits, its Shannon entropy in nats satisfies

```math
 b\log2\le H(Z)\le\log|A|+n\Phi(A)\log2.
 \tag{2}
```

For the lower bound condition on bits outside a largest dissociated list. For the upper bound add an independent uniform point of $`A`$, which can only increase entropy. Adding one fair bit to this uniform point increases its entropy by $`e_i\log2`$, by counting its two possible translates on and off their overlap. Independent noise from previous bits decreases this increment by data processing for the mutual information of this bit with their sum.

Choose a sufficiently small constant $`\lambda>0`$. By (2), $`b\le\lambda n`$ whenever $`\Phi(A)\le\delta`$ and $`\eta/(c_0\log2)+\delta\le\lambda`$. Above $`\delta`$, (1) follows by taking $`K\ge1/\delta`$. The first $`b+1`$ powers admit a signed return. Remove initial zero coefficients and change its sign to obtain a monic polynomial with constant $`\pm1`$ and coefficients in $`\{-1,0,1\}`$. Choose any monic irreducible integer factor $`P`$ with $`P(x)=0\bmod p`$. For $`\alpha`$ a complex root, the evaluation $`\mathbb Z[\alpha]\to\mathbb F_p`$ sends $`\alpha`$ to $`x`$. In particular a modularly dissociated list is dissociated at $`\alpha`$. Write $`d=\deg P\le b`$ and $`H=\log M(P)`$. All conjugates of $`\alpha`$ have absolute value less than 2 by domination of the leading term at modulus at least 2.

For sufficiently small $`\lambda=\lambda(c_0,C_0,t,\epsilon)`$ and all large $`X`$, every such marked factor has $`d>t`$. Indeed the conjugate bound gives only finitely many possible monic $`P`$ of degree at most $`t`$. Torsion sources in this finite list have bounded modular order. At every remaining source some conjugate has modulus $`R>1`$ by Kronecker's theorem. Choose a fixed $`q`$ with $`R^q\ge2`$. For any signed word of width $`m`$ with nonzero value at $`\alpha`$, its absolute norm is at most $`m^d e^{(m-1)H}`$. Choose $`m=\lfloor c_1 n\rfloor`$ with $`0<c_1<1`$ small enough for the entire finite list that this is less than $`p`$. Then the powers at stride $`q`$ in this prefix are dissociated, first by leading-term domination in characteristic zero and then by the norm bound. This forces $`b\gg_{C_0,t} n`$, contradicting the chosen $`\lambda`$.

For the dyad put $`N=\lceil C_0\log(2X)\rceil`$ and choose a small constant $`0<\rho<1/4`$. Pool every irreducible factor of every eligible signed polynomial of degree at most $`\lambda N`$, without requiring an actual marked root. The pool has size $`O(N3^{\lambda N+1})`$. Take all integer polynomials $`F`$ of degree less than $`N`$ whose coefficient $`\ell^1`$ norm is at most $`\lfloor2\rho N\rfloor`$, including zero. Even with repeated exponents their number is at most

```math
 2^{\lfloor2\rho N\rfloor}
 \binom{N+\lfloor2\rho N\rfloor}{\lfloor2\rho N\rfloor}
 \le \exp\big(O(\rho\log(2/\rho)N)\big).
```

For every pooled $`P`$, every $`t+1`$ such polynomials $`F_i`$, and all integers $`|v_i|\le t!(2X)^\eta`$, discard the prime divisors in the dyad of the nonzero norms of $`\sum_i v_iF_i(\alpha)`$. Conjugacy makes the choice of root immaterial. The logarithm of each nonzero absolute norm is at most $`d\log((t+1)t!(2X)^\eta\,2N)+NH=O_{C_0,t}((\log X)^2)`$, using $`H\le d\log2`$ and $`\eta\le1`$. The number of discarded primes is bounded by

```math
 X^{\,O_{C_0,t}(\lambda+\eta+\rho\log(2/\rho))+o(1)}.
 \tag{3}
```

First choose $`\lambda,\rho`$ sufficiently small for (3) and the finite-degree exclusion; then take $`\eta,\delta>0`$ sufficiently small for (2) and (3). This costs $`O(X^\epsilon)`$ primes in total.

At a remaining prime fix one marked source and one progression shape. All values $`F(\alpha)`$ for which $`F(x)\in\sum_j[-(L_j-1),L_j-1]a_j`$ lie in one rational subspace $`W\subset\mathbb Q(\alpha)`$ of dimension at most $`t`$. Indeed, take any $`t+1`$ such values and choose integer coordinate columns representing their reductions. If the columns have rank $`s>0`$, select $`s`$ independent columns and $`s`$ independent rows on them, and express one additional column by Cramer's rule. The resulting integer relation holds in all rows, is nonzero and has coefficients at most $`s!\prod_j L_j\le t!p^\eta`$ by the determinant formula. Rank zero gives a relation on one column. The corresponding combination of native values vanishes by the sieve, since its norm would otherwise be divisible by $`p`$. Every $`t+1`$ values are thus dependent, proving the claim also when the shape has repeated steps.

## A set of jumps for every rational projection

Discard the last $`t`$ starting indices and any $`i`$ for which some $`e_{i+j}>4(t+1)\Phi(A)`$ with $`0\le j\le t`$. At least $`n/2`$ good indices remain for large $`n`$ by Markov's inequality. Intersect them with all $`2n-1`$ translates in the integer index line of a fixed dissociated $`b`$-set. The sum of intersection sizes is the product of the two set sizes. Translation of indices multiplies powers by a nonzero scalar. Thus there is a dissociated set $`D`$ of $`m\ge b/4`$ good starts. Put $`\mathcal P=\bigcup_{j=0}^t(D+j)`$, so $`|\mathcal P|\le(t+1)m`$. All its jumps have escape at most $`4(t+1)\Phi(A)`$.

Fix any rational subspace $`W`$ of dimension at most $`t`$. Its inverse images under multiplication by $`1,\alpha,\ldots,\alpha^t`$ have intersection zero: a nonzero vector in the intersection would give $`t+1`$ independent multiples in $`W`$ since $`d>t`$. Hence the joint projection of the binary sums on $`D`$ by these $`t+1`$ maps into $`\mathbb Q(\alpha)/W`$ is injective. At least one shifted list $`D+j`$ has $`2^{m/(t+1)}`$ or more distinct projected sums. It contains at least $`\kappa_t m`$ projected-dissociated sites for a fixed $`\kappa_t>0`$ and large $`m`$. To see this, take lexicographically first representatives for its distinct sums. Any set of coordinates shattered by the representatives is dissociated: two equal subset sums there would let one replace the lexicographically larger pattern, leaving the other coordinates fixed. The Sauer–Shelah bound for a family shattering at most $`u`$ coordinates is $`\sum_{i=0}^u\binom mi`$. It follows by induction on coordinates, splitting into the union and intersection of the two coordinate slices, whose shattering dimensions are at most $`u`$ and $`u-1`$. For $`u=\lfloor\kappa_t m\rfloor`$ this bound is strictly below $`2^{m/(t+1)}`$ when $`\kappa_t`$ is small enough.

Take an even integer $`k`$ as large as possible subject to $`k\le\min(\kappa_t m/2,\rho n)`$; thus $`k\gg_{\rho,t} b`$ for large $`b`$. Bounded $`b`$ can be absorbed by reducing the final exponent constant when $`J\ge1`$. Consider $`k`$ independent signed jumps with uniformly sampled labels in $`\mathcal P`$. For each fixed $`W`$ use the projected-dissociated sublist just found. At each sampling the conditional probability of a previously unused label of this sublist is at least $`a_t=\kappa_t/(2(t+1))`$. If $`Z_*`$ counts the distinct labels hit in it, sequential conditioning gives $`\mathbb E 2^{-Z_*}\le(1-a_t/2)^k`$. Given the unsigned labels and all signs except one per distinct hit, the remaining fair signs have distinct projected sums, since the projection is a rational vector space. Every projected endpoint atom therefore has mass at most $`(1-a_t/2)^k`$.

For any starting point in $`\mathbb F_p`$ and any single progression, consider all signed paths ending there, meaning in that progression. Differences from a fixed such path are integer words of coefficient $`\ell^1`$ norm at most $`2k`$ with reductions in the difference shape. By the sieve they all lie in the associated $`W`$ at $`\alpha`$. The native endpoints of those paths belong to one coset of $`W`$, giving the preceding atom bound for the modular hitting probability. A union of $`J`$ progressions consequently has hitting probability at most $`J(1-a_t/2)^k`$ from every point, with no common orientation requirement.

## A partially covered cut

Let $`T`$ be the symmetric walk just constructed for one step and $`T_A=1_A T1_A`$ its restriction with killing outside $`A`$. Use counting measure for inner products. The bound on the selected escapes gives $`\langle1_A,(I-T_A)1_A\rangle\le4(t+1)\Phi(A)|A|`$. Set $`\gamma=a_t/4`$ and let $`\Pi`$ be the orthogonal spectral projection of $`T_A`$ onto eigenvalues at least $`1-\gamma`$. For $`B=A\cap U`$ write $`\tau=|B|/|A|`$ and $`v=4(t+1)\Phi(A)/\gamma`$. The spectral theorem gives $`\|(I-\Pi)1_A\|^2\le v|A|`$, and Cauchy–Schwarz gives

```math
 \|\Pi1_B\|^2\ge |A|\big(\tau-\sqrt{\tau v}\big)_+^2 .
```

Since $`k`$ is even, $`\langle1_B,T_A^k1_B\rangle\ge(1-\gamma)^k\|\Pi1_B\|^2`$. By counting unrestricted paths from $`B`$, the same inner product is at most $`|B|J(1-a_t/2)^k`$. For $`\tau>0`$ divide by $`\tau|A|(1-\gamma)^k`$ to obtain

```math
 (\sqrt{\tau}-\sqrt v)_+^2
 \le J\left(\frac{1-a_t/2}{1-\gamma}\right)^k .
```

The ratio is strictly less than one. Squaring the resulting upper bound on $`\sqrt\tau`$ and using $`k\gg_{\rho,t}b`$ proves (1).

## Cuts with many additive quadruples

For each fixed $`D\ge1`$, keeping the same exceptional-prime allowance and width and order assumptions, there exist $`\eta_D,\delta_D>0`$ such that

```math
 |A|\le p^{\eta_D},\qquad
 \#\{(a,b,c,d)\in A^4:a+b=c+d\}\ge |A|^3/D
 \quad\Longrightarrow\quad \Phi(A)\ge\delta_D
```

for nonempty $`A`$. The Balog–Szemerédi–Gowers theorem gives $`A'\subset A`$ with $`|A'|\gg_D|A|`$ and $`|A'+A'|\ll_D|A'|`$. Green and Ruzsa place $`A'`$ inside a proper coset progression of rank $`t=O_D(1)`$ and size $`O_D(|A|)`$. Take $`\eta_D=\eta/2`$ for the exponent in (1) at this rank. For all large primes the progression has size at most $`p^\eta<p`$, so its subgroup is trivial and its box volume is its size. Apply (1) with this single progression and use $`b\to\infty`$. In particular the same conclusion holds when $`|A+A|\le D|A|`$ by Cauchy–Schwarz. [Balog–Szemerédi–Gowers theorem, Theorem 1.6](https://arxiv.org/pdf/math/0701585#page=2) · [Green–Ruzsa, Theorem 1.1](https://arxiv.org/pdf/math/0505198#page=2)
