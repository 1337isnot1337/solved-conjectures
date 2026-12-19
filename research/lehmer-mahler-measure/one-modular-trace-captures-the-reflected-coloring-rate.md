# One modular trace captures the growth of the reflected coloring count

Let $`H(X)=X^eQ(X+X^{-1})`$ be a monic reciprocal irreducible noncyclotomic integer polynomial of degree $`2e`$. For each odd prime $`\ell`$ let $`\Psi_\ell`$ be the minimal polynomial of $`\zeta_\ell+\zeta_\ell^{-1}`$. Define two positive integers
```math
 n_\ell=|\mathop{\mathrm{Res}}(Q,\Psi_\ell)|,\qquad
 b_\ell=\max_{a\in\mathbb Z}\gcd(Q(a),\Psi_\ell(a)).
```
Every common divisor divides the nonzero resultant, so this maximum exists. Then
```math
  \log(n_\ell/b_\ell)=o_H(\ell),\qquad
  \lim_{\ell\to\infty,\ \ell\ {\rm prime}} \frac{2\log b_\ell}{\ell}
       =\log M(H).
```
For all sufficiently large $`\ell`$, every prime divisor of $`b_\ell`$ is congruent to $`1`$ or $`-1`$ modulo $`\ell`$. One maximizing integer $`a`$ supplies $`b_\ell`$ explicit words in each reflection section using a single second-order recurrence. When the two signed filters have isolated factor $`H`$, their full reflection sections have maximal size $`n_\ell`$. Thus the recurrence captures their full logarithmic growth rate. The cycle length at which the estimate takes effect can depend on $`H`$. [Maximal counts and the resultant limit](reflection-sections-of-cyclic-signed-coloring-tensors.md).

## The loss from overlapping conjugates

Let $`L`$ be the splitting field of $`H`$. Write the distinct roots of $`Q`$ as $`t_i=\alpha_i+\alpha_i^{-1}`$ and put $`w_i=\Psi_\ell(t_i)`$. Each $`\alpha_i`$ is an algebraic unit and
```math
  w_i=\alpha_i^{-(\ell-1)/2}\frac{\alpha_i^\ell-1}{\alpha_i-1}.
```
Each fixed rational prime $`p`$ divides $`n_\ell`$ for only finitely many prime lengths. For $`\ell\ne p`$ a positive valuation of some $`w_i`$ at a prime above $`p`$ forces the reduction of $`\alpha_i`$ to have order exactly $`\ell`$. These orders belong to a fixed finite set at $`p`$. For $`p=\ell`$ a contribution requires $`\ell\mid Q(2)`$. We can discard all fixed primes ramifying in $`L`$, dividing $`2\mathop{\mathrm{disc}}(Q)`$, or dividing the orders of the finitely many roots of unity in the pair comparisons below.

For each remaining $`p`$, fix a prime $`\mathfrak P`$ of $`L`$ above it and normalize its valuation by $`v_{\mathfrak P}(p)=1`$. Put
```math
 d_i=v_{\mathfrak P}(w_i),\qquad D_p=\sum_i d_i=v_p(n_\ell),
 \qquad u_p=\max_i d_i .
```
The multiset of valuations is independent of the prime chosen over $`p`$ by Galois symmetry. It satisfies
```math
 D_p-u_p\ \le\ \sum_{i\lt j}\min(d_i,d_j).
```
For multiplicatively independent $`\alpha_i,\alpha_j`$, the number-field gcd estimate of Corvaja and Zannier gives
```math
 \sum_{\mathfrak P}\min\left(
     \mathop{\mathrm{ord}}_{\mathfrak P}(\alpha_i^\ell-1),
     \mathop{\mathrm{ord}}_{\mathfrak P}(\alpha_j^\ell-1)\right)
     \log N\mathfrak P=o_H(\ell).
```
Here the sum is over finite primes with integral valuations. The theorem applies to the two units raised to the indicated powers, and independence excludes the exceptional multiplicative relations. Each $`w_i`$ divides $`\alpha_i^\ell-1`$ in the ring of integers. [Corvaja–Rudnick–Zannier, Proposition 3 and its application](https://arxiv.org/pdf/math/0309215#page=4).

For a dependent pair, equality of the positive absolute heights of conjugates forces the exponents in any nontrivial dependence to have equal absolute value. Thus $`\alpha_j=\xi\alpha_i^{\pm1}`$ for a root of unity $`\xi\ne1`$. If both reductions had order $`\ell`$, the reduction of $`\xi`$ would have order dividing $`\ell`$. For all large $`\ell`$ this is impossible outside the discarded primes. Summing over rational primes gives
```math
                     \sum_p(D_p-u_p)\log p=o_H(\ell).
```

## Recovering a single integer trace

At any contributing prime the trace of a primitive $`\ell`$th root in characteristic $`p`$ has Frobenius orbit of length equal to the least $`f\ge1`$ with $`p^f\equiv\pm1\bmod\ell`$. Frobenius permutes the $`t_i`$ and preserves the valuations over the chosen prime. When $`p\not\equiv\pm1\bmod\ell`$, the maximal positive valuation therefore occurs at least twice. In that case $`D_p\le2(D_p-u_p)`$, and there is no common root in $`\mathbb F_p`$.

For $`p\equiv\pm1\bmod\ell`$ every contributing trace reduces to $`\mathbb F_p`$. Each such root of $`Q`$ is simple and lifts uniquely to a root in $`\mathbb Z_p`$. Its residues modulo $`p^j`$ are precisely the solutions of $`Q(a)=0\bmod p^j`$ above that root. Consequently the largest simultaneous precision over all traces at this prime is $`p^{u_p}`$. The Chinese remainder theorem gives the exact formula for all sufficiently large $`\ell`$,
```math
 b_\ell=\prod_{p\equiv\pm1\ (\mathrm{mod}\ \ell)}p^{u_p},
 \qquad 0\le\log(n_\ell/b_\ell)\le2\sum_p(D_p-u_p)\log p .
```
Evaluation at a maximizing $`a`$ gives a surjective ring map from $`\mathbb Z[T]/(Q,\Psi_\ell)`$ onto $`\mathbb Z/b_\ell\mathbb Z`$. If all distinct pairs of traces have multiplicatively dependent lifts, the pairwise overlaps vanish exactly for large $`\ell`$, giving $`b_\ell=n_\ell`$. In general the logarithmic estimate suffices for the asserted limit.

Write $`b=b_\ell`$ and use the recurrence $`c_{j+2}=a c_{j+1}-c_j\bmod b`$. In the free quadratic algebra with $`z^2-az+1=0`$, the identities $`\Phi_\ell(z)=z^{(\ell-1)/2}\Psi_\ell(a)=0`$ and $`H(z)=z^eQ(a)=0`$ give periodicity, zero sum and the two convolution constraints for every pair of initial values. The $`b^2`$ words are distinct on their first two sites. Multiples of the initial pair $`(2,a)`$ give $`b`$ symmetric words, and multiples of $`(0,1)`$ give $`b`$ antisymmetric words. Indeed the first sequence has $`c_{-1}=c_1`$ and the second has $`c_{-1}=-c_1`$. The integer $`b`$ is odd for all sufficiently large prime lengths. This uses the trace also at primes congruent to minus one, where the primitive root lies in a quadratic extension. [Congruence and recurrence checks](verify_modular_trace_coloring_rate.gp).

## Using the same trace on several prime cycles

Fix any number $`k`$ of distinct prime lengths $`\ell_j\in[N,2N]`$. There is a single integer $`a`$ and pairwise coprime moduli $`b'_j\mid b_{\ell_j}`$ such that, uniformly over those choices as $`N\to\infty`$,
```math
 b'_j\mid\gcd(Q(a),\Psi_{\ell_j}(a)),\qquad
 \log(n_{\ell_j}/b'_j)=o_{H,k}(N)\quad(1\le j\le k).
```
Indeed for distinct primes $`r,s\in[N,2N]`$ one has $`\log\gcd(n_r,n_s)=o_H(N)`$ uniformly. At a good prime the minimum of two sums of nonnegative valuations is bounded by the sum over all cross pairs of their pairwise minima. For independent conjugates apply the same gcd theorem to $`(\alpha_i^r,\alpha_j^s)`$. Its bound is uniform for these exponents since the theorem has only finitely many exceptions outside the specified multiplicative relations and both exponents are at most $`2N`$. For dependent lifts the reduced orders would be the distinct primes $`r,s`$ while the two lifts differ up to inversion by torsion of fixed order. Raising both to that torsion order preserves their respective prime orders for large $`N`$ and makes them equal up to inversion. This also excludes the diagonal pair.

Assign each prime power in the least common multiple of the $`b_{\ell_j}`$ to an index attaining its highest valuation, then retain its full power at that index. At index $`j`$ the logarithmic loss is bounded by $`\sum_{i\ne j}\log\gcd(n_{\ell_i},n_{\ell_j})`$. The retained moduli are coprime and their individual maximizing traces can be combined by the Chinese remainder theorem. In particular one modulus $`B=\prod_j b'_j`$ divides $`Q(a)`$ and
```math
 \log B=\frac{\log M(H)}{2}\sum_j\ell_j+o_{H,k}(N).
```
Thus the quantity whose uniform lower bound would give the Lehmer gap can be measured on scalar traces and on any fixed number of comparable prime cycles together. The leading coefficient $`\log M(H)/2`$ still depends on the polynomial.

## A normalized second moment recovers the measure

Put $`g_\ell(a)=\gcd(Q(a),\Psi_\ell(a))`$. It is periodic modulo $`n_\ell`$ by the resultant identity, so averaging over a period equals taking its natural mean over integers. Denote this average by $`\mathbb E_a`$. For all real $`s\ge0`$,
```math
 \lim_{\ell\to\infty,\ \ell\ {\rm prime}}
 \frac{2}{\ell}\log\mathbb E_a[g_\ell(a)^s]
       =\max(s-1,0)\log M(H).
```
In particular the normalized second moment captures the full rate, and the first moment has zero exponential rate. The same limit at $`s=2`$ holds with variance in place of the second moment.

Indeed $`g_\ell(a)\mid b_\ell`$ for every $`a`$ by the prime-by-prime formula. Its dependence is periodic already modulo $`b_\ell`$ since it equals $`\gcd(Q(a),\Psi_\ell(a),b_\ell)`$. At $`p^u\Vert b_\ell`$ there are at most $`e`$ simultaneous roots modulo each $`p^j`$ for $`1\le j\le u`$, by simplicity of the roots of $`Q`$. The identity $`g=\sum_{h\mid g}\varphi(h)`$ and the Chinese remainder theorem give
```math
  1\le \mathbb E_a[g_\ell(a)]
     \le\prod_{p^u\Vert b_\ell}(1+eu)
     \le(1+e)^{\log b_\ell/\log(\ell-1)} .
```
The last inequality uses $`1+eu\le(1+e)^u`$ and $`p\ge\ell-1`$. For $`0\le s\le1`$ this first moment also bounds the $`s`$th moment from above. For $`s\ge1`$ a maximizing residue modulo $`b_\ell`$ has probability at least $`1/b_\ell`$, while $`g_\ell(a)^s\le b_\ell^{s-1}g_\ell(a)`$. These bounds give the formula. Positive measure makes the squared first moment exponentially smaller than the second moment.

More precisely, write $`d=\deg Q`$ and let $`\omega`$ count distinct prime factors. For all sufficiently large $`\ell`$ the natural density of maximizing traces lies between $`1/b_\ell`$ and $`d^{\omega(b_\ell)}/b_\ell`$. Its logarithm is $`-\ell\log M(H)/2+o_H(\ell)`$.

The second moment also concentrates at the exact maximizing value. Write $`R_\ell`$ for the number of maximizing residues modulo $`b=b_\ell`$. For fixed $`H`$,
```math
 \Pr_a(g_\ell(a)=1)=1-O_H\!\left(\frac{\log\ell}{\ell}\right),
 \qquad
 \mathbb E_a[g_\ell(a)^2]
   = bR_\ell\left(1+O_H\!\left(\frac{\log\ell}{\ell}\right)\right).
```
To see this, put $`h=\omega(b)`$. The primes dividing $`b`$ lie in two residue classes modulo $`\ell`$, so their ordered reciprocals sum to $`O(\log(2+h)/\ell)`$. Indeed at most two occur in each pair of positions $`j\ell\pm1`$ for $`j\ge1`$. Since $`\log b=O_H(\ell)`$ this sum is $`O_H(\log\ell/\ell)`$. At each such prime the probability of a positive local valuation is at most $`d/p`$, proving the first assertion by a union bound.

For $`p^u\Vert b`$ let $`r_u\ge1`$ count the simultaneous roots modulo $`p^u`$. The exact top valuation contributes $`p^u r_u`$ to the local second moment. Each lower valuation $`j<u`$ contributes at most $`d p^j`$, including $`j=0`$. The ratio of the total lower contribution to the top is at most $`d/(p-1)`$. Multiplying these estimates gives the second formula since $`R_\ell=\prod_{p^u\Vert b}r_u`$. Thus weighting traces by the square of their gcd gives the exact maximum with probability tending to one. Its size still needs a polynomial-independent lower rate.

For general pairs of monic integer polynomials the resultant bound and the combination of local choices by the Chinese remainder theorem are classical. [Frenkel–Pelikán on polynomial-value gcds](https://arxiv.org/abs/1608.07936).

## A finite concentration bound uniform in the degree

There is an estimate using only the measured resultant, with no threshold depending on a discriminant or splitting field. For **every** prime $`\ell\ge5`$ put
```math
 \delta_\ell=\frac{\log n_\ell}{(\ell-2)\log(\ell-1)}
 \le
 \frac{\ell\log M(H)/2+e\log 2-\tfrac12\log|H(1)|}{(\ell-2)\log(\ell-1)} .
```
Then, with uniform averaging over integers modulo $`n_\ell`$,
```math
 \Pr(g_\ell(a)>1)\le\delta_\ell,\qquad
 1\le\frac{\mathbb E[g_\ell(a)^2]}{b_\ell R_\ell}\le \exp(\delta_\ell),
 \qquad
 \frac{\mathbb E[g_\ell(a)^2\,\mathbf{1}_{g_\ell(a)=b_\ell}]}
      {\mathbb E[g_\ell(a)^2]}\ge \exp(-\delta_\ell).
```
For bounded Mahler measure the bound tends to full concentration as soon as $`e/(\ell\log\ell)\to0`$. Taking $`\ell`$ a sufficiently large constant multiple of $`e/\log(2e)`$ already captures a fixed majority, uniformly for large degrees.

To check every prime, first consider $`p\ne\ell`$. The polynomial $`\Psi_\ell`$ is separable modulo $`p`$ since the distinct inverse pairs of primitive roots have distinct traces. Its linear roots require $`p\equiv\pm1\bmod\ell`$. The number $`r_{p,j}`$ of common roots modulo $`p^j`$ is thus nonincreasing for $`j\ge1`$ by lifting $`\Psi_\ell`$, even when $`Q`$ has repeated roots modulo $`p`$. At $`p=\ell`$ one has $`\Psi_\ell(T)\equiv(T-2)^{(\ell-1)/2}\bmod\ell`$ and $`\Psi_\ell(2)=\ell`$. The derivative at $`2`$ vanishes modulo $`\ell`$, so every integer $`a\equiv2\bmod\ell`$ gives $`\Psi_\ell(a)\equiv\ell\bmod\ell^2`$. The ramified prime has at most one root at the first level and none at the second. The maximum is consequently the product of all local maximal powers, also at these exceptional lengths.

For every prime, $`r_{p,1}\le v_p(n_\ell)`$. Indeed the multiplication matrix of $`\Psi_\ell`$ on $`\mathbb Z[T]/Q`$ has determinant of absolute value $`n_\ell`$. Its nullity modulo $`p`$ is the degree of $`\gcd(Q\bmod p,\Psi_\ell\bmod p)`$, at least the number of distinct common linear roots. Smith normal form gives the valuation bound. Thus the sum of $`r_{p,1}\log p`$ over contributing primes is at most $`\log n_\ell`$.

At such a prime the unweighted probability of positive valuation is $`r_{p,1}/p`$. The ratio of lower to maximal contributions to the local second moment is at most $`r_{p,1}/(p-1)`$ by the geometric sum used above. Every contributing prime is at least $`\ell-1`$, including $`p=\ell`$. The union bound and the product of the local second moments now give the displayed estimates. Finally, $`n_\ell^2=\prod_{H(\alpha)=0}|\Phi_\ell(\alpha)|`$ and the same product is $`\prod_{H(\alpha)=0}|\alpha^\ell-1|/|H(1)|`$. Each numerator is at most $`2\max(1,|\alpha|)^\ell`$, giving the finite upper bound on $`\delta_\ell`$. This estimates the proportion of the second moment captured at its maximum. A degree-uniform exponential lower bound for the value captured remains open.

## Computing the scalar gcd directly from the two signed filters

The isolated factor need not be extracted to compute the rate. Given the two signed filters $`U,V`$, reduce each polynomial in $`z`$ modulo $`z^2-Tz+1`$. Write the respective remainders as $`u_0(T)+u_1(T)z`$ and $`v_0(T)+v_1(T)z`$. Compute
```math
 G_\ell(a)=\gcd\big(\Psi_\ell(a),u_0(a),u_1(a),v_0(a),v_1(a)\big).
```
The gcd is positive for large $`\ell`$ since $`\Psi_\ell`$ then has no integer roots. Let $`h`$ be the common multiplicity of the filters at $`z=1`$, the smaller of their two orders of vanishing. For every sufficiently large prime $`\ell`$ and **all** integers $`a`$,
```math
 G_\ell(a)=g_\ell(a)\,\ell^{\mathbf{1}_{h\ge2}\mathbf{1}_{a\equiv2\bmod\ell}}.
```
In particular the part of $`G_\ell(a)`$ prime to $`\ell`$ gives the scalar gcd pointwise. This formula applies when the gcd of the filters has exactly one simple noncyclotomic factor $`H`$, with any cyclotomic padding.

Indeed if $`q\mid\Psi_\ell(a)`$ then $`\zeta_\ell\mapsto z`$ defines a ring homomorphism into the rank-two algebra $`(\mathbb Z/q)[z]/(z^2-az+1)`$. For $`(q,\ell)=1`$ the ideals of the two filters and of $`H`$ coincide in the cyclotomic ring after reduction modulo $`q`$ for all sufficiently large prime lengths, by the [primitive cycle calculation](reflection-sections-of-cyclic-signed-coloring-tensors.md#removing-the-other-factors-on-prime-cycles). Consequently both filter values vanish in the target exactly when $`z^eQ(a)=0`$ there. The basis $`1,z`$ is free and $`z`$ is invertible, giving equivalence to $`q\mid Q(a)`$. At the remaining prime, $`\Psi_\ell(a)`$ is divisible by $`\ell`$ only to the first power and only at $`a=2\bmod\ell`$. The target there has defining polynomial $`(z-1)^2`$, so the two filters vanish exactly when both values and both first derivatives vanish at one modulo $`\ell`$. For all sufficiently large $`\ell`$ this is exactly $`h\ge2`$. Also $`\ell\nmid Q(2)`$ for these lengths, completing the formula. Thus taking the second moment of the directly computed prime-to-length gcd yields the rate without any factorization of the input polynomials.

## Concentration for typical prime cycles near the square root of the degree

For bounded $`1<M(H)\le B<2`$ let $`d=\deg H`$. Fix $`\varepsilon>0`$ and $`1/2\le\alpha\le1`$. With $`d^\alpha(\log d)^{1+\varepsilon}\le X\le d^2`$, all but a fraction tending to zero of primes $`\ell\in[X,2X]`$ satisfy
```math
 \frac{\mathbb E[g_\ell(a)^2\,\mathbf{1}_{g_\ell(a)=b_\ell}]}
      {\mathbb E[g_\ell(a)^2]}
       \ \ge\ \exp\big(-1/(8\alpha)-o(1)\big).
```
The error is uniform for these polynomials as $`d\to\infty`$. At the square-root scale this guarantees at least $`\exp(-1/4)-o(1)`$ of the mass at the exact maximum. The assertion also covers a cycle with $`b_\ell=1`$, for which the share is one.

Take a nonzero signed multiple $`U`$ of $`H`$ of degree $`D=O_B(d\log(2d))`$ using the [binary collision bound](isolating-a-prescribed-mahler-factor-at-bounded-height-and-degree.md#initial-signed-multiple-and-conditional-collisions). At most $`D/(X-1)`$ primes in the interval have $`\Phi_\ell\mid U`$ by degree counting, a fraction $`O_B(d\log(2d)\log X/X^2)=o(1)`$. For any other prime, taking resultants of the integer factorization gives
```math
 n_\ell^2\le|\mathop{\mathrm{Res}}(U,\Phi_\ell)|\le
 \left(\frac{1}{\ell-1}\sum_{j=1}^{\ell-1}
 |U(\zeta_\ell^j)|^2\right)^{(\ell-1)/2}.
```
To bound the mean in parentheses simultaneously, use that the distinct fractions $`j/\ell`$ over this entire prime interval are separated by at least $`1/(4X^2)`$ on the circle. Put $`F(t)=U(\exp(2\pi i t))`$. On each disjoint arc of length $`1/(4X^2)`$ around a sample point, its squared value there is bounded by the arc mean of $`|F|^2`$ plus the integral of $`|(|F|^2)'|`$ over that arc. Summing gives at most $`(4X^2+4\pi D)\|F\|_2^2`$ over all samples by Cauchy–Schwarz and Parseval. The signed coefficients give $`\|F\|_2^2\le D+1`$. Dividing by the prime count and by $`X-1`$, the average of the individual means is $`O((1+D/X^2)(D+1)\log X)`$. Outside a further fraction $`O(1/\log X)`$ those means are at most $`O((D+1)\log^2 X)`$.

For odd $`\ell\ge5`$ each scalar prime distinct from $`\ell`$ is at least $`2\ell-1`$ because the multiplier in $`j\ell\pm1`$ is even. The ramified prime contributes at most $`1/(\ell-1)`$ to the sum bounding the logarithm of the second-moment ratio. Hence that logarithm is at most
```math
 \frac1{\ell-1}+\frac{\log n_\ell}{(2\ell-2)\log(2\ell-1)}
 \ \le\ \frac{\log(D+1)+2\log\log X+O(1)}{8\log(2\ell-1)}
       +\frac1{\ell-1}.
```
This proves the claimed proportion without using the number-field gcd theorem at these finite lengths. That theorem enters the separate assertion that the maximizing moduli themselves grow at the Mahler rate for each fixed input.

In fact the share tends to **one** on a proportion tending to one of these prime lengths. For each fixed $`\eta>0`$, the fraction of primes in this window for which either inequality
```math
 \Pr(g_\ell(a)=1)\ge1-\eta,\qquad
 \frac{\mathbb E[g_\ell(a)^2\,\mathbf{1}_{g_\ell(a)=b_\ell}]}
      {\mathbb E[g_\ell(a)^2]}\ge1-\eta
```
fails tends to zero uniformly in $`H`$, already for $`X\ge\sqrt d(\log d)^{1+\varepsilon}`$ in the stated range.

For each fixed integer $`K`$, all but a vanishing fraction of prime lengths in $`[X,2X]`$ have no prime of the form $`j\ell\pm1`$ for $`1\le j\le K`$. Indeed for each fixed $`j`$ and sign, test divisibility of $`j\ell\pm1`$ at all odd primes $`r\le Y`$ not dividing $`j`$. For fixed $`Y`$ the prime number theorem in arithmetic progressions gives equidistribution of $`\ell`$ in the reduced residue classes modulo their product. Exactly one of the $`r-1`$ classes at each $`r`$ is excluded. The upper density is at most the product of $`1-1/(r-1)`$ over these primes. This tends to zero as $`Y\to\infty`$ by divergence of the sum of prime reciprocals. Take the finite union over $`j`$ and signs.

On the remaining lengths all nonramified scalar primes are at least $`K\ell-1`$. The sampling estimate gave $`\log n_\ell=O(\ell\log\ell)`$ off a further set of vanishing relative size, with an absolute asymptotic constant in this range. The sum of $`r_{p,1}/(p-1)`$ is now $`O(1/K)+O(1/\ell)`$ by the resultant valuation bound. Choose $`K`$ sufficiently large in terms of $`\eta`$, then let $`X`$ grow. This proves both assertions. A nontrivial scalar modulus on these particular lengths would require an additional lower estimate.

At powers of two, every sufficiently large cycle has a nonzero scalar recurrence at a coefficient-uniform threshold polynomial in the degree. There are also Salem families with only zero words through a cycle length linear in the degree and exponentially many words at the next doubling. [Dyadic nonvanishing theorem and sharp first returns for a Coxeter family](scalar-colorings-at-power-of-two-lengths.md).

On cycles supported on two and three, the product of the orders contributed by unramified primes of trace degree above two, over every pair of exponents in the stated range, divides one integer fixed by the reduced polynomial. [Bounds for restricting the trace degree](trace-degrees-on-cycles-supported-on-two-and-three.md). Shorter composite periods with scalar words can be selected by varying a prime. [Prime-times-dyadic detection](scalar-colorings-at-prime-times-dyadic-lengths.md).
