# Full scalar trace growth on degree-uniform period windows

Let $`H=X^{d/2}Q(X+X^{-1})`$ be monic, reciprocal and irreducible over the integers, with $`m=\log M(H)>0`$. Put $`S_n=|\mathop{\mathrm{Res}}(H,\Phi_n)|`$ and let $`\Psi_n`$ be the minimal polynomial of the primitive trace $`\zeta_n+\zeta_n^{-1}`$ for $`n>2`$. We prove a degree-uniform version of the [single-trace growth theorem at prime periods](one-modular-trace-captures-the-reflected-coloring-rate.md) on whole windows of integers.

For any zero $`\alpha`$ of $`H`$, call a period $`n`$ degree-preserving if $`[\mathbb Q(\alpha^n):\mathbb Q]=d`$. The scalar modulus $`b_n`$ below uses only primes $`q\nmid n`$ and genuine degree-one embeddings of $`\mathbb Q(\alpha+\alpha^{-1})`$. One integer $`a_n`$ satisfies $`b_n\mid\gcd(Q(a_n),\Psi_n(a_n))`$. It gives $`b_n-1`$ nonzero words of exact period $`n`$ in each of the symmetric and antisymmetric reflection sections. [Recurrence and exact period](a-superpolynomial-scalar-alphabet-at-a-near-linear-period.md).

* Whenever $`N\to\infty`$ and $`N/d^2\to\infty`$, all but $`o(N)`$ integers in $`[N,2N)`$ satisfy the following implication, uniformly in the input:
```math
  [\mathbb Q(\alpha^n):\mathbb Q]=d
  \quad\Longrightarrow\quad
  2\log b_n=(1+o(1))\varphi(n)m,\qquad
  \log S_n=(1+o(1))\varphi(n)m .
```
* On prime periods alone, for every input, the same conclusion holds outside a proportion tending to zero of the primes in that interval whenever $`N/(d^2\log^2(2N))\to\infty`$.
* For a fixed $`H`$, the ratio $`2\log b_n/\log S_n`$ tends to one in natural density exactly when every power preserves the degree. There are irreducible polynomials of exactly Lehmer's measure on which a single trace loses an arbitrarily large factor on a set of periods of density arbitrarily close to one.

The asymptotic assertions mean that the exceptional proportion for each fixed positive tolerance tends to zero. They also imply the displayed formulation with a tolerance tending to zero by diagonal selection. The main term still contains $`m`$. The whole infimum can be tested on degree-preserving representatives with the same measure. [Torsion-packet reduction](exact-mahler-measures-under-repeated-dyadic-substitution.md).

## The local maximum and its competitors

Fix a valuation above each rational prime $`q`$ on a splitting field containing all the roots under consideration, normalized by $`v(q)=1`$. Write $`\theta_i=\alpha_i+\alpha_i^{-1}`$ for the $`d/2`$ distinct inverse pairs. Suppose $`q\nmid n`$. Set $`w_i=v(\Psi_n(\theta_i))\ge0`$. A positive $`w_i`$ means that there is a unique primitive $`n`$th root $`z_i`$ reducing to the chosen lift $`\alpha_i`$ of the pair. All roots of unity of order prime to $`q`$ have distinct reductions. Thus
```math
 w_i=v(\alpha_i-z_i)=v(\theta_i-z_i-z_i^{-1}),\qquad
 \tfrac12 v_q(S_n)=\sum_i w_i .
```
The equality of the two distances uses $`1-(\alpha_i z_i)^{-1}`$ a unit, since the reduction of $`z_i`$ has order $`n>2`$. At any fixed $`q`$ an index $`i`$ participates at most once among the periods prime to that $`q`$.

Let $`u_q`$ be the largest positive $`w_i`$ among labels with $`\theta_i\in\mathbb Q_q`$, or zero if there is none. Such a label sees $`q\equiv\pm1\bmod n`$ because its reduced trace is rational, so its primitive trace $`z_i+z_i^{-1}`$ also lies in $`\mathbb Z_q`$. The valuation $`u_q`$ is an integer. Put $`b_n=\prod_{q\nmid n}q^{u_q}`$. At each of these primes use the residue of a maximizing primitive trace modulo $`q^{u_q}`$, then combine by the Chinese remainder theorem. Every prime in $`b_n`$ is odd for $`n>3`$.

If a largest weight has a rational trace label, the sum of all the other weights is at most the sum of the pairwise minima. If no largest weight has a rational trace label, the local Galois group moves its label to a distinct label of the same weight. This holds also at primes of ramification of the input. In either case
```math
     0\le\sum_i w_i-u_q\le2\sum_{i\lt j}\min(w_i,w_j).
```

Put $`K=\lceil\sqrt{2N}\rceil`$. Given two positive weights at $`n\in[N,2N)`$ with $`N`$ large, the $`(K+1)^2`$ values of $`z_i^u z_j^v`$ for $`0\le u,v\le K`$ lie in a cyclic group of order $`n`$. A collision gives $`z_i^a=z_j^{\pm b}`$ with $`1\le a,b\le K`$. Neither exponent can be zero because $`n>K`$. After taking the corresponding inverse lift if necessary,
```math
       v(\alpha_i^a-\alpha_j^b)\ge\min(w_i,w_j).
```
Positive and negative exponents cause no valuation loss because all roots are units. At a fixed $`q`$ any ordered pair of root indices charged this way determines only one period. The aggregate charge to a nonzero factor with fixed root indices and exponents is therefore at most its valuation, even after pooling the entire period window.

## Integer resultants for small exponents

Let $`k_a=d/[\mathbb Q(\alpha^a):\mathbb Q]`$. The multiset of the $`a`$th powers of all roots has constant multiplicity $`k_a`$. For $`a\ne b`$ the two multisets have no common value because the respective absolute logarithmic heights are $`am/d`$ and $`bm/d`$. Their full cross product $`C_{a,b}=\left|\prod_{i,j}(\alpha_i^a-\alpha_j^b)\right|`$ is a positive integer, where here both indices run over all $`d`$ roots. For $`a=b`$ define $`C_{a,a}`$ by omitting precisely the zero differences in this product. We have
```math
 \log C_{a,b}\ll d(k_a+k_b)\log(2d)+d(a+b)m .
```

For distinct powers form the confluent Vandermonde on the two multisets, with rows indexed by a distinct value $`z`$ and derivative orders $`0\le r<k_a`$ or $`0\le r<k_b`$. The entries are $`\binom{j}{r}z^{j-r}`$ for $`r\le j<2d`$, and zero for $`j<r`$. The determinant is the cross product times the two within-group Vandermonde products. Their absolute values are positive integral discriminants raised to $`k_a^2/2`$ and $`k_b^2/2`$, respectively, hence at least one. The row norm is at most $`(2d)^{r+1/2}\max(1,|z|)^{2d-1}`$. Summing its logarithm yields the claimed bound by Hadamard's inequality. For equal powers use the same determinant on just the one multiset of size $`d`$ and square its absolute value to obtain $`C_{a,a}`$.

The multiplicities have a useful sum bound. The number $`k_a`$ counts conjugates equal to $`\alpha`$ times a root of unity of order dividing $`a`$. The distinct torsion ratios for this one root form a set of size at most $`d`$. For orders $`j\le\sqrt d`$ use $`\varphi(j)/j\le1`$, and for larger orders use $`1/j<1/\sqrt d`$. Hence
```math
      \sum_{a\le K} k_a\le K\sum_{\xi}\frac1{\mathop{\mathrm{ord}}(\xi)}
      \le2K\sqrt d,\qquad
      \sum_{a,b\le K}\log C_{a,b}
         \ll d^{3/2}N\log(2d)+dmN^{3/2}.
```

## Genuine torsion coincidences and primes of the period

The only possible zero factor in the local charge has $`a=b`$ and $`\alpha_j=\xi\alpha_i`$ after orientation, where $`\xi\ne1`$ is torsion. At a degree-preserving period $`n`$ its order $`L`$ does not divide $`n`$. If both labels contribute at $`q\nmid n`$, the prime-to-$`q`$ part $`\xi_0`$ of $`\xi`$ must equal $`z_j/z_i`$, because their reductions agree. The $`q`$-primary part $`\xi/\xi_0`$ is nontrivial, and
```math
    \min(w_i,w_j)\le v(1-\xi/\xi_0)=1/\varphi(q^{v_q(L)}).
```
Indeed, dividing the two approximations to the primitive roots gives $`v(\xi-z_j/z_i)\ge\min(w_i,w_j)`$. For a fixed pair the sum of these charges weighted by $`\log q`$ is at most $`\log L`$ over the entire window. The field generated by the two distinct roots has degree at most $`d(d-1)`$, so $`\varphi(L)\le d(d-1)`$. The elementary bound $`\varphi(L)\ge\sqrt{L/2}`$ yields $`\log L\ll\log(2d)`$. Altogether the zero factors cost $`O(d^2\log(2d))`$. At a prime period larger than $`d(d-1)+1`$ the degree is automatically preserved, as a collision would give a ratio of that prime order.

Now suppose $`q\mid n`$. Write $`n=rq^k`$ with $`q\nmid r`$. If a root contributes to the primitive $`n`$th norm, its reduction has order $`r`$. At fixed $`q`$ and fixed root this specifies at most one such $`n`$ in $`[N,2N)`$. Discard all contributing periods for $`q\le d+1`$, at most $`d\pi(d+1)`$ periods. For $`q>d+1`$, let $`z_r`$ be the unique lift of the reduction to an $`r`$th root of unity. The extension generated by $`z_r`$ is unramified, so the compositum with the field of a root $`\alpha_i`$ has ramification index at most $`d`$. Hence $`v(\alpha_i-z_r)\ge1/d`$, whereas for primitive $`q^k`$th roots $`\eta`$ we have
```math
      v(\eta-1)=1/\varphi(q^k)<1/d .
```
Exactly the $`\varphi(q^k)`$ values $`z_r\eta`$ can contribute to that root, each with valuation $`1/\varphi(q^k)`$. The total ramified part of $`\log S_n`$ after discarding the indicated periods is at most $`d\log n`$. For prime periods above $`d+1`$ there is no discarded length at this step.

Let $`\mathcal P`$ be any set of degree-preserving periods in the window avoiding the discarded small-prime contributions. Summing the local bounds gives the finite estimate
```math
 \sum_{n\in\mathcal P}\bigl(\log S_n-2\log b_n\bigr)
 \ll d^{3/2}N\log(2d)+dmN^{3/2}+d^2\log(2d)
                                  +|\mathcal P|d\log(2N).
```
This uses only norm inequalities for integer polynomials and the orders of roots of unity. In particular, its implied constant is independent of all coefficients.

## Estimating the primitive norm in the window

Fold each root outside the unit disk to its inverse. Mark any order in $`[N,2N)`$ at which a folded root comes within $`1/(20N^2)`$ of a primitive root of that order. Distinct reduced fractions of denominators less than $`2N`$ give unit-circle points separated by at least $`1/N^2`$, so at most $`d`$ orders are marked. For each unmarked order and folded root $`w`$, Stewart's lower bound is
```math
       \log|\Phi_n(w)|\ge -C\,2^{\omega(n)}\log(2N),
```
where $`\omega(n)`$ counts distinct prime factors. For the upper bound apply the maximum-modulus principle on the circle $`|z|=1+1/n`$. For $`j\mid n`$, the modulus $`|z^j-1|`$ lies between $`1/n`$ and $`4`$. Möbius inversion thus gives the matching upper bound throughout the unit disk, including at marked periods. Folding contributes exactly $`\varphi(n)m`$ to the sum of logarithms. [Stewart, Lemma 2.3](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/exceptional_units-5_0.pdf).

The elementary divisor average $`\sum_{n\le2N}2^{\omega(n)}\ll N\log(2N)`$ now bounds the mean archimedean error outside the marked orders by $`O(d\log^2(2N))`$. The mean of $`n/\varphi(n)`$ is bounded, by expanding over squarefree divisors and using convergence of $`\prod_p(1+1/(p(p-1)))`$. Therefore the proportion with $`\varphi(n)<\gamma N`$ is $`O(\gamma)`$ for any fixed $`\gamma>0`$.

For all integers in the window, the finite local estimate divided by $`N^2m`$ has leading terms
```math
       O\!\left(\frac{d^{3/2}\log(2d)}{Nm}
                      +\frac d{\sqrt N}+\frac{d\log(2N)}{Nm}\right).
```
They vanish if $`N/d^2\to\infty`$, as does $`d\log^2(2N)/(Nm)`$. Here and for prime periods we use only the weak consequence $`1/m\ll\log^3(2d)`$ of Dobrowolski's lower bound, to control errors without a factor of $`m`$. The proportion of discarded or marked periods also tends to zero. Markov's inequality gives the result first on $`\varphi(n)\ge\gamma N`$, then on the whole window by letting $`\gamma`$ decrease. If $`d`$ is bounded the same conclusions follow from the displayed bounds directly. [Dobrowolski's theorem](https://doi.org/10.4064/aa-34-4-391-401).

For the prime subwindow there are $`\asymp N/\log N`$ choices, all degree-preserving for the claimed range. Divide the same pooled bound by $`N^2m/\log N`$. In particular its second term becomes $`O(d\log N/\sqrt N)`$, which explains the stated logarithmic factor on prime windows. The at most $`d`$ marked primes are negligible and $`\varphi(n)=n-1`$ there.

## The obstruction from torsion packets

Fix $`H`$ and let $`T`$ be the least common multiple of the orders of the root-of-unity ratios between its conjugates, with $`T=1`$ if there are none. Let $`k=d/[\mathbb Q(\alpha^T):\mathbb Q]`$. Every root is in a packet of size $`k`$ consisting of the conjugates with the same $`T`$th power. Consider any $`n>2T`$ divisible by $`T\mathop{\mathrm{rad}}(T)`$. Multiplying a primitive $`n`$th root by any $`T`$th root of unity preserves its order. In exponent coordinates modulo $`n`$, the change is a multiple of $`n/T`$, divisible by every prime factor of $`n`$.

At a scalar prime realizing $`u_q>0`$, the closest primitive root to a maximizing conjugate has $`k`$ distinct translates from its packet, each at the same valuation from the corresponding conjugate. These translates represent distinct inverse pairs. Indeed any two would otherwise give an $`n`$th primitive root whose square has order dividing $`T`$, impossible for $`n>2T`$. Thus
```math
                    2k\log b_n\le \log S_n .
```
For $`k>1`$ these periods have positive natural density. At sufficiently large $`n`$, Stewart's primitive norm theorem gives $`\log S_n>0`$ for the fixed input. Conversely $`k=1`$ makes every period degree-preserving, so the integer-window estimate implies density-one recovery. This proves the equivalence. It holds also for the actual maximum $`b_n^*=\max_a\gcd(Q(a),\Psi_n(a))`$. This maximum divides $`S_n^{1/2}`$ and is at least $`b_n`$. For fixed $`H`$, every sufficiently large $`n`$ has $`b_n^*\le n^d b_n`$. Indeed a scalar prime $`q\nmid n`$ satisfies $`q\equiv\pm1\bmod n`$ and thus eventually avoids $`\mathop{\mathrm{disc}}Q`$. Every contributing root is then simple and its scalar precision is exactly the valuation at its unique lifted trace. For $`q\mid n`$ the ramified estimate applies whenever $`\varphi(q^k)>d`$. The exceptions have $`q\le d+1`$, bounded $`k`$, and their prime-to-$`q`$ part is one of finitely many reduction orders of the fixed roots. Thus the ramified part eventually costs at most $`d\log n`$, negligible next to $`\varphi(n)m`$ for fixed $`H`$. [Primitive norm asymptotic, Stewart's Theorem 1.1](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/exceptional_units-5_0.pdf).

There is a stronger obstruction even at the smallest known positive Mahler measure. Take Lehmer's irreducible polynomial $`L`$ and one of its roots $`\lambda`$. All but finitely many rational primes $`p`$ leave $`\lambda`$ a non-$`p`$th power in $`\mathbb Q(\lambda)`$: the image of this nontorsion element in the free unit group modulo roots of unity has finite content. For any squarefree product $`s`$ of these odd primes, $`H=L(X^s)`$ is irreducible. In fact let $`\beta^s=\lambda`$ and $`t=[\mathbb Q(\lambda,\beta):\mathbb Q(\lambda)]\le s`$. Taking the relative norm shows $`\lambda^t`$ to be an $`s`$th power in the field. For every $`p\mid s`$, if $`p\nmid t`$, Bézout's identity would make $`\lambda`$ a $`p`$th power. Thus $`s\mid t`$ and $`t=s`$. Substitution preserves the Mahler measure.

Put $`g=\gcd(n,s)`$ and $`c=\varphi(n)/\varphi(n/g)`$. Raising primitive $`n`$th roots to the $`s`$th power maps onto the primitive $`(n/g)`$th roots with fibers of size $`c`$, by surjectivity of reduction on unit residue classes. Consequently $`S_n(H)=S_{n/g}(L)^c`$. For $`n>2s`$, a maximizing scalar $`q`$ sees $`c`$ primitive translates of its nearby root, all at the same valuation from a root of $`H`$. Indeed the translate ratios lie in $`\mu_g`$ and $`H`$ is invariant under all these rotations. They are distinct even after grouping into inverse pairs because $`n/g>2`$. Therefore
```math
                        2c\log b_n\le\log S_n(H).
```
Given any $`R>1`$ and $`\delta>0`$, choose the primes of $`s`$ above $`R+1`$ with $`\prod_{p\mid s}(1-1/p)<\delta`$. Every period divisible by one of them has $`c\ge p-1>R`$. On a set of natural density greater than $`1-\delta`$, one genuine scalar trace therefore captures less than a fraction $`1/R`$ of the primitive logarithm per reflection section.

For the concrete square substitution $`H=L(X^2)`$, Lehmer's polynomial has the simple root $`17\bmod23`$ with derivative $`3\bmod23`$, and $`17`$ is a quadratic nonresidue there. Hensel lifting embeds $`\mathbb Q(\lambda)`$ in $`\mathbb Q_{23}`$ with nonsquare image of $`\lambda`$, so $`L(X^2)`$ is irreducible. On every multiple of four above four the local loss is at least a factor of two. At period $`28`$ the full norm is $`13^4`$, and $`13\not\equiv\pm1\bmod28`$ leaves no scalar prime at all. [Exact checks of relations, period norms and powering fibers](verify_uniform_scalar_trace_windows.gp).
