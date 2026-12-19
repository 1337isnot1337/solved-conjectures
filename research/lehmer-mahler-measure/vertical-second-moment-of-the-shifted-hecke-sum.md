# The vertical second moment of the shifted Hecke sum

The Salem collar criterion HA10 singles out a shifted sum of length $n=D^{3/4+o(1)}$ over one trace field. On its actual arithmetic arguments, the root mean square over weight-two Hilbert newforms of growing prime level is between $\sqrt n$ and $C_B^d\sqrt n$. For the same fixed arguments, genuine newforms at arbitrarily large prime levels come arbitrarily close to the largest positive value allowed by temperedness. For the totally definite quaternion algebra, the same second-moment matrix already holds exactly at every coprime full principal prime level of norm exceeding $2^d$ times the largest norm ideal tested. This gives an effective estimate on the entire cuspidal spectrum with its level multiplicities. The comparison with the single eigensystem at maximal order remains open. [The principal witness and its shifted sum HA9–HA10](hecke-amplification-on-large-collar-pairs.md#a-shifted-hecke-sum-forced-by-any-principal-witness).

## Distinct squareclasses in the Salem box

Let $F$ be the totally real trace field of a Salem number $\lambda\le B$, of degree $d=[F:\mathbb Q]\ge2$ and discriminant $D$. Put $\delta=(\lambda-\lambda^{-1})^2$. For $H\ge4$, take precisely the integral $k$ for which $w=1+2\delta k$ has primary coordinate in $[H/2,H]$ and every other coordinate has absolute value at most $1/2$. Denote this set by $\mathcal B_H$ and set $\nu_k=k(1+\delta k)$. Both factors are totally positive, and their principal ideals are coprime. Write $\mathfrak m_k=(\nu_k)$. In the range $C_0^dD\le H\le D^{K}$, with $K>1$ fixed and $C_0$ sufficiently large, $n=|\mathcal B_H|$ lies between $C_B^{-d} H/\sqrt D$ and $C_B^d H/\sqrt D$, and $N\mathfrak m_k\le C_B^d H^2$. [The translated box and its norm bounds](realized-rank-one-perpendiculars.md). [The lattice point upper estimate GI1](gaussian-interpolation-for-short-perpendiculars.md#primal-and-dual-estimates).

The map from this box to $F^\times/F^{\times2}$ sending $k$ to $\nu_k$ is injective. Indeed $w^2-1=4\delta\nu_k$ is negative at every compact embedding. The quadratic field $L=F(\sqrt{\delta\nu_k})$ is split at the primary place, complex at all the others. Choose
```math
 u_k=w+\sqrt{w^2-1}=1+2\delta k+2\sqrt{\delta\nu_k}
```
with positive square root at a real extension of the primary place. This is a relative norm-one unit in $1+2O_L$. If the fields from two box points coincide, use the same real extension for both choices. For unequal points, the quotient $v$ of the larger unit by the smaller has primary value strictly between one and three. Indeed $w+\sqrt{w^2-1}\le 2H$ and at $w\ge H/2\ge2$ it is at least $(1+\sqrt3/2)H/2$. Yet
```math
 0\ne v-v^{-1}=(v-1)(v+1)/v\in4O_L,\qquad
 4^{2d}\le |N_{L/\mathbb Q}(v-v^{-1})|
          \le (v_0-v_0^{-1})^2 2^{2d-2}.                                 \tag{VS1}
```
The other real value is reciprocal and all the complex values of $v$ have modulus one. This forces $v_0-v_0^{-1}\ge2^{d+1}$, a contradiction. Thus even the fields are distinct. For any given principal ideal in this list its generators differ by totally positive units, so at most $|O_F^\times/O_F^{\times2}|=2^d$ of the box points can yield that ideal. This last deduction allows arbitrary ideal class groups.

## The second moment on prime-level newforms

Fix the field and box for the moment. Use parallel weight two, trivial central character, and prime level $\mathfrak l$ away from all $\mathfrak m_k$. Average uniformly over normalized Hilbert newforms of that exact level, counting each complex eigenform. Write $\lambda_\pi(\mathfrak m)$ for its unitarily normalized Hecke coefficient on integral ideals coprime to the level. We use the genuine shifted statistic
```math
 S_\pi(b)=\sum_{k\in\mathcal B_H} b_k
        \lambda_\pi((k))\lambda_\pi((1+\delta k))
      =\sum_{k\in\mathcal B_H} b_k\lambda_\pi(\mathfrak m_k),              \tag{VS2}
```
where the last equality is coprime multiplicativity. The coefficients here are functions of ideals. HA9 at maximal order uses exact determinant operators, which can distinguish generators of the same ideal.

For any finite set of tested primes, Binder's newform Plancherel equidistribution with fixed central character gives the limiting joint distribution at those primes as $N\mathfrak l\to\infty$. Take the spherical projector at every tested place and divide by its total limiting mass. With a maximal compact of volume one, this gives the product of the spherical probability measures. The tests below are spherical Hecke polynomials or indicators of intervals whose boundaries have measure zero. [Binder, *Fields of rationality of cusp forms*, Corollary 9.0.5](https://arxiv.org/pdf/1502.00976#page=29).

Write $\mathbb E_\infty$ for this limit. For arbitrary tested ideals the exact Gram entry is
```math
 \mathbb E_\infty[\lambda_\pi(\mathfrak m)\overline{\lambda_\pi(\mathfrak n)}]
 = \mathbf1_{\mathfrak m/\mathfrak n\ \text{is an ideal square}}\,
   \frac{\sigma_1(\gcd(\mathfrak m,\mathfrak n))}
        {\sqrt{N\mathfrak m\,N\mathfrak n}}.                              \tag{VS3}
```
Here $\sigma_1$ sums absolute norms of ideal divisors. To see the local factor, fix a vertex on the $(q+1)$-regular tree at a prime of norm $q$. The transform for exponent $e$ acts on the root mass by $q^{-e/2}$ times the indicators of the spheres of radii $e,e-2,\ldots$. This follows from the adjacency recursion, including the inner sphere of radius zero when $e$ is even. By spherical Plancherel the inner product for two exponents is zero in opposite parity. In equal parity the intersection has $1+q+\cdots+q^{\min(e,f)}$ vertices. Multiplication over primes gives (VS3). In particular the mean of one coefficient is $(N\mathfrak m)^{-1/2}$ when the ideal is square and zero otherwise. [The tree recursion in BP2](brandt-projectors-in-the-principal-period-adjoint.md#the-algebra-of-all-fractional-norm-rows).

There is a two-sided estimate even for signed or complex coefficients. Group them by equal ideals as $c_{\mathfrak m}=\sum_{k:\mathfrak m_k=\mathfrak m}b_k$. More generally allow arbitrary $c$ supported on integral ideals of norm at most $T\le D^{K'}$, for fixed $K'$. The orthogonal sphere coordinates give
```math
 \mathbb E_\infty\left|\sum_{\mathfrak m}c_{\mathfrak m}
                            \lambda_\pi(\mathfrak m)\right|^2
 = \sum_{\mathfrak r}\prod_{\mathfrak p\mid\mathfrak r}
         (1+1/N\mathfrak p)
    \left|\sum_{\mathfrak a}
              \frac{c_{\mathfrak r\mathfrak a^2}}{N\mathfrak a}\right|^2. \tag{VS4}
```
Indeed the sphere of radius $i>0$ scaled by $q^{-i/2}$ has squared norm $1+1/q$, and the root mass has norm one. The coefficient of this normalized sphere in exponent $i+2j$ is $q^{-j}$. The transform on the right of (VS4) is invertible on the full finite vector of ideals of norm at most $T$, padding missing coefficients by zero. Its inverse is the same sum with the factor $\mu_F(\mathfrak a)$ in the numerator, by ideal Möbius inversion.

For each of the two matrices the absolute column sum is at most $\tau_F(\mathfrak m)$ and the absolute row sum is at most $\sum_{N\mathfrak a\le\sqrt T}1/N\mathfrak a$. The divisor estimate of SM3 bounds the former by $C_{B,K'}^d$. Taking $\epsilon=1/\log d$ for large $d$, the latter is at most $T^{\epsilon/2}\zeta_F(1+\epsilon)\le C_{B,K'}^d$ by the same Salem-field estimates, including $\log D=O_B(d\log(2d))$. The diagonal product in (VS4) lies between one and $\tau_F(\mathfrak r)$. Schur's test, applied also to the inverse, thus gives
```math
 C_{B,K'}^{-d}\sum_{\mathfrak m}|c_{\mathfrak m}|^2
 \le\mathbb E_\infty\left|\sum_{\mathfrak m}c_{\mathfrak m}
                                     \lambda_\pi(\mathfrak m)\right|^2
 \le C_{B,K'}^d\sum_{\mathfrak m}|c_{\mathfrak m}|^2.                     \tag{VS5}
```
In particular the limiting moment in (VS2) vanishes precisely when every grouped coefficient vanishes. For the upper bound (VS1) gives $\sum |c_{\mathfrak m}|^2\le2^d\sum|b_k|^2$. For real nonnegative weights every entry in (VS3) is nonnegative and its diagonal is at least one, so the lower bound improves to $\sum b_k^2$. [Divisor counts and the moving Euler product](second-moment-of-realized-rank-one-returns.md#a-genus-mean-with-an-exponential-constant-at-polynomial-discriminant-size).

## Size and frequency of exceptional correlations

For the unweighted box, (VS5) gives $n\le\mathbb E_\infty|S_\pi(1)|^2\le C_{B,K}^d n$. If $D^{1/d}\to\infty$ and $H=D^{5/4+o_B(1)}$, then $n=D^{3/4+o_B(1)}$. For each fixed $\eta\ge0$ the upper limiting fraction at a given field and box satisfies
```math
 \limsup_{N\mathfrak l\to\infty}
    \Pr_{\mathfrak l}\bigl(|S_\pi(1)|\ge n^{2/3-\eta}\bigr)
 \le C_{B,K}^d n^{-1/3+2\eta}.                                          \tag{VS6}
```
This is Markov's inequality applied to (VS5). A threshold $n^{2/3-o_B(1)}$ therefore selects at most $D^{-1/4+o_B(1)}$ of the newforms in this limiting sense. For the smooth HA9 cutoff replace $n$ in the threshold by $\sum b_k$ and use $\sum b_k^2\le\sum b_k$.

For every fixed field and finite box the exceptional correlations can nevertheless reach the full positive endpoint in the limit. At each tested prime write the tempered parameter as $e^{i\theta}$. The exponent-$`e`$ polynomial is $\sin((e+1)\theta)/\sin\theta$, with limit $e+1$ as $\theta\to0$. Every sufficiently small open interval of positive angles has strictly positive spherical Plancherel measure. There are only finitely many local degrees and primes in the box. For any $0<\varepsilon<1$ we can thus impose a simultaneous open condition of positive product measure on which
```math
 \lambda_\pi(\mathfrak m_k)>(1-\varepsilon)\tau_F(\mathfrak m_k)
       \quad\text{for every }k\in\mathcal B_H .                            \tag{VS7}
```
Binder's theorem gives a positive limiting fraction of newforms satisfying this inequality, with the field, box and $\varepsilon$ fixed. Consequently for nonnegative weights the upper endpoint of the limiting distribution of $S_\pi(b)$ is exactly $\sum b_k\tau_F(\mathfrak m_k)$, since each tempered local polynomial has absolute value at most $e+1$. In particular genuine cusp forms attain at least $(1-\varepsilon)\sum b_k$ at arbitrarily large prime levels. The size of the required levels and the positive fraction in this construction may depend on every prime in the box.

The same arguments that give square-root cancellation on average therefore give explicit local conditions under which a bound sublinear in the box length fails across all auxiliary levels. The Salem witness requires control of an exceptional eigensystem at a specified maximal order. Passing from the newform average or an all-level individual bound to that distinguished spectrum would require further information. The Hilbert shifted-convolution expansion of Blomer and Harcos treats a fixed base field and allows the constants to depend on its data. [Blomer and Harcos, *Twisted L-functions over number fields and Hilbert's eleventh problem*](https://arxiv.org/abs/0904.2429).

## An exact trace at finite principal congruence level

For even $d$ take the totally definite quaternion algebra $B_F$ split at every finite place and put $G=B_F^\times/F^\times$. Let $K$ be its projective maximal compact at the finite adeles. At an odd prime ideal $\mathfrak l$ of norm $Q$ replace the local maximal compact by its kernel of reduction into $\mathrm{PGL}_2(\mathbb F_Q)$, giving $K(\mathfrak l)$. On the finite set
```math
 Y(\mathfrak l)=G(F)\backslash G(\mathbb A_f)/K(\mathfrak l)
```
use the ordinary trace divided by $|Y(\mathfrak l)|$. Let $T_{\mathfrak m}$ be the normalized spherical Hecke operator, with local factors the unions of spheres used in (VS3), at ideals coprime to $\mathfrak l$. Then
```math
 Q^2>4^d N\mathfrak m\,N\mathfrak n
 \quad\Longrightarrow\quad
 \frac{\mathrm{tr}(T_{\mathfrak m}T_{\mathfrak n}^*)}{|Y(\mathfrak l)|}
 =\mathbb E_\infty[\lambda_\pi(\mathfrak m)\overline{\lambda_\pi(\mathfrak n)}].
                                                                            \tag{VS8}
```
In particular every Gram entry agrees simultaneously as soon as $Q>2^dT$ when the tested ideals have norm at most $T$.

To prove this, a closed two-step Hecke path at a point represented by $x$ has $xh=\gamma x u$ for $\gamma\in G(F)$, $u\in K(\mathfrak l)$, with $h$ the two right steps. For a rational quaternion representative of $\gamma$ the scale-invariant element
```math
 a=\frac{\mathrm{trd}(\gamma)^2}{\mathrm{nrd}(\gamma)}-4
```
lies in $[-4,0]$ at every real embedding by definiteness, and vanishes only for a scalar. At any finite prime $\mathfrak p$, conjugate by $x_{\mathfrak p}$ and clear a local scalar so that the representative matrix is integral and primitive. Its determinant valuation equals its displacement on the tree by the elementary divisor theorem. That displacement is at most $v_{\mathfrak p}(\mathfrak m\mathfrak n)$ by the lengths of the two steps. Thus $(a)\mathfrak m\mathfrak n$ is an integral ideal if $a\ne0$. At $\mathfrak l$ the primitive matrix is an invertible scalar modulo $\mathfrak l$. Its discriminant is the square of the difference of the diagonal entries plus four times the product of the off-diagonal entries, hence lies in $\mathfrak l^2$. This forces $Q^2\le |N a|N\mathfrak m N\mathfrak n\le4^d N\mathfrak m N\mathfrak n$, contrary to the hypothesis. Every returning path therefore already returns in the unquotiented product of trees, since $\gamma$ is trivial in the projective group. The entry on the diagonal at every point is precisely the return weight computed in (VS3). With both tested ideals trivial the same proof shows that fine-level rational stabilizers are trivial.

To pass to cuspidal forms at this finite level, write $K_d=\max(60,16d^2)$. The coarse stabilizer at any point of $Y(K)=G(F)\backslash G(\mathbb A_f)/K$ is a finite rotation group of order at most $K_d$: the adjoint trace of an element of order $j$ gives $\zeta_j+\zeta_j^{-1}\in F$ for a primitive $`j`$th root, so $\varphi(j)\le 2d$ and $j\le8d^2$. The classification of finite rotation groups gives the bound. Consequently each coarse fiber has at least $Q(Q^2-1)/K_d$ fine points, since its deck group $\mathrm{PGL}_2(\mathbb F_Q)$ acts transitively there. The subspace spanned by one-dimensional automorphic characters has dimension at most two per coarse fiber: their restrictions to the deck group factor through its abelianization, of order two. The remaining eigenspaces transfer to cuspidal Hilbert representations of parallel weight two by Jacquet–Langlands, counted with their dimensions of $K(\mathfrak l)$-fixed vectors. [The quaternionic automorphic correspondence](https://www.williamstein.org/msri06/lassina/HilbertModularFormsII_rev2.pdf#page=2). [The rotation-order bound on a quaternion record](ordinary-counts-and-stabilizers-of-quaternion-records.md).

For $T=\max_k N\mathfrak m_k$ one has $C_B^{-d}H^2\le T\le C_B^dH^2$ in the nonempty inner box. On any one-dimensional character the absolute value of a tested eigenvalue is at most $\sigma_1(\mathfrak m_k)/\sqrt{N\mathfrak m_k}\le C_{B,K}^dH$, by its spherical row sum and the divisor estimate. Its contribution, summed over this entire subspace and divided by $|Y(\mathfrak l)|$, is therefore at most
```math
 \frac{2K_d C_{B,K}^dH^2 n}{Q(Q^2-1)}
               \sum_k |b_k|^2.                                            \tag{VS9}
```
For $Q>2^dT$, $C_0^dD\le H\le D^K$ and growing root discriminant, the coefficient in (VS9) tends to zero. The same finite-level average restricted and renormalized on the cuspidal subspace thus has squared mean between $(1-o_B(1))\sum b_k^2$ and $C_{B,K}^d\sum b_k^2$ for real nonnegative weights, uniformly at every admissible such level. In particular the $D^{-1/4+o_B(1)}$ upper bound for the fraction at the HA10 threshold holds there with this finite, explicitly specified level condition. These principal-congruence-level multiplicities differ from the exact prime-conductor newform multiplicities used in (VS6). Neither upper bound places an individual restriction on the maximal-level constituent.
