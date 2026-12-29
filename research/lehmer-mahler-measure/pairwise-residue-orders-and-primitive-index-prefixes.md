# Almost all residue quotients of a small unit have nearly linear order

Let $`P`$ be the minimal polynomial of an algebraic unit of degree $`d`$ and logarithmic Mahler measure $`h`$. Fix a prime $`p`$. List all $`d`$ roots of $`P\bmod p`$ in $`\overline{\mathbb F}_p`$ with multiplicities. Define $`u_p(N)`$ to be the fraction of the $`d^2`$ ordered pairs whose quotient has multiplicative order at most $`N`$, including identical labels. Assume the powers of $`p`$ preserve the degree of the unit. This holds for every Salem number and on the reduced representatives for the full Lehmer problem. [Power-preserving representatives](exact-mahler-measures-under-repeated-dyadic-substitution.md).

For fixed $`\epsilon>0`$ and sufficiently large $`d`$, put
```math
 N_d=\left\lfloor d\exp\left(-(\log 2+\epsilon)
                 \frac{\log d}{\log\log d}\right)\right\rfloor .
```
Along any such sequence with $`d\to\infty`$,
```math
 \liminf u_p(N_d)\ge\delta
 \quad\Longrightarrow\quad
 \liminf h\ge\frac{\log p}{2}\left(1-\sqrt{1-\delta}\right),
                      \qquad 0\le\delta\le1.                            \tag{1}
```
Consequently $`h\to0`$ forces $`u_p(N_d)\to0`$. The test allows each pair its own order. In contrast, counting the possible quotients of order at most $`N`$ one at a time gives up to $`\sum_{m\le N}\varphi(m)`$ values and a square-root scale. A complete prefix of integral cyclotomic factors measures the pair fraction exactly. The proof below also gives a bounded family of Salem measures in which almost every quotient has order $`o(d)`$.

## A closed-walk bound for rational orders

Let $`w_x`$ be any finitely supported probability distribution on a locally cyclic torsion group, with $`\max_x w_x\le1/M`$. Use multiplicative notation. Write $`c_N`$ for the probability that the quotient of two independent draws has order at most $`N`$. For every even $`k\ge2`$ and integer $`N\ge1`$,
```math
              c_N^k\le M^{1-k}N^k(1+k\log N)^{2^k}.                    \tag{2}
```
Indeed form the real symmetric matrix with entries $`\sqrt{w_x w_y}`$ on pairs of order at most $`N`$ and zero elsewhere. Its Rayleigh quotient at the unit vector $`(\sqrt{w_x})_x`$ is $`c_N`$. Its $`k`$th power has trace at least $`c_N^k`$. In the closed-walk expansion, fix the $`k`$ successive quotients with product one. Once the starting site is chosen, the rest of the walk is determined. Summing the product of its site weights over possible starts gives at most $`M^{1-k}`$, including walks that revisit a site.

For quotients of orders $`q_i\le N`$, write $`l=\mathrm{lcm}(q_1,\ldots,q_k)`$. The product-one equation on the product of the groups of $`q_i`$th roots of unity has $`\prod_i q_i/l`$ solutions in the complex roots of unity. Any finite cyclic subgroup in the problem embeds there. Summing this bound over the choices of orders bounds the number of closed quotient tuples by
```math
     N^k\sum_{l\le N^k}\frac{\tau(l)^k}{l}
     \le N^k\sum_{l\le N^k}\frac{\tau_{2^k}(l)}{l}
     \le N^k(1+k\log N)^{2^k}.
```
Here $`\tau_j(l)`$ counts ordered factorizations into $`j`$ positive integers. For the middle inequality it suffices to work at each prime exponent $`a`$. A $`k`$-tuple in $`\{0,\ldots,a\}^k`$ gives $`a`$ successive binary level sets. Their multiplicities among the $`2^k`$ subsets recover the tuple and sum to $`a`$. The last inequality drops the product constraint from the harmonic sums. This proves (2).

For every $`\eta>0`$, (2) gives $`c_N=o(1)`$ as $`M\to\infty`$, uniformly when
```math
       \log N\le\log M-(\log 2+\eta)\frac{\log M}{\log\log M}.          \tag{3}
```
Choose $`k`$ even with $`k\sim (1-\gamma)\log\log M/\log 2`$, taking a fixed $`\gamma>0`$ small enough that $`(\log 2)/(1-\gamma)<\log 2+\eta`$. The logarithm of the upper bound for the $`k`$th root of (2) has two contributions beyond $`\log N-\log M`$, namely $`(\log M)/k`$ and $`2^k\log(1+k\log N)/k`$. The latter is $`o(\log M/\log\log M)`$.

## Removing high multiplicities at the chosen prime

Let $`m_z`$ be the multiplicity of residue $`z`$. Take a power $`Q`$ of $`p`$ between $`(\log d)^2`$ and $`p(\log d)^2`$. Let $`b=d^{-1}\sum_{m_z\ge Q}m_z`$. The prime-power index estimate, applied to just these large fibers, gives
```math
  (1-Q^{-1})b\log p\le
     \frac{Q\Gamma+d\log d}{d(Q-1)},\qquad
  \Gamma=\sum_{i\lt j}\left|\log|z_i'|-\log|z_j'|\right|
                           \le2(d-1)h ,
```
where $`z_i'`$ are the complex conjugates. The estimate counts all ramified labels. [Prime-power index estimate (1)](ramified-residue-multiplicities-in-prime-power-order-indices.md#the-local-index-increment).

To prove (1) it suffices to consider subsequences on which $`h`$ is bounded. Then $`b\le 2h/\log p+o(1)`$. If the remaining mass $`1-b`$ stays bounded below, its conditional distribution has largest atom at most $`Q/(d(1-b))`$. Take $`M=d(1-b)/Q`$ in (3). Since $`\log M=\log d-O_p(\log\log d)`$, (3) holds at $`N_d`$ with a smaller positive margin. The light-light pairs thus contribute $`o(1)`$ to $`u_p(N_d)`$. If $`1-b\to0`$ their contribution also tends to zero. Subsequence extraction gives $`u_p(N_d)\le 1-(1-b)^2+o(1)`$ and proves (1).

## Recovering the pair fraction from integral power orders

Suppose distinct conjugates $`z_i'`$ have nontorsion quotients. For $`n>1`$ write $`\Phi_n(X,Y)=Y^{\varphi(n)}\Phi_n(X/Y)`$ and put
```math
 D_n=\left|\prod_{i\lt j}\Phi_n(z_i',z_j')\right|,\qquad
 J_k=[\mathbb Z[\alpha]:\mathbb Z[\alpha^k]].
```
The symmetric homogeneous cyclotomic factor makes $`D_n`$ a positive integer, and factoring the difference quotients in the power-basis determinant gives $`J_k=\prod_{n\mid k,\,n>1}D_n`$. Thus all $`D_n`$ can be recovered from native indices by ordinary Möbius inversion.

Fix a place of the splitting field above $`p`$ and let $`e_*`$ be the largest ramification index of the individual completions of $`\mathbb Q(\alpha)`$ above $`p`$. Choose $`a\ge1`$ with $`\varphi(p^a)>e_*`$. Simultaneously for every $`m\ge1`$ coprime to $`p`$,
```math
 v_p(D_{mp^a})=\#\{i\lt j:\mathrm{ord}(\bar z_i'/\bar z_j')=m\},\qquad
 u_p(N)=\frac1d+\frac{2}{d^2}\sum_{\substack{m\le N\\p\nmid m}}
                                         v_p(D_{mp^a}).                 \tag{4}
```
To see this, the Teichmüller lift of each individual residue lies in the maximal unramified subfield of its own local field. In the normalization $`v(p)=1`$, each root therefore differs from its lift by valuation at least $`1/e_*`$. The quotient $`w=z_i'/z_j'`$ has the same precision relative to its own prime-to-$`p`$ lift. The primitive $`mp^a`$th roots are the products of primitive $`m`$th roots with primitive $`p^a`$th roots. When the residue order of $`w`$ is $`m`$, exactly one of the $`m`$th roots is the lift of its residue. Every primitive $`p^a`$th root differs from one by valuation exactly $`1/\varphi(p^a)`$, which is strictly smaller than $`1/e_*`$. The resulting $`\varphi(p^a)`$ distances to $`w`$ each have this valuation, and all other factors have valuation zero. When the residue order differs from $`m`$, every factor is a unit. This proves (4) at all primes. In an unramified field at an odd prime one may take $`p^a=p`$. At two one may take four in the unramified case. In general $`e_*\le d`$ gives an effective finite prefix. An unrestricted sequence with measures tending to one must have $`o(d^2)`$ total valuation in (4) through $`N_d`$ at every fixed prime.

## A linear cutoff on actual Salem polynomials

Fix $`p`$ and an integer $`b\ge3`$ divisible by $`p`$. For even $`d\ge4`$ the reciprocal polynomial
```math
               P_d(X)=X^d-bX^{d-1}-bX+1
```
is the minimal polynomial of a Salem number $`\lambda_d`$, and $`\lambda_d\to b`$. On the unit circle $`|X^{d-1}(X-b)|=|1-bX|`$. Scaling the second summand by a real factor strictly between zero and one gives exactly one root outside the closed disk by Rouché's theorem. Passing to the limit leaves at most one exterior root with multiplicity. Since $`P_d(b)<0`$ there is one positive exterior root. For $`X=b+\eta`$ with fixed $`\eta>0`$ the leading pair of terms dominates for large $`d`$, giving the asserted limit.

If a root of unity $`\zeta`$ were a root, every conjugate of the algebraic integer $`\zeta^{d-1}+\zeta`$ would have modulus at most $`2/b<1`$. Its norm forces this integer to be zero. The equation also gives $`\zeta^d=-1`$, so $`\zeta^2=1`$, impossible for even $`d`$. Every irreducible factor without the unique exterior root would have all roots of modulus at most one, and so would be cyclotomic by Kronecker's theorem. This proves irreducibility. Reciprocity gives exactly one inverse exterior-interior pair.

Modulo $`p`$ the roots form a uniformly weighted coset of $`\mu_D`$, where $`D`$ is the largest prime-to-$`p`$ divisor of $`d`$. Their quotient is therefore uniform on $`\mu_D`$. Take $`d=2\prod_{3\le l\le y,\,l\ne p} l`$ with the product over primes. Then $`d/D\le2`$. For uniform $`j\bmod D`$ the order is $`D/\gcd(j,D)`$. For every fixed $`A>0`$, the probability that $`\gcd(j,D)\le A`$ is bounded above by $`\prod_{A< l\le y,\,l\nmid 2p}(1-1/l)`$, tending to zero. Thus $`u_p(\lfloor c d\rfloor)\to1`$ for every fixed $`c>0`$ on this bounded-measure Salem family. This leaves open whether the stronger assumption $`h\to0`$ excludes such concentration at linear times. The [exact checks](verify_residue_quotient_orders.py) compare native indices with paired residue orders and replay the closed-walk count.
