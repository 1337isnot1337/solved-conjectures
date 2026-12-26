# Fractional positive maps out of small reciprocal trace fields

Let $`\alpha`$ be a reciprocal algebraic unit of degree $`2n`$ and positive logarithmic Mahler measure $`H`$. Suppose distinct conjugates have nontorsion quotients. Put $`t=\alpha+\alpha^{-1}`$, $`F=\mathbb Q(t)`$ and $`R=\mathbb Z[t]`$. For a rational linear map $`T:F\to K`$ to any number field of degree $`k`$, use its matrix $`W=(w_{ji})`$ in the complex embedding coordinates. Positivity means that all these entries are real and nonnegative. A unital positive map has stochastic rows. Its entries may be algebraic and may change numerically under Galois conjugation.

Three conclusions describe the dependence on the target field.

* For a target linearly disjoint from $`F`$, any positive unital map has normalized denominator on $`R`$ at least $`\delta_P/2`$, where $`\delta_P=2n/|\mathop{\mathrm{disc}}P|^{1/(2n)}`$ and $`P`$ is the minimal polynomial of $`\alpha`$. Along any hypothetical sequence with $`H\to0`$, this tends to infinity faster than every power of $`1/H`$, uniformly in the target degree.
* If the target is totally real, every positive unital map factors through the normalized relative trace to the largest totally real subfield of $`F`$. In particular, when that subfield is $`\mathbb Q`$, the scalar normalized trace is the only such map. For $`H\le V<\log(2)/2`$ its exact normalized denominator is $`n^{1-o(1)}`$, even if the target degree grows arbitrarily fast.
* Suppose the Galois action on the $`n`$ trace sites contains the natural $`A_n`$. At bounded normalized denominator along $`H\to0`$, a positive unital map that mixes embeddings requires $`k\ge\binom n2`$. This threshold is attained by a trace-preserving map with integer clearing factor two. Its target intersects $`F`$ trivially. Its squared singular value on every centered mode is $`(n-2)/(2(n-1))`$.

## How many embeddings can occur in a row?

Let the source order $`\mathcal O`$ be either $`R`$ or the maximal order $`\mathcal O_F`$. Let $`\mathfrak a`$ be a nonzero integral ideal of $`\mathcal O_K`$ satisfying $`\mathfrak a T(\mathcal O)\subseteq\mathcal O_K`$, and put $`A=(N\mathfrak a)^{1/k}`$. The support of each row has the same size $`s`$. Define the archimedean variation $`V(T)=k^{-1}\sum_{j,i}|w_{ji}|`$. Then
```math
s\ \le\ A\,|\mathop{\mathrm{disc}}\mathcal O|^{1/n}\,V(T).
\tag{1}
```
Indeed, in a common finite normal closure $`L`$, each $`g`$ sends $`w_{ji}`$ to $`w_{gj,gi}`$. For the trace polynomial $`Q`$ of $`t`$, the column at $`i`$ in the evaluation basis comes from the Lagrange polynomial $`\prod_{l\ne i}(Y-t_l)/Q'(t_i)`$. The numerator has integral coefficients in $`L`$. Evaluating $`T`$ on the monomials proves
```math
 j(\mathfrak a)\,Q'(t_i)\,w_{ji}\subseteq\mathcal O_L.
```
Thus each nonzero entry has geometric mean of absolute conjugates at least $`1/(A|\mathop{\mathrm{disc}}Q|^{1/n})`$. For the maximal order use integral basis $`e_b`$ and its trace-dual basis $`e_b^\vee`$. The entry is $`\sum_b j(T(e_b))\,i(e_b^\vee)`$, so $`j(\mathfrak a)w_{ji}`$ lies in the extension of the inverse different $`i(\mathfrak D_F^{-1})`$. Taking ideal norms gives the same bound with the field discriminant. Arithmetic-geometric mean on each orbit of entries and summation over the $`ks`$ nonzero positions prove (1).

The reciprocal identity $`|\mathop{\mathrm{disc}}P|=|N_F(t^2-4)|\,|\mathop{\mathrm{disc}}Q|^2`$ and $`|N_F(t^2-4)|\ge1`$ give
```math
 A V(T)\ \ge\ \frac{s}{2n}\delta_P,\qquad
 \log\delta_P\ \ge\ (2^{1/3}/3-o(1)) H^{-1/3}\log(1/H)
 \quad(H\to0).
\tag{2}
```
The second bound is Matveev's measure-discriminant inequality under degree preservation by prime powers, which follows from the torsion-quotient hypothesis. For a positive unital map, $`V(T)=1`$. If $`F,K`$ are linearly disjoint, $`F\otimes_{\mathbb Q}K`$ is a field, so the Galois action on all pairs of embeddings is transitive and every nonzero map has $`s=n`$. This extends the archimedean norm argument for scalar interlacing weights to arbitrary target degrees, ideal denominators and signed coefficients. [Matveev's discriminant theorem](https://www.mathnet.ru/eng/mzm1729). [Inversion of the inequality and the earlier scalar interlacer bound](frobenius-and-cyclotomic-padding-in-an-integral-moment-certificate.md#counting-the-primes-in-the-torsion-orders).

## Real coefficients force a relative trace

Write $`\mathbb Q^{\mathrm{tr}}`$ for the field of totally real algebraic numbers. If all entries of $`W`$ are real, they lie in $`\mathbb Q^{\mathrm{tr}}`$, since all their conjugates occur as entries. Let $`D/\mathbb Q`$ be any algebraic normal extension containing $`K`$ and all entries, for example $`D=\mathbb Q^{\mathrm{tr}}`$ if $`K`$ is totally real. Put $`F_0=F\cap D`$. Then
```math
 T=T|_{F_0}\circ
 \frac{\mathop{\mathrm{Tr}}_{F/F_0}}{[F:F_0]} .
\tag{3}
```
In fact $`\mathop{\mathrm{Gal}}(\overline{\mathbb Q}/D)`$ fixes each row label and each coefficient. Its orbits on source labels are precisely the fibers of restriction to $`F_0`$. To see this in a finite normal closure of $`F`$, the subgroup fixing its intersection with $`D`$ is normal. Its product with a source stabilizer is a subgroup with fixed field $`F_0`$. Each fiber is therefore one orbit. The coefficients of each row are constant on those fibers, which gives (3) by averaging. This argument applies to real signed entries as well.

If $`F_0=\mathbb Q`$ and $`T(1)=1`$, (3) gives the scalar normalized trace. Its ideal denominator over $`K`$ on $`R`$ is exactly $`D_1\mathcal O_K`$, where $`D_1=n/\gcd\mathop{\mathrm{Tr}}_{F/\mathbb Q}(R)`$, because its image is $`D_1^{-1}\mathbb Z`$. The power-order bound gives $`D_1=n^{1-o_V(1)}`$ for $`H\le V<\log(2)/2`$. The same conclusions hold with the order of each short power and its corresponding trace content. For a primitive trace field that is neither totally real nor CM and any totally real or CM target, one may take $`D=\mathbb Q^{\mathrm{tr}}(i)`$. Indeed finite subfields of this normal field are totally real or CM, since its complex conjugation is central. Then $`F\cap D=\mathbb Q`$. For a Salem input, $`F`$ itself is totally real, so (3) with a totally real target alone imposes no restriction. [Power-order trace content](the-normalized-trace-of-every-short-power-and-positive-integral-operators.md#the-prime-power-content-of-an-entire-power-order). [Totally real and CM base change](simultaneous-reciprocity-of-small-units-over-the-cm-compositum.md).

## Exact target degree and spectrum in the natural alternating action

Suppose the trace action contains $`A_n`$, $`n\ge5`$. The stabilizer of a target embedding fixes its row support as a set, so the number of conjugates of that set is at most $`k`$. Transitivity of $`A_n`$ on subsets of size $`s`$ gives $`k\ge\binom ns`$. By (2), whenever $`A`$ is bounded and $`H\to0`$, a positive unital map has $`s=o(n)`$. A one-site unital row selects a source embedding and hence $`T`$ is a field embedding. Every genuinely mixed row consequently costs target degree at least $`\binom n2`$ eventually.

Conversely choose an $`s`$-subset $`S`$, $`2\le s\le n-2`$, and let $`K_S`$ be the fixed field of its setwise stabilizer in the trace splitting field. Then
```math
 T_S(x)=\frac1s\sum_{i\in S}i(x),\qquad
 [K_S:\mathbb Q]=\binom ns .
\tag{4}
```
All rows have exactly $`s`$ equal weights. Each label lies in the same number of subsets, so normalized field traces are preserved. The field $`F`$ has no nontrivial proper subfield because its action is primitive. The stabilizer of $`S`$ fixes no label, so $`K_S`$ contains no conjugate of $`F`$ and $`F\cap K_S=\mathbb Q`$. The fields are not linearly disjoint since that stabilizer has two orbits on source labels. The value $`T_S(t)`$ generates $`K_S`$. Indeed the relations among the $`t_i`$ form a rational invariant space, and the rational sum-zero module is irreducible by double transitivity. A nonzero relation in that module would force $`t_i=t_l`$ for every pair. Thus different subsets of the same size give different sums.

The integer $`s`$ clears (4) on $`\mathcal O_F`$. In sufficiently large degrees at bounded $`H`$ it is the least positive integer clearing the map even on $`R`$, uniformly in $`s`$. Otherwise there is a prime $`p`$ dividing the reduced denominator of the rational coefficient $`a/s`$ for a purported clearing $`a`$. Integrality forces every conjugate subset sum of $`t_i`$ to lie in $`p\mathcal O_L`$. Comparing two subsets differing by one member gives $`t_i-t_l\in p\mathcal O_L`$ for every pair. It follows that $`|\mathop{\mathrm{disc}}Q|\ge p^{n(n-1)}`$, contrary to the Vandermonde bound $`\log|\mathop{\mathrm{disc}}Q|\le n\log(2n)+(2n-1)H`$. This uses the reciprocal discriminant identity and Hadamard on the original polynomial.

With the uniform probability inner product on the source and target sites, the adjoint $`T_S^*`$ averages over subsets through the input label. The diagonal of $`T_S^*T_S`$ equals $`1/s`$ and its off-diagonal entries equal $`(s-1)/(s(n-1))`$. Thus on constants the eigenvalue is one, and on every one of the $`n-1`$ centered dimensions it is
```math
 \frac{n-s}{s(n-1)}.
\tag{5}
```
For pairs the limit is $`1/2`$. Consequently a genuinely fractional trace-preserving field map can retain many modes at bounded denominator even at the exact minimum mixed target degree. For an arbitrary transitive trace group, a single orbit of unordered pairs still gives a two-site correspondence, with spectrum controlled by its regular orbital graph. [Pair averages and Galois-invariant spectra](spectral-bounds-for-galois-invariant-averages-of-short-trace-powers.md).

## A linearly disjoint example below the plastic number

For $`N=10+60r`$, $`r\ge0`$, or $`N=2p`$ with $`p\equiv11\bmod30`$ prime, let $`\lambda`$ be the Salem number of the Coxeter tree with arms of lengths $`1,2,N-4`$. Its degree $`N=2n`$ has $`n`$ odd. The Coxeter polynomial is irreducible in these congruence classes. With $`f=X^3-X-1`$ it equals $`E_N=(X^{N-2}f+X^3+X^2-1)/(X-1)`$. Its value at one is $`9-N<0`$ and its value at the plastic number is positive, so $`1<\lambda<1.325`$ and $`\log\lambda<\log(2)/2`$. The first case includes Lehmer's number at $`N=10`$. In the prime-degree subfamily, bounded measure and the independent alternating-block theorem give the natural $`A_n`$ action in all sufficiently large degrees. Indeed the number of equal blocks is polylogarithmic and divides the prime $`n`$, so there is just one. This realizes (4)–(5) in growing degree on actual subplastic Salem inputs. [Gross, Hironaka and McMullen, Theorem 1.1 and Corollary 1.4](https://people.math.harvard.edu/~ctm/papers/home/text/papers/en/en.pdf#page=2). [Independent alternating actions on all blocks](independent-alternating-actions-on-all-blocks.md).

The tree's two vertex classes have $`n`$ sites each. Write $`B`$ for their adjacency block, choosing the center's class first, and $`A_0=BB^{\mathsf T}-2I`$. The product of the two bipartite reflections has blocks $`BB^{\mathsf T}-I,-B,B^{\mathsf T},-I`$, so its characteristic polynomial is $`X^n\det((X+X^{-1})I-A_0)`$ by block elimination. Thus $`A_0`$ has the trace minimal polynomial of $`t=\lambda+\lambda^{-1}`$. For any site $`v`$ in the first class the functional $`L_v(P(t))=P(A_0)_{vv}`$ is rational, unital, integral on $`R`$, and positive by the spectral theorem. Every spectral weight is strictly positive, since irreducibility makes all weights conjugate and their sum is one. Choose $`x`$ at the end of the length-two arm and $`y`$ at distance two on the long arm. Their degrees are one and two, so $`L_y(t)-L_x(t)=1`$.

For $`l\ge3`$, put $`K=\mathbb Q(\zeta_{2^l}+\zeta_{2^l}^{-1})`$, $`k=2^{l-2}`$ and $`w=2+\zeta_{2^l}+\zeta_{2^l}^{-1}`$. Coprime degrees make $`F`$ and $`K`$ linearly disjoint. Every real embedding has $`0<w<4`$. The map
```math
 T=(1-w/4)L_x+(w/4)L_y
```
is positive and unital and $`T(t)=L_x(t)+w/4`$ generates the entire target field. Its denominator ideal on $`R`$ is exactly $`\mathfrak p^{2k-1}`$, where $`(2)=\mathfrak p^k`$ and $`N\mathfrak p=2`$. Indeed $`w=(1+\zeta)(1+\zeta^{-1})`$ generates $`\mathfrak p`$, by norm from the full cyclotomic field. The single displayed value at $`t`$ attains the denominator allowed by the two integral functionals. Its least positive integer clearing factor is four and its normalized ideal denominator is $`4/2^{1/k}`$.

In contrast, if a rational linear map to this same target preserves normalized field traces and $`a`$ clears it on $`R`$, taking ordinary traces of $`aT(R)`$ gives $`D_1\mid ak`$. In general this already forces $`ak\ge n^{1-o(1)}`$ irrespective of the target for $`H\le V<\log(2)/2`$. Here $`D_1\mid n`$ and $`\gcd(n,k)=1`$, so $`a\ge D_1=n^{1-o(1)}`$. The bounded clearing in the explicit construction concerns positive unital maps without that additional conservation requirement. The support bound (2) uses the stronger asymptotic condition $`H\to0`$; these Coxeter inputs have bounded positive measure and do not approach one. [Exact arithmetic checks](verify_fractional_positive_trace_maps.gp).
