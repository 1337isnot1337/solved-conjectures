# A Mahler gap for sparse filters at all separated frequencies

Fix a number of terms $`s\ge2`$, a separation fraction $`\delta>0`$ and an energy ceiling $`C`$. Let $`P\ne0`$ have integer coefficients. Suppose there is a complex filter
```math
   R=\sum_{i=0}^{s-1} a_i X^{t_i},\qquad
   0=t_0\lt t_1\lt\cdots\lt t_{s-1}=T,\qquad
   t_{i+1}-t_i\ge\delta T,\qquad \sum_i|a_i|^2=1,\qquad \|RP\|_2\le C .
```
Then there is an $`\epsilon(s,\delta,C)>0`$ such that $`M(P)=1`$ or $`M(P)\ge1+\epsilon`$. The norm is the Euclidean coefficient norm. Both degrees are unrestricted. This includes arbitrary integer relations between the frequencies and arbitrary complex coefficients. Equivalently the least singular value of these $`s`$ shifted coefficient vectors tends uniformly to infinity along any sequence $`1<M(P)\to1`$. With one term the conclusion follows directly from the fixed-term gap.

In particular a four-frequency filter of bounded energy approaching measure one would need its smallest gap to be negligible compared with its span, and its span to be negligible compared with the polynomial degree. The two assertions concern different scales. The general Lehmer conjecture still requires a uniform obstruction for arbitrary input polynomials. [The degree-scale concentration theorem](sparse-filters-must-concentrate-four-frequencies-in-a-short-interval.md).

## Lattice limits of the shifts

Suppose counterexamples exist with $`M(P_j)\to1`$ from above. Bounded $`T_j`$ is covered by the [bounded-degree theorem](bounded-degree-filters-of-bounded-energy-force-a-mahler-gap.md). Pass to a subsequence with $`T_j\to\infty`$, with limiting coefficients $`a_i`$ and limiting normalized shifts. By a diagonal subsequence, each fixed integer relation either holds eventually or fails eventually. The relations which hold form a saturated sublattice of $`\mathbb Z^{s-1}`$. Its quotient $`\Gamma`$ is a free abelian group. Denote the images of the coordinate vectors by $`u_i`$ and put $`u_0=0`$. Since the relation lattice is finitely generated, the maps $`\chi_j(u_i)=t_{i,j}`$ are well defined on the whole quotient for all large $`j`$. They are eventually injective on each fixed finite subset. The homomorphism $`\tau=\lim_j\chi_j/T_j`$ takes distinct values on these $`s`$ elements.

Write $`S=\sum_i a_i Z^{u_i}`$ in the group ring and let $`u_*`$ denote the earliest shift with $`a_*\ne0`$ in the $`\tau`$ ordering. We use the prefix estimate for any polynomial $`E`$ supported at nonnegative indices,
```math
 \sum_{0\le m\le KT_j}|[X^m]E|^2
          \le c(1+K)^b\|R_j E\|_2^2 \qquad(K\ge1).
 \tag{1}
```
Its proof uses separation on the scale $`T_j`$ and the Turán–Nazarov inequality. It does not use the absence of integer relations. [Prefix estimate and proof](a-gap-for-filters-at-separated-frequencies-without-short-integer-relations.md#local-coefficient-bounds-at-the-scale-of-the-frequency-span).

## Rationality from the integral Hankel determinants

Let $`f:\Gamma\to\mathbb Z`$ vanish on $`\tau<0`$, with squared coefficient sum on $`0\le\tau\le K`$ bounded by a polynomial in $`1+K`$, and suppose $`Sf\in\ell^2(\Gamma)`$. We show that a single product $`D`$ of integral binomials, chosen using only $`S,\tau`$, makes $`Df`$ a Laurent polynomial for every such $`f`$. Multiplication of a lattice function by a Laurent polynomial means finite convolution.

Shift $`S`$ by $`Z^{-u_*}`$ for this calculation, and let $`V`$ be the set of its nonzero exponents with nonzero coefficients. Each $`v\in V`$ satisfies $`\tau(v)>0`$. Call $`w`$ a start if $`f(w)\ne0`$ and $`f(w-v)=0`$ for all $`v\in V`$. Each start costs at least $`|a_*|^2`$ in squared output, so there are finitely many. Every occupied site is reached from one of the starts by adding elements of $`V`$, since a backward path decreases $`\tau`$ by a fixed positive amount at every step. For $`V`$ empty the profile is finite already. Otherwise its support is contained in finitely many translates of $`\mathbb N V`$.

Choose a primitive integral grading $`l`$ strictly positive on $`V`$ by rational approximation to $`\tau`$ and rescaling. Split off this coordinate, write $`x`$ for its variable and $`Y`$ for the other variables, and translate $`f`$ by a monomial to get
```math
 f=\sum_{n\ge0} F_n(Y)x^n,\qquad S=\sum_{k=0}^L S_k(Y)x^k,\qquad
 S_0=a_*,\qquad G=S f=\sum_{n\ge0}G_n(Y)x^n .
```
In this formula $`S`$ denotes the shifted filter. Each $`F_n`$ is an integral Laurent polynomial with coefficient length polynomial in $`1+n`$. Indeed the cone bound puts its support in a lattice ball of radius $`O(1+n)`$ with $`\tau=O(1+n)`$ there, and the slab estimate bounds the individual coefficients. Parseval gives $`\sum_n\|G_n\|_2^2<\infty`$ on the torus of $`Y`$.

Put $`H_m(Y)=\det(F_{i+j}(Y))_{0\le i,j<m}`$. A nonzero integral Laurent polynomial has nonnegative logarithmic Mahler measure, by iterating Jensen's formula on its highest coefficients. For $`m>L`$, replace each column $`j\ge L`$, working in decreasing order, by the sum of columns $`j-k`$ with multipliers $`S_k`$. The new column has entries $`G_{i+j}`$ and the new determinant is $`a_*^{m-L}H_m`$. The first $`L`$ columns have Euclidean norm polynomial in $`m`$, uniformly on the torus. Hadamard's inequality followed by the concavity of the logarithm gives, if $`H_m\ne0`$,
```math
 0\le m_{\rm Mahler}(H_m)
 \le O(\log(1+m))+
 \sum_{j=L}^{m-1}\left(\frac12\log\sum_{q\ge j}\|G_q\|_2^2-\log|a_*|\right).
 \tag{2}
```
If a tail vanishes the transformed column is zero. Otherwise the summands tend to minus infinity. Thus all sufficiently large leading Hankel determinants vanish identically. The Kronecker–Hankel criterion over the field $`\mathbb Q(Y)`$ makes $`f`$ rational, irrespective of the coefficients of $`S`$. [Kronecker's determinant criterion and its algebraic proof](https://people.math.ethz.ch/~airibar/Polya_Carlson.pdf).

To identify the poles, complete $`l`$ to an integral dual basis. Add large positive multiples of $`l`$ to each of the other basis vectors so all coordinates are positive on $`V`$. After translating the finitely many starts into the nonnegative orthant, $`f`$ is an ordinary multivariate rational power series with integer coefficients of polynomial growth. Its logarithmic coefficient heights are sublinear in total degree. The denominator theorem of Bell, Chen, Nguyen and Zannier therefore gives, over the complex numbers, only factors $`1-\zeta Z^v`$ with $`\zeta`$ a root of unity. Rational functions satisfy the required differential finiteness hypothesis. [Multivariate Pólya–Carlson dichotomy](https://arxiv.org/abs/2306.02590).

All the poles of $`f`$ cancel in $`Sf`$. Indeed $`Sf`$, after a monomial shift, has an $`L^2`$ Fourier series on the torus. Multiplying by its rational denominator shows that this function equals the rational quotient almost everywhere. An uncancelled pole on $`Z^v=\zeta`$ has infinite squared integral. To see this, take $`v`$ primitive after factoring the binomial and take it as a character coordinate. Generically on the associated torus slice the reduced numerator and all other distinct denominator factors are nonzero, by uniqueness of Laurent coefficients on that slice. The one-dimensional integral across the slice diverges. Hence the denominator of $`f`$ divides $`S`$ in the complex Laurent ring, with multiplicities.

A binomial factor of $`S`$ cannot have $`\tau(v)=0`$. The lowest $`\tau`$ part of a product is the product of its lowest parts, and the lowest part of $`S`$ is a monomial. Orient each torsion binomial factor of $`S`$ so that $`\tau(v)>0`$ and replace it by $`1-Z^{qv}`$, where $`q`$ is the order of its phase. Their product, with multiplicities, is the promised common $`D`$. An empty product is allowed. Since $`f`$ is integral, the finite polynomial $`Df`$ is integral as well.

## Extracting profiles even when their coefficients grow

For large $`j`$ put $`D_j=D(X^{\chi_j})`$, meaning substitution $`Z^v\mapsto X^{\chi_j(v)}`$. All its binomial strides lie between $`cT_j`$ and $`c'T_j`$ for fixed positive constants, since their limiting $`\tau`$ values are positive. The coefficient length of $`D_j`$ is bounded. The causal expansion of $`1/D_j`$ has coefficient length on $`[0,KT_j]`$ bounded by $`(1+K/c)^d`$, where $`d`$ counts the binomial factors. Each geometric series contributes at most $`1+K/c`$ terms in that range.

Begin with the approximation $`B_j=0`$. At later stages it is a finite sum of translates of specializations of previously extracted profiles. Its cleared polynomial $`D_jB_j`$ has bounded coefficient length and has support in fixed lattice boxes about the previous starts. Here and below a box about a start $`N_j`$ consists of indices $`N_j+\chi_j(w)`$ for $`w`$ in a fixed finite lattice box. The specializations of the profiles are locally finite. Their start-and-cone description uses a fixed finite set of offsets followed by steps with physical size at least $`c'T_j`$ for a possibly smaller positive constant; all lattice offsets that can land within bounded physical distance $`KT_j`$ of their own start therefore lie in a fixed finite set. This also follows by expanding their cleared numerator over $`D_j`$.

On any subsequence with $`P_j=B_j`$ stop. Otherwise pass to a subsequence with a first differing coefficient $`N_j`$, extending polynomials by zero past their degree. The difference $`E_j=P_j-B_j`$ vanishes below $`N_j`$. The polynomial $`D_jE_j`$ is causal from that index, and its filtered norm satisfies
```math
      \|R_j D_j E_j\|_2
      \le \|D_j\|_1 C+\|R_j\|_2\|D_j B_j\|_1 .
```
The right side is bounded at this stage independently of $`j`$. Apply (1) after shifting the polynomial to start at zero, then convolve with the prefix of $`1/D_j`$. Young's inequality gives
```math
       \sum_{N_j\le m\le N_j+KT_j}|[X^m]E_j|^2\le C_B(1+K)^{b_B}.
       \tag{3}
```
This estimate allows polynomially growing coefficients along the earlier profiles.

Take a diagonal subsequence on which the integer coefficients of $`E_j`$ stabilize at all fixed lattice offsets from $`N_j`$. They give a function $`f`$ with $`f(0)\ne0`$, vanishing on $`\tau<0`$ and satisfying the polynomial slab bound. For the last assertion use (3) on a slightly larger interval and eventual injectivity on each finite subset, then take the supremum over these subsets. Pass also to local coefficient limits of the original outputs $`R_jP_j`$. Their limit $`g`$ belongs to $`\ell^2(\Gamma)`$ with norm at most $`C`$. Local limits of $`R_jE_j`$ equal $`Sf`$ by finite convolution, so the old output $`R_jB_j`$ has local limit $`b=g-Sf`$.

The starts escape every fixed box about each earlier start, as justified below. Since $`D_j R_j B_j`$ consists of bounded patterns at those earlier starts, $`Db=0`$. Also $`Sf`$ vanishes on $`\tau<0`$ because the unshifted $`S`$ has only nonnegative $`\tau`$ shifts. Thus $`b`$ is square summable on $`\tau<0`$. These two facts imply $`b=0`$. In fact, apply all but one factor of $`D`$ to $`b`$. The result is periodic in the direction of the remaining binomial and square summable on the negative half-space, since every shift used is forward in $`\tau`$. Each period line runs infinitely far backwards in that half-space, so its constant value is zero. Remove this binomial and repeat. For $`D=1`$ the conclusion is immediate. Hence $`Sf=g\in\ell^2`$ and the common-denominator theorem applies to the new profile.

Add the specialization of $`f`$ at the new start to $`B_j`$. To verify the escape assertion inductively, its support is contained in finitely many translates of the semigroup on the active differences in $`V`$. On a bounded physical interval about its own start this permits only boundedly many steps, hence finitely many lattice offsets, uniformly in $`j`$. The specialization therefore agrees with the extracted coefficients on every fixed box eventually. It introduces no sites below the new start for large $`j`$. Indeed only bounded offsets could land there, and any such fixed offset with nonzero coefficient stabilized from a nonzero entry at or after that start. Thus the next first discrepancy moves forward. Nor can adding the new profile affect a fixed box about any older start. The old box lies at most $`O(T_j)`$ to the right of the new start, since starts move forward. An intersection would therefore come from boundedly many lattice offsets of the new profile, putting the new start back in a fixed box about the old one. This proves preservation of agreement and escape at the next stage. For the first extraction there are no old starts. The argument permits first discrepancies beyond the degree of $`P_j`$.

At offset $`u_*`$ from a new start the local original output equals $`a_*f(0)`$, because all other active terms sample strictly negative $`\tau`$ levels. The physical output indices at different starts are distinct. After any finite number $`k`$ of extractions the original energy bound thus gives $`k|a_*|^2\le C^2`$. Consequently extraction stops on a subsequence with exact agreement. There $`D_jP_j=D_jB_j`$ is an integral polynomial of bounded coefficient length. Its Mahler measure equals $`M(P_j)`$ since $`D_j`$ is a product of factors $`1-X^m`$ with $`m>0`$. The fixed-term Mahler gap for integer polynomials excludes bounded length when the measures approach one from above. This contradiction proves the theorem. [Dobrowolski's fixed-term theorem](https://www.impan.pl/shop/publication/transaction/download/product/83526).

## The necessary cancellation when frequencies cluster

Drop the separation assumption. Keep the term count, energy bound and normalization, and pass to the same lattice, coefficients and limits $`\tau_i=\lim t_{i,j}/T_j`$, now allowing ties. Every hypothetical sequence with $`1<M(P_j)\to1`$ must admit phases $`\theta_j\in\mathbb R`$ along a subsequence for which, for **each distinct value** $`b`$ among the $`\tau_i`$,
```math
              \sum_{i:\,\tau_i=b}a_{i,j}\exp(it_{i,j}\theta_j)\longrightarrow0.
              \tag{4}
```
In particular an active frequency cannot be alone in its macroscopic group, and the largest limiting coefficient magnitude in any group is at most the sum of the others there. For four frequencies whose limiting coefficients are all nonzero, there must be two pairs, one at either end of the span. The members of each pair have equal limiting coefficient magnitudes. Both phase cancellations must occur on the same sequence of angles.

To prove (4), suppose the supremum of $`|R_j|`$ on every arc of length $`1/T_j`$ stays uniformly positive. The proof of (1) still applies. It uses this arc lower bound followed by the measurable-set inequality depending on the term count. We verify the changes needed when $`\tau`$ ties occur.

Take again the earliest active shift in the **physical** ordering. Every difference $`v\in V`$ now has $`\tau(v)\ge0`$, and is strictly positive under a single integral grading $`l`$. Indeed one can take any one sufficiently late $`\chi_j`$, divided by its positive content, since it orders these finitely many shifts strictly. A chain of occupied predecessors stays in the same bounded $`\tau`$ slab and strictly decreases in $`l`$. Slab finiteness forces it to stop, so the finite-start cone and the Hankel proof still apply. The bound on the $`l`$-slices again follows from $`\tau=O(1+n)`$ on the slice of degree $`n`$. The profile has a rational denominator made of torsion binomials dividing $`S`$.

A reduced denominator of a profile cannot have any binomial in a direction $`v`$ with $`\tau(v)=0`$. Multiply the profile by all its denominator factors except one such copy. The resulting function still has finite support in each bounded $`\tau`$ slab, and $`(1-\zeta Z^v)`$ times it has finite support. Each coset of $`\mathbb Z v`$ is contained in a slab. On that coset the sequence is finitely supported, and if its binomial difference is identically zero then it is zero. Only finitely many cosets can consequently occur, so the function itself has finite support, contradicting the reduced pole. Use for $`D`$ only the positive-oriented, nonzero-$`\tau`$ binomial directions, with the same phase clearing and multiplicities as above.

For specialization and escape of starts, use the representation of each profile by its finite numerator over $`D`$. Its causal expansion is the profile itself, since both vanish sufficiently far back in $`\tau`$ and each nonconstant binomial delay is positive in $`\tau`$. This representation has the bounded-offset property even if some steps of the original cone have zero $`\tau`$. All estimates and the backward square-summability argument for $`b`$ are unchanged. At the charged index $`u_*`$, a different active shift $`u_i`$ samples a lattice site with $`\chi_j(u_*-u_i)=t_{*,j}-t_{i,j}<0`$ for every large $`j`$. Its discrepancy coefficient is zero because it lies before the physical start. Thus the same contradiction follows from (1), including ties.

It follows that some arcs of length $`1/T_j`$ have supremum tending to zero; otherwise a subsequence with a uniform lower bound would already give a contradiction. Let $`\theta_j`$ be their left endpoints. Extract limiting phases for the finitely many coefficients. On $`0\le y\le1`$, the rescaled filters $`R_j(e^{i(\theta_j+y/T_j)})`$ converge uniformly to an exponential sum with distinct frequencies $`b`$ and grouped coefficients given by the limits in (4). The sum vanishes on that interval. Linear independence of distinct exponential functions gives (4).

There is a further restriction on these four frequencies. Let $`m_j,k_j`$ be the widths of the left and right pairs. Then
```math
                  m_j/k_j\longrightarrow1,\qquad
                  |a_i|=1/2\quad(0\le i\le3).
                  \tag{5}
```
Here $`a_i`$ are the four nonzero limiting coefficients of the normalized filter. In particular the two pairs must have asymptotically equal widths even when those widths diverge.

Write the filter as $`A+X^u B`$ with $`A=a+bX^m`$ and $`B=c+dX^k`$. On the unit circle $`J=|A|^2-|B|^2`$ has $`|J|\le(|A|+|B|)|R|`$, by the reverse triangle inequality. Hence $`JP`$ has bounded norm. If $`m\ne k`$ its four outer coefficients at $`\pm m,\pm k`$ have magnitudes bounded away from zero, so it can be normalized and shifted to apply (4). Its constant coefficient is $`|a|^2+|b|^2-|c|^2-|d|^2`$. If the two widths failed to be asymptotically equal, the outermost frequency would be alone in its macroscopic group on a subsequence. Its nonzero limiting coefficient contradicts (4). Thus the widths have ratio tending to one. Now the constant term of $`J`$ is alone at the middle level, so tends to zero. Combined with equality of the limiting magnitudes within both original pairs, this gives equality of all four. For $`m=k`$, the filter $`J`$ has at most three sites. Its coefficient norm must tend to zero on any such subsequence, by the [three-frequency theorem](three-convolution-columns-at-arbitrary-frequencies-near-measure-one.md). The same conclusion follows from its constant coefficient.

There cannot be exactly three nonzero limiting coefficients among four sites. Write $`R=A+bX^u`$, where $`A`$ consists of the three active sites and $`b\to0`$. The Laurent filter $`J=|A|^2-|b|^2`$ again gives bounded output on $`P`$, by the reverse triangle inequality on the circle. Its exponent width is twice the span $`m`$ of $`A`$, and its two extreme coefficients have magnitudes bounded away from zero. If $`m`$ stays bounded, the bounded-degree theorem applied to $`J`$ gives the contradiction. Otherwise the arc argument for (4) gives an arc of length $`1/(2m)`$ on which $`J`$ tends uniformly to zero. Since $`b\to0`$, also $`A`$ tends uniformly to zero there. Translate its first exponent to zero and rescale by $`m`$. The three active sites now include both endpoints zero and one, so at least one limiting frequency group is a singleton with nonzero limiting amplitude. Its coefficient cannot vanish. This contradicts independence of the rescaled exponential functions.

If exactly two coefficients survive, they have equal limiting magnitude $`1/\sqrt2`$ and their mutual distance $`m`$ is negligible compared with $`T`$, by (4). In fact the distance $`k`$ between the other two sites must satisfy $`k/m\to\infty`$. Otherwise on a subsequence $`k=O(m)`$. Take $`A`$ to be the active binomial and $`B`$ the other pair. The filter $`J=|A|^2-|B|^2`$ has width at most $`2\max(m,k)=O(m)`$, a coefficient at frequency $`m`$ of magnitude bounded away from zero, and bounded output on $`P`$. If its width stays bounded the bounded-degree theorem applies. Otherwise it is small on an arc of length at least $`c/m`$ for a fixed $`c>0`$. On that arc $`|B|\to0`$ uniformly, so $`|A|\to0`$ uniformly. After rescaling by $`m`$ this contradicts the distinct frequencies zero and one of the active binomial. Together with (4) and (5), this leaves just two possible limiting magnitude patterns for four terms, namely four equal nonzero magnitudes, or two equal nonzero magnitudes with the other two vanishing.

## A common phase for the whole bounded part of the spectrum

For the coefficient matrix of the $`s`$ shifts, suppose $`r\ge1`$ singular values stay below a fixed ceiling along a near-one sequence. Choose an orthonormal basis of $`r`$ corresponding right singular vectors and use the associated filters $`R_{\ell,j}`$. Pass to convergent coefficient vectors $`a_{\ell,i}`$. There is a **single sequence of angles** for which (4) holds simultaneously for all $`r`$ filters. In particular if the $`s`$ frequencies form $`k`$ distinct groups on the scale of their span, then
```math
                            r\le s-k .
                            \tag{6}
```
Equivalently at least the $`k`$ largest eigenvalues of the Gram matrix of the shifts tend to infinity along any near-one sequence having those frequency limits.

Indeed form the nonnegative circle polynomial $`Q_j=\sum_{\ell=1}^r R_{\ell,j}R_{\ell,j}^\dagger`$. Its constant coefficient is $`r`$, its coefficient length and term count are bounded in terms of $`r,s`$, and its exponent width is at most $`2T_j`$. By the triangle inequality and the uniform bounds on $`\|R_{\ell,j}\|_\infty`$ and $`\|P_jR_{\ell,j}\|_2`$, also $`\|P_jQ_j\|_2`$ is bounded. Shift and normalize $`Q_j`$; its coefficient norm before normalization lies between two positive constants. If its width were bounded the bounded-degree theorem would give a contradiction, so take its width $`T'_j\to\infty`$. The argument for (4) gives arcs of length $`1/T'_j`$ on which the supremum of $`|Q_j|`$ tends to zero. They contain subarcs of length $`1/(2T_j)`$. Nonnegativity makes every $`R_{\ell,j}`$ uniformly small on the same subarc. Rescale by $`T_j`$ and use independence of the distinct exponential functions on $`[0,1/2]`$ to obtain simultaneous cancellation in every group.

After taking phase limits $`\omega_i`$ at the left endpoints, each limiting right singular vector thus satisfies the $`k`$ equations $`\sum_{\tau_i=b}\omega_i a_{\ell,i}=0`$. The equations are linearly independent because their supports are disjoint and nonempty. The limiting vectors are still orthonormal. This proves (6). The estimate controls the dimension at fixed arity and does not supply an absolute gap for unrestricted minimal polynomials.
