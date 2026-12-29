# Arithmetic gaps in the spectrum of coplanar returns

Let $`E/F`$ be a Salem extension of even trace degree $`d`$, with finite-split quaternion algebra, absolute trace discriminant $`D`$, primitive positive norm-one unit $`\beta`$, $`\tau=\beta+\beta^{-1}`$ and $`L=\log\beta`$. The unsigned binary endpoint matrix $`K`$ counts incoming coplanar perpendiculars at fixed-field limiting density. Write $`c(1)`$ for the one-line density at the unit ideal. We determine the gap below its highest possible normalized eigenvalue, exhibit bounded Salem families on opposite sides of that gap, and compute the contribution of odd ramification to the actual unit-index period. The scalar mass of the principal normal can lose a quadratic factor in the degree. Its contribution to the automorphic lower bound loses only a linear factor per large odd ramified prime. [Two-line block approximation TN1, TN7, TN9–10](two-normal-lines-carry-the-principal-coplanar-density.md). [One-line density and incidence count CR6, CR9](counting-coplanar-returns-from-every-binary-label.md).

## An isolated top eigenvalue and a finite list above each threshold

Put $`B_0=\mathrm{par}(\tau+2)`$, where $`\mathrm{par}`$ records valuations odd modulo two. For any integral ideal define
```math
 f(\mathfrak q)=c(\mathfrak q)/c(1)
   =\prod_{\mathfrak p^e\parallel\mathfrak q}
       \frac{2(N\mathfrak p)^{-2e}}{1+(N\mathfrak p)^{-2}},
 \qquad b=f(B_0).                                                     \tag{AG1}
```
A squarefree ideal will also denote its set of prime divisors. In the TN9 approximation to $`K/c(1)`$, each nonempty block has exactly one positive eigenvalue. For some split ideal $`\mathfrak s`$ and some squarefree ramified ideal $`A`$, it equals
```math
       f(\mathfrak s)\bigl(f(A)+f(A\mathbin{\triangle}B_0)\bigr).
                                                                        \tag{AG2}
```
Indeed the two lines have normal generators $`n`$ and $`(1+\beta)n`$. Their primitive ideals have the same split exponents, since the principal ideal $`(1+\beta)`$ is fixed by conjugation. Primitivity removes all inert exponents and reduces ramified ones modulo two. The norm of $`1+\beta`$ is $`\tau+2`$, and the valuation of this norm at a ramified base prime equals the valuation upstairs. This gives the stated symmetric difference. The TN9 uniform average is a rank-one projection, with coefficient equal to the sum of the two intensities.

A block with a unit line is a singleton, with eigenvalue $`1+b`$. Every other eigenvalue is at most
```math
                  \min\{4/5,\ 2/5+(5/2)b\}.                          \tag{AG3}
```
A nonunit factor of $`f`$ is at most $`2/5`$ (the maximum occurs at residue size two). If $`\mathfrak s\ne1`$, write the sum of the two ramified factors as $`f(A\setminus B_0)(u+v)`$ where $`uv=b`$ and $`u,v\le1`$. Thus the eigenvalue is at most $`(2/5)(1+b)`$. If $`\mathfrak s=1`$ and neither ramified ideal is empty, both factors lie in $`[0,2/5]`$ and their product is at most $`b`$. For $`b<(2/5)^2`$ the largest possible sum is $`2/5+(5/2)b`$, and in all cases it is at most $`4/5`$. This also proves the claimed bound when a block is absent.

If a timelike unit normal is possible anywhere, CR9 gives exactly $`|\mathcal S|`$ incidences of its primitive ideal on the full packet. Here $`\mathcal S`$ is the group of totally positive relative norms with even finite valuations, modulo base squares. The multiplicity of $`1+b`$ equals $`|\mathcal S|`$ for $`B_0\ne1`$, or $`|\mathcal S|/2`$ for $`B_0=1`$, since a top block uses respectively one or two such incidences. If no unit normal exists, (AG3) holds on the entire packet. For bounded Salem numbers, the min–max principle transfers both the multiplicity of the isolated band and the complementary bound to the actual matrix, up to an additive error $`O_B(\exp[-c d/(L\log^{26}(6d))])`$ in normalized eigenvalues. Indeed the row estimate in the proof of TN10 bounds the absolute norm of the omitted positive matrix on the $`c(1)`$ scale. This fixed-field density assertion requires no limiting hypothesis on $`D^{1/d}`$.

More generally fix $`a>0`$. Every block eigenvalue at least $`a`$ belongs to a finite list of rational affine functions of $`b`$, independent of the field. Call the larger branch $`f(\mathfrak s)f(A)`$. It is at least $`a/2`$. Since each local factor in (AG1) is at most $`(N\mathfrak p)^{-e}`$, the integer $`N(\mathfrak s A)`$ is at most $`2/a`$. The other branch equals $`f(\mathfrak s)b f(A\setminus B_0)^2/f(A)`$. The possible local norms and exponents of these three bounded ideals give a finite explicit list.

## Salem families realizing the two ends of the gap

Take $`F_0(X)=X^3-X-1`$, $`F_0^*(X)=1-X^2-X^3`$. In the positive-sign family $`X^mF_0+F_0^*`$, for large $`m\equiv2\bmod360`$ the only cyclotomic factor is $`X+1`$. The Salem factor takes value $`-1`$ at one. Hence $`\lambda-1`$ is a unit, where $`\lambda=\beta^j`$ is the Salem generator. Its divisor $`\beta-1`$ is a unit too. By TN1 the principal target itself realizes the top eigenvalue of the block approximation. The even trace degrees $`(m+2)/2`$ are unbounded. [Cyclotomic orders and signs for the plastic seed](short-period-groups-of-salem-automorphisms.md).

For a family with no unit normal at any target, take $`u=2+\sqrt3`$ and the rational norm of
```math
                X^m(X-u)+1-uX
```
from $`\mathbb Q(\sqrt3)`$. For large $`m`$ it has a single exterior root $`\lambda_m>1`$, tending to $`u`$. In the primary polynomial, shrink the second summand by a factor less than one: on the circle the two unscaled summands have the same modulus, and the first has only one exterior root. Passage to the limit gives at most one, and the opposite signs at one and at large positive arguments give one. The convergence to $`u`$ follows by testing points on either side of $`u`$ in $`(1,\infty)`$. For the other embedding, $`0<u'<1`$ and $`|z-u'|>|1-u'z|`$ at $`|z|>1`$, so its polynomial has no exterior root. The rational norm polynomial is monic reciprocal with constant one. Its real exterior root must have the unique interior root $`\lambda_m^{-1}`$ among its conjugates by the unit norm; all the others are on the circle. These roots give unbounded degrees, since $`\lambda_m\ne u`$ and their limit is $`u`$. The identity $`u=(\lambda_m^{m+1}+1)/(\lambda_m^m+\lambda_m)`$ is invariant under inversion. Thus the trace field contains $`\mathbb Q(\sqrt3)`$ and its degree is even.

A unit normal would give a timelike $`n`$ and a fractional base ideal $`\mathfrak b`$ with $`(N_{E/F} n)\mathfrak b^2=1`$. The norm to $`\mathbb Q`$ of $`N_{E/F}n`$ is a **negative rational square**, since just one place is timelike. Transitivity of norm would make $`-1`$ a rational norm from $`\mathbb Q(\sqrt3)`$ after division by a rational square. But $`x^2+z^2=3y^2`$ has no nonzero primitive integer solution by reduction modulo three and descent. Hence on this entire family the top of the true spectrum is at most $`4/5+o(1)`$ in units of $`c(1)`$.

For a quantitative loss on the principal coordinate use
```math
     G_m=X^m F_0-F_0^*,\qquad m=7+6p,\qquad
            p\equiv59\bmod120\quad\text{prime}.                       \tag{AG4}
```
Here $`m\equiv1\bmod360`$. The finite cyclotomic list for the negative-sign family gives precisely $`C=(X-1)(X+1)(X^2+X+1)`$ for large $`m`$, with simple roots. The remaining factor $`H_m`$ is Salem of even trace degree $`d=(m-1)/2=3(p+1)`$. Differentiation at the two real roots of $`C`$ gives
```math
                  H_m(1)=-p,\qquad H_m(-1)=3p+4.                    \tag{AG5}
```
The Salem numbers tend to the plastic number. The absolute norms of $`\tau_\lambda-2,\tau_\lambda+2`$, for $`\tau_\lambda=\lambda+\lambda^{-1}`$, are respectively $`p,3p+4`$. The latter is five modulo eight, so $`j`$ in $`\lambda=\beta^j`$ is odd: an even exponent makes $`\tau_\lambda+2`$ a square in the base field. For odd $`j`$, the elements $`\beta^{-(j-1)/2}(1\pm\beta^j)/(1\pm\beta)`$ are integral and invariant under inversion. Squaring gives $`(\tau_\lambda\pm2)/(\tau\pm2)`$ with matching signs. Thus $`\mathrm{par}(\tau-2)`$ is one degree-one prime of norm $`p`$, also dividing $`\mathrm{par}(\tau^2-4)`$ since $`p\nmid3p+4`$. The relative discriminant is odd; its ramified primes are exactly $`\mathfrak q_0=\mathrm{par}(\tau^2-4)`$, by the odd local quadratic discriminant test. If $`R=N\mathfrak q_0`$, then
```math
 p\le R\le p(3p+4),\qquad
 \frac{2}{p^2+1}\le \frac{c_*(O_E)}{c(1)}
                     \le \frac{4}{p^2+1}.                              \tag{AG6}
```
Here $`c_*`$ is the sum for the two lines; TN7 transfers the estimate to the entire principal density with relative error tending to zero. One may also impose $`p\equiv1\bmod49`$ by the Chinese remainder theorem and Dirichlet. Then $`3p+4\equiv7\bmod49`$ gives precisely one prime above seven occurring in $`(\tau_\lambda+2)`$, of exponent and residue degree one. The same holds for $`(\tau+2)`$ at that prime by the integral-square formula. In particular $`\beta`$ reduces to $`-1`$ in the ramified extension there. [Negative sign and the exact torsion list](changing-the-sign-of-the-first-exponential-salem-period.md#how-often-the-later-period-is-needed).

## The odd ramified unit row in the automorphic period

Use the literal binary seed of SC7 at an odd ramified place. Write $`E_v=F_v(\theta)`$, $`\theta^2=\pi u`$ for a unit $`u`$, $`q=|k|`$ for the residue cardinality, and $`\chi`$ for its quadratic character, extended by zero. On the integer lattice the binary function is $`\phi(x+y\theta)=\chi(\bar x)`$ and it vanishes off that lattice. Normalize the relative scalar compact $`K_v=\mathrm{SL}_2(O)`$ to Haar mass one. At **every** binary unit $`a`$ the following is an equality:
```math
 U_q=\int_{K_v}|(\omega(k)\phi)(a)|^2\,dk
     =\frac{1-(1+\chi(-1))/q}{q+1}.                                  \tag{AG7}
```
In the polar Fourier transform the first coordinate lies in $`\pi^{-1}O^\times`$ and the second in $`\pi^{-1}O`$. Consequently outside $`K_0(\pi)`$, where the bottom-left entry is a unit, the integral upper-unipotent/diagonal/Weyl factorization gives zero on integral inputs. The right upper unipotent fixes the seed; the left one merely contributes a phase. On $`K_0(\pi)`$ use the right cosets of $`K_0(\pi^2)`$, a line stabilizer, with representatives lower unipotents of parameter $`\pi t`$, $`t\in k`$. Fourier conjugation multiplies the finite first-coordinate transform by $`\bar\psi(c t b^2)`$ at its nonzero residue frequency $`b`$. The second coordinate makes no contribution to this phase since $`\pi t\cdot\pi uY^2`$ is integral; its inverse transform is the original integral indicator. Up to unit phase, unitary finite Fourier inversion gives a value of modulus
```math
 q^{-1/2}\left|\sum_{b\in k^\times}
             \chi(b)\bar\psi(c t b^2+c' a_0 b)\right|,
```
where $`a_0\ne0`$ is the first-coordinate residue of $`a`$ and $`c,c'`$ are nonzero. Averaging its square over $`t`$ keeps pairs $`b'=b`$ and $`b'=-b`$. The diagonal contributes $`(q-1)/q`$ and the latter sum is $`-\chi(-1)/q`$. The mass of $`K_0(\pi)`$ is $`1/(q+1)`$, proving (AG7). On this whole subgroup the translates have integral support. The original seed, of modulus one on the units, is used for point evaluations. The normalized matrix coefficient for the convolution has its SC7 eigenvalue $`2/(q^2-1)`$. Their ratio is $`\tfrac12(q-1)(1-(1+\chi(-1))/q)`$. [Binary Fourier support, compact eigenvalue and tree multiplier SC1–SC2, SC7](split-quaternion-comparison-with-the-binary-compact-gram.md).

## Uniform global comparison on the plastic progression

Let $`\mathcal B_{\rm aut}`$ be the exact positive right-hand side of (SF9), with the actual principal coordinate norm $`\mu_1`$ and scalar Rallis operator $`\mathcal R`$. Along (AG4), for all sufficiently large primes in the progression, with an absolute implied constant,
```math
 \frac{\mathcal B_{\rm aut}}{16^d c(1)}
 \gg R^{-1}\prod_{v\mid\mathfrak q_0}
 \frac{(1-q_v^{-1})^2}{(1+q_v^{-1})^2}
              \left(1-\frac{1+\chi_v(-1)}{q_v}\right),\qquad
 \frac{\mathcal B_{\rm aut}}{16^d c(\mathfrak q_0)}\gg p.             \tag{AG8}
```
This is a lower bound for the calibrated physical tube energy at every radius at least one. The second scale uses the density of the first specific principal normal.

We first control the other Euler and compact factors uniformly. For the trace fields of this family the number of primes of any given residue size $`q`$ is $`O(\sqrt q)`$ with absolute constant. Indeed, at any rational prime the reduction of $`F_0`$ is coprime to $`F_0^*`$: their sum is $`-X(X+1)`$ and neither zero nor minus one is a root of $`F_0`$. The multiplicity of any reduced nonzero root of $`G_m`$ is at most seven, as
```math
 X F_0^*G_m'-X(F_0^*)'G_m=X^m W,\qquad
 W=m F_0 F_0^*+X(F_0' F_0^*-F_0(F_0^*)').
```
The polynomial $`W`$ has degree at most six and is nonzero at any simple root of $`F_0`$. One exists in every characteristic: two and three give separable cubics, and the two formal derivatives rule out a triple root elsewhere. The gcd bound for $`G_m`$ against $`X^s-1`$ has degree $`O(\sqrt s)`$ in every characteristic. For the minus sign the same proof uses $`F_0^k X^r-(F_0^*)^k`$ after reducing $`km`$ modulo $`s`$, with multiplication by a monomial to clear negative powers. Coprimality excludes a zero polynomial. A prime of the trace field of norm $`q`$ has a place above it where $`\lambda`$ reduces to a root of $`X^{q-1}-1`$ or $`X^{q+1}-1`$, since the two roots above its residue trace are reciprocal. Count the embeddings into an algebraic closure of the rational local field: different primes give disjoint sets of embeddings and the reductions of all images occur, with multiplicity, in $`H_m`$. The gcd bound times the multiplicity bound therefore proves the assertion, also when the power order is nonmaximal. In particular $`\zeta_F(2)=O(1)`$, $`\sum_{v\mid2}q_v^{-1}=O(1)`$, and the number of primes of bounded norm is uniformly bounded. [The characteristic-independent short-period gcd bound](short-period-groups-of-salem-automorphisms.md#a-bound-in-each-characteristic-and-irreducibility).

For the numerator of (SF9) retain only the principal unit-index Fourier row on integral-support branches. Use all odd unramified places, the groups $`K_0(\pi)`$ at odd ramified places, and the dyadic groups $`K_0(\pi^{2e})`$, $`e=v(2)`$, deepened two digits if $`q<32`$. On the dyadic branches the quaternion function remains the indicator of $`2M`$ up to phase: integral uppers fix it, diagonal units preserve it, and lower unipotents with parameter divisible by four fix it by Fourier conjugation on the dual lattice $`(1/2)M`$. The quaternion function is spherical at every odd place. On these branches both binary and quaternion supports are integral; a nonconstant quaternion frequency is divisible by four. Both nonzero frequencies are totally positive, and the geometric mean of positive vectors is superadditive, so at unit index one the quaternion frequency must be zero. The binary unit orbit is the single principal coset; its squared orbital coefficient is the squared value on a unit idèle, because the compact norm-one equivariance persists under the Weil action. Horizontal Parseval on the embedded principal cusp, retaining these branches with their actual Haar measures, is a lower bound for the full genus-mean coordinate itself. Unit rescaling permutes the sheets of each selected group; equivalently one unfolds the unit translates after summing over these sheets as in FSH1. More explicitly, if $`w_v`$ is the dyadic Haar mass times conditional squared unit value, horizontal Parseval gives
```math
 L\mu_1\ge
 \frac{2\pi^d J_d(D^{-1/d})}{D^2\zeta_F(2)}
       \prod_{v\mid2}w_v\prod_{v\mid\mathfrak q_0}U_{q_v}.
```
Here the original probability weights are included once, and the real factor of two is the one in (FSH1). [Principal cusp normalization and real factor FSH1–FSH5](two-torsion-in-the-first-cusp-frequency.md). [Dyadic unit averages under the integral-support restriction](sharp-period-scale-from-the-dyadic-weil-action.md#a-matching-lower-bound-on-unit-index-rows).

The dyadic Haar mass and squared value together cost at most a constant times $`4^d`$ in the denominator: the local factor is at least $`q^{-2e}(1-O(1/q))`$ for $`q\ge32`$ (using the explicit lower fraction from the unit norm integral), and the finitely many places of smaller norm have a uniform positive additional factor. The embedded-height gamma cutoff costs a bounded factor. In detail its ratio to the unrestricted gamma integral is the probability $`\prod_{i=1}^d X_i>(4\pi)^d/D`$ for independent gamma variables of shape two and scale one. Since $`\mathbb E X_i^{-1}=1`$, Markov bounds the excluded probability by $`(4\pi)^d/D`$, exponentially small by the totally real bound $`D\ge58.6^d e^{-70}`$. Thus (FSH1), with $`\int_0^\infty t e^{-4\pi t}dt=(4\pi)^{-2}`$, gives
```math
 L\mu_1\gg D^{-2}(64\pi)^{-d}\prod_{v\mid\mathfrak q_0}U_{q_v}.
                                                                        \tag{AG9}
```
[Gamma integral EC3](covariance-outside-the-unit-return-sector.md). [Unconditional totally real discriminant bound LF11 and following](relative-lvalue-damping.md).

For the denominator, the good spherical norms have logarithms $`O(q^{-2})`$. At relatively unramified dyadics the compact scalar norm is at most $`q^{-2e}/(1-q^{-1})`$ and the additional split-quaternion multiplier is $`1+O(1/q)`$. At odd ramified places use (SC7) and the upper multiplier in (SC1). All dyadics here are relatively unramified. This gives
```math
 \|\mathcal R\|\ll4^{-d}\prod_{v\mid\mathfrak q_0}
       \frac{2(1+q_v^{-1})^2}{(q_v^2-1)(1-q_v^{-1})}.
```
For the physical volume, QD3–4 give the unit spinor classes on every quaternion lattice. At each odd ramified place, reflection in $`\theta`$ preserves the binary lattice because its polar pairings are divisible by $`\pi`$ and its norm has valuation one. Composing with reflection in a quaternion unit vector gives a proper integral rotation of odd spinor valuation. This doubles the unit-class image, introducing the factor $`1/2`$ in QD3 at **each** such place. The lattice in the finite-split model is maximal, the relatively unramified Spin compact has factor one and the ramified Spin factor is at most twice the orthogonal factor $`1/2`$ of QD5. In QD6 the relative-discriminant contribution is $`R^{5/2}`$; in QP4 it is $`R^{-1/2}`$. Keeping these terms in PN7, with $`\rho_{\mathfrak m}\le1`$ and the remaining Euler products bounded by fixed powers of $`\zeta_F(2)`$, yields
```math
 \frac{\kappa_6\sigma^2 V_{\rm tgt}}{m V_{\rm src}}
 \ll \left(\frac{3}{512\pi^3}\right)^d R^2
                \prod_{v\mid\mathfrak q_0}\frac12 .
```
[Physical source, mass, and archimedean constants PN2, PN7](direct-probability-norm-budget.md). [Spinor index and lattice volume QD3–QD6](quaternion-marked-density.md). [Exact signed-period lower inequality SF9](the-full-signed-principal-period-at-growing-discriminant.md#lower-bound-from-the-same-principal-period).

Substitution in (SF9), using (AG7) and the explicit $`c(1)`$ in CR6, proves the first inequality of (AG8). On dividing by $`f(\mathfrak q_0)`$ the local factors become
```math
 \frac{q^2+1}{2q}\,
 \frac{(1-q^{-1})^2}{(1+q^{-1})^2}
 \left(1-\frac{1+\chi(-1)}q\right).
```
They are at least one for $`q\ge11`$, and positive for every odd $`q`$. The number with $`q<11`$ is bounded. The distinguished prime of norm $`p`$ contributes asymptotically $`p/2`$, proving the second inequality.

If in addition the signed comparisons (SF11) and (SP2) apply along a subsequence with growing root discriminant, then its principal minimizer satisfies $`2\sum_i c(\mathfrak q_i)\|P_i e(g_*)\|^2\gg \mathcal B_{\rm aut}`$. Thus whenever the second normal projection vanishes, (AG8) forces $`\|P_0 e(g_*)\|^2\gg p\,16^d`$ there. This last implication uses the growing-root-discriminant hypothesis; the construction and the lower bounds (AG6)–(AG9) hold without that hypothesis. [Comparison with both finite normal projections](two-compact-projections-of-the-signed-principal-period.md).
