# A mixed squareclass in the physical inverse period

Let $`E/F`$, $`d`$, $`D`$, $`R`$, $`M`$, $`S`$ and $`\mathcal E_{\rm inv}`$ have the normalizations of (PR2) and (MB3). In particular $`F`$ has even degree, the quaternion algebra is split at every finite prime, the dyadic places are absolutely unramified and relatively unramified or split, and the generating Salem number has a fixed ceiling $`B`$. Assume
```math
                       5\notin N_{E/F}(E^\times).
```
The first mixed Fourier row then adds a positive summand in the **same inverse-energy test** as the calibrated pure squareclasses. Its relative size is $`25^{-d}M^{-2}R^{-3}\exp(o_B(d))`$. We give the local factors, and a lower bound on the error in approximating the unit test vector by vectors of bounded propagation. When the root discriminant grows, the error already exceeds the new summand in squared norm.

For an odd relatively ramified prime write $`q`$ for its residue size, $`k`$ for its residue field, $`\chi`$ for the quadratic character and $`N_q=q(q^2-1)`$. Set
```math
 \omega_q =
 \begin{cases}
  1/N_q,&\chi(-1)=-1,
  \\ 1/(N_q+2/Z_q),&\chi(-1)=1,
 \end{cases}\qquad
 Z_q=\sum_{t\in k^\times\setminus\{1,-1\}}
      \frac{1}{N_q+q^2\mathbf1_{\{t^2=5\}}}.                         \tag{MI1}
```
Only the even-parity case uses $`Z_q`$, and then $`q\ge5`$. At a good odd prime put $`r_v=\epsilon_v q_v^{-2}`$ with $`\epsilon_v=1`$ for split and $`-1`$ for inert. Define
```math
 \Delta_5=\frac{25^{-d}}{M^2}
       \prod_{v\mid\mathfrak d_{E/F}}\omega_{q_v}
       \prod_{\substack{v\mid5\\v\ {\rm good}}}
         \left(\sum_{j=0}^{v(5)} r_v^j\right)^{-1}.                    \tag{MI2}
```
Write $`C_{\rm pure}`$ for the sum of (CU6) with its allowed (PR2) radical term, counted once. At sufficiently large $`d`$ the actual inverse energy satisfies, for some absolute $`c>0`$,
```math
 \frac{\mathcal E_{\rm inv}}{8S/3}\ \ge
             \ (1-O_B(e^{-cd}))(C_{\rm pure}+\Delta_5).                 \tag{MI3}
```
One can keep just $`1+\rho`$ from (PR2) in $`C_{\rm pure}`$. The prime progression (AG4) with $`p\equiv1\bmod49`$ meets the hypotheses. Its degree-one ramified prime over seven excludes the norm of five, whose reduction is nonsquare. Its dyadic unramifiedness follows from the squarefreeness argument in (LP11). [Physical inverse normalization and pure tests PR2–PR4](the-physical-period-at-the-second-ramified-index.md). [Split-ideal rows CU3–CU6](conjugation-and-the-split-ideal-rows-of-the-principal-period.md). [First mixed band MB1–MB3](the-first-mixed-fourier-band-of-the-salem-genus-mean.md). [Ramified prime AG5](arithmetic-gaps-in-the-spectrum-of-coplanar-returns.md). [Dyadic hypotheses on this progression LP11](local-factors-and-angles-of-the-two-salem-projections.md#the-first-projection-in-the-actual-period-minimizer).

## An integral test retaining the mixed vectors

At an odd ramified place use the five nonsingular residue coordinates $`(t,Z)\in k\oplus M_2(k)`$ of the adjacent compact, with form $`t^2+\det Z`$. The literal seed on the integral lattice is $`\chi(t)`$, extended by zero at $`t=0`$. The Weyl sheet of (WF2) requires $`Z=0`$ modulo the uniformizer. A quaternion vector of physical norm four has unit determinant here, so that sheet kills every such vector. Instead use linear combinations of lower unipotents of the adjacent compact. They give profiles $`f(t)`$ independent of $`Z`$, with the original integral support and full radical indicator.

Indeed the finite Fourier transform sends $`\chi(t)`$ to a scalar multiple of $`\chi(s)`$ times the delta function at the zero dual quaternion vector. Upper unipotents in these Fourier coordinates multiply by $`\psi_k(c s^2)`$. Fourier inversion in $`c\in k`$ separates all nonzero squares. Undoing the finite Fourier transform gives exactly all parity-$`\chi(-1)`$ functions on $`k`$ with zero additive mean. Impose $`f(0)=0`$ and $`f(1)=1`$. In odd parity take $`f`$ supported on $`\{1,-1\}`$. In even parity take, for $`t\ne0,\pm1`$,
```math
     w_t=N_q+q^2\mathbf1_{\{t^2=5\}},\qquad
                      f(t)=-2/(Z_qw_t).
```
These coefficients have the required mean and parity. All translates commute with the norm-one torus, preserving its original character. On the two scalar residues of a norm-one binary point the profile agrees with the literal seed. On the whole integral norm-four quaternion shell it is constant in the quaternion coordinate. This holds on each local auxiliary lattice after the same local isometry used for the quaternion genus mean. [Adjacent integral model OR2](odd-ramified-ranks-of-the-minimizing-salem-period.md#a-finite-fourier-transform-that-preserves-the-integral-lattice-model). [Precise measures WF2](the-unit-whittaker-fiber-at-every-odd-ramified-salem-place.md#the-adjacent-weyl-row-and-its-exact-gram).

For a nonzero $`t`$ there are $`w_t`$ solutions of $`\det Z=5-t^2`$. The nonzero determinant fiber has size $`N_q`$, and the zero fiber has size $`N_q+q^2`$. Each such residue cell has fiber mass $`q^{-9/2}`$ by the unit derivative in $`t`$, including when the residue characteristic is five. Singular residue cells have zero test value. If $`w`$ denotes the corresponding scalar Whittaker test, polarization of (WF2) and $`\|\Psi\|^2=q^{-1/2}(1-q^{-1})`$ give
```math
    \langle A_v w,w\rangle_{\mathcal H_5}
         =\frac{\sum_{t\ne0} w_t |f(t)|^2}{q^4(1-q^{-1})}.
```
Dividing its reciprocal by the tested unit-fiber factor $`q^4(1-q^{-1})/2`$ gives (MI1), since $`w_{\pm1}=N_q`$. The even-parity profile minimizes the displayed sum among the univariate profiles with these endpoint and vanishing conditions, by weighted Cauchy–Schwarz. For any residue size the ratio $`q^3\omega_q`$ is bounded above and below by absolute positive constants, and equals $`1+O(1/q)`$. This computation concerns a choice of local scalar test.

There is also an upper bound for the local point test over **all** finite linear combinations of modular translates, as in (RW1), at a point with binary norm one and quaternion norm four. For each $`t=\pm1`$ there are $`N_q`$ smooth residue cells with $`\det Z=4`$. Every translate has the same value on all lifts of the $`t=1`$ cells within the fixed norm fiber, and has $`\chi(-1)`$ times this value on the $`t=-1`$ cells. To see this, use Iwasawa decomposition relative to the adjacent compact, discarding a left unipotent since it has constant phase on the fiber. In $`m(\pi^l)k'`$ a negative $`l`$ gives zero, since the quaternion vector is primitive and the adjacent compact preserves integral support. For positive $`l`$ the finite model is evaluated at its origin. At $`l=0`$ the translate factors through the five residue coordinates and is independent of the integral radical coordinate. The quaternion isometries $`Z\mapsto gZ`$ for $`g\in\mathrm{SL}_2(O)`$ commute with modular operators and preserve the seed; their reductions act transitively on all $`Z`$ of determinant four. Multiplying the binary component by $`-1`$ supplies the parity. The fiber mass of these cells alone therefore bounds its point-value ratio, relative to (WF2), by $`1/N_q`$. In odd parity (MI1) attains the exact local supremum. In even parity its ratio to this upper bound tends to one with error $`O(1/q)`$. This upper bound concerns the mixed point functional on the specified local orbit; further global frequencies can have different evaluations.

The test costs only a fixed power of $`q`$ in Whittaker norm. Fourier separation above writes its normalized finite transform using at most $`q`$ phases. The unnormalized Gauss transform of $`\chi`$ has modulus $`\sqrt q`$ off zero, while $`\max_t|f(t)|\le2`$. Finite Fourier inversion therefore gives total coefficient absolute sum $`O(q^2)`$. Each group representative is in the adjacent compact and has a coset-evaluation test of norm at most $`q^{O(1)}`$, by the congruence calculation following (PR3). The unipotent character at five is still trivial on the relevant integral stabilizers. The raw Gram above is comparable to $`1/q`$, so division by the modeled square-root norm costs at most $`q^{O(1)}`$ as well.

## Measuring disjoint squareclasses on one physical form

Take the index five at the identity odd diagonal, the new tests at ramified primes, spherical identity sheets elsewhere away from two, and the same transported dyadic compact as in (DI4). Each initial test has integral binary support and the quaternion vector belongs to $`2M_i`$ globally for each auxiliary lattice $`M_i`$. The archimedean binary integral kills nonpositive indices. The hypothesis excludes a pure binary term. Equation (MB1) leaves exactly binary norm one and quaternion norm four. For the first factor only the principal compact torus coset contributes. Its character cancels as for the unit row, and the two real components supply the same factor two. For the second, averaging over the proper quaternion genus gives $`1/M`$ by (MB3); the spherical quaternion seed is constant on the retained vectors, also on each of the transported dyadic sheets. Thus the mixed coefficient uses the *same* dyadic matrix-valued evaluation as the calibrated unit row, and its real Fourier exponential is evaluated at five. The local factors (MI1) compare its normalized ramified evaluations to the unit ones. [Dyadic compact integration DI2–DI5](the-exact-dyadic-tangent-weight-in-the-principal-inverse-period.md#the-fractional-cusp-after-the-dilation). [Orbit signs and genus mean MB3–MB5](the-first-mixed-fourier-band-of-the-salem-genus-mean.md).

At a good prime let $`a=v(5)`$. The physical identity diagonal is position $`i=\lfloor a/2\rfloor`$ in the spherical half-line for the Whittaker character at five. In fact the allowed diagonal exponents start at $`-\lfloor a/2\rfloor`$; the middle cosets of (GW3) give endpoint diagonal entry $`-1`$ for even $`a`$ and zero for odd $`a`$. With $`\delta=a-2i`$, the diagonal Green value (CU3) at position $`i`$ is $`(1-r_v^{2i+1+\delta})/(1-r_v)`$. This is the **squared** norm of the transported identity-row functional. Its reciprocal gives the factor in (MI2), including ramification of five in $`F/\mathbb Q`$. At all other good primes the factor is one. The unused tail of the product has no index-five correction. [Boundary recurrence GW3–GW4](the-good-spherical-factors-in-the-principal-inverse-period.md#a-single-spherical-place). [Both endpoint Green functions CU3](conjugation-and-the-split-ideal-rows-of-the-principal-period.md).

Apply (WF6) to the single physical form carrying the inverse square roots on their positive ranges. In addition to its existing row map take the index-five row normalized by its own modeled transported norm. All the other rational indices are relative norms, even after multiplication by a rational square. Five remains outside that group. After any bounded propagation the new block is therefore horizontally orthogonal to every previous block in each common ordinary cusp; inequivalent high cusps are disjoint. Within the new block, distinct diagonal exponents give distinct effective ideals, and compact right sheets have the quotient Haar measure of (WF6). Consequently the leading operator norm for the *combined* evaluation is one by the Bessel bound and the individual block normalization. This is where nonnorm five is used in the inverse metric in addition to its use for the coefficient.

For the cutoff use the proof of (CU6) and (PR4) with $`X=Y=V=(11/10)^d`$. The new adjacent-compact tests have bounded initial tree radius at each ramified prime; an extra factor $`R^{O(1)}`$ in a common height bound is harmless. The physical truncation error for the combined norm is at most $`X^{-1/1024}R^{O(1)}C^{s}\zeta_F(3/2)^{O(1)}`$ together with the radical-test error of (PR4), where $`s`$ is the number of odd ramified primes. This follows by applying the two truncations of (WF6) to the normalized tests; (CU6) controls the pure-block synthesis norm independently of its size. The local cost estimate above handles the additional block, and the good factors at five contribute at most $`\prod_v(1-q_v^{-2})^{-O(1)}`$. These errors are relative to the physical norm itself. The horizontal measure at the new initial row has the same dyadic diagonal as the unit row; the ramified quotient measures are already in its modeled Gram. Substituting $`v_j=5y_j`$ in the weight-three archimedean integral gives $`25^{-d}`$. The fraction omitted from its gamma integral is bounded by $`(5\pi)^dR^{O(1)}X^2\max(V,bY^2)/D`$ using the inverse first moment as in (PR4), where $`b\le R`$. The bound for the other blocks is no larger with the common scaled cutoff. For large $`d`$ the unconditional totally real discriminant bound $`D^{1/d}\ge58`$ and the bounds $`\log R+s+\log\zeta_F(3/2)=o_B(d)`$ make all these relative errors exponentially small. Restoring the common (WF1) constants proves (MI3). [Two-sided physical row transfer WF4–WF6](the-unit-whittaker-fiber-at-every-odd-ramified-salem-place.md#truncation-on-the-actual-adelic-horoballs). [Discriminant lower bound and common heights GW7](the-good-spherical-factors-in-the-principal-inverse-period.md#retaining-finitely-many-shifted-cusp-rows).

For example the local configuration $`F=\mathbb Q(\sqrt{29})`$, $`\tau=(5+\sqrt{29})/2`$ in (PR9) has ramified primes of sizes 7 and 13. The former excludes norm five. One gets $`\omega_7=1/336`$ and $`\omega_{13}=5/13104`$ since five is nonsquare modulo 13. Five splits in $`F`$ and both primes are inert in $`E`$: at each, $`\tau\equiv\pm1`$ and $`\tau^2-4\equiv2\bmod5`$. Thus $`M^2\Delta_5=5/(336\cdot13104\cdot576)`$. This checks the finite factors at fixed degree; the error estimate in (MI3) is for large degree.

The following PARI/GP check obtains the two ramified factors directly from all two-by-two matrices, without using the determinant-fiber formula.
```gp
mixed(q) = {
  my(counts=vector(q), n, z);
  forvec(Z=vector(4,i,[0,q-1]), counts[lift(Mod(Z[1]*Z[4]-Z[2]*Z[3],q))+1]++);
  n=counts[lift(Mod(4,q))+1];
  if(q%4==3, return(1/n));
  z=sum(t=2,q-2,1/counts[lift(Mod(5-t^2,q))+1]);
  1/(n+2/z)
};
if(mixed(7)!=1/336 || mixed(13)!=5/13104, error("mixed fiber"));
```

## The accuracy available from bounded propagation

Suppose $`D^{1/d}\to\infty`$. There is always a good place of size $`q=D^{o(1)}`$. Indeed, if every prime above each odd rational prime $`p\le y`$ is relatively ramified, then
```math
             d\sum_{3\le p\le y}\log p\ \le\ \log D+\log R,
             \qquad p\ {\rm prime}.
```
For each such $`p`$, write $`f_v`$ for its residue degrees in $`F`$. The nilradical of $`O_F/p`$ has dimension $`d-\sum_{v\mid p}f_v`$ and is in the radical of the reduced trace pairing, since multiplication by a nilpotent has trace zero. Hence $`v_p(D)\ge d-\sum f_v`$. The remaining contributions $`f_v\log p`$ occur in $`\log R`$ under the stated ramification assumption. Since $`\sum_{p\le y}\log p\gg y`$, there must be a good place above $`p\le C_B(1+\log(D^{1/d}))`$. The elementary prime bound follows, for example, by bounding the central binomial coefficient at $`2n`$ by $`\mathrm{lcm}(1,\ldots,2n)`$ and deleting the higher prime powers, which contribute $`O(\sqrt n\log^2(2n))`$ to its logarithm. Now $`q\le p^d=D^{o(1)}`$.

The relative contribution is $`\Delta_5=D^{-3+o(1)}`$ by (MI1)–(MI2) and the formula for $`M`$. In the unit-row model the squared error of **any** approximation of the unit square-root profile by vectors supported at ideal norm at most $`X`$ is at least
```math
               c\,\frac{q^{-4}X^{-4}}{1+\log X}\qquad(X\ge1) .          \tag{MI4}
```
Here all the other factors of the transported unit functional have been normalized to norm one. The cutoff refers to the good spherical shifts of (GW5).

To prove it, write $`r=\epsilon q^{-2}`$ and $`c_j=4^{-j}\binom{2j}{j}`$. On the full line the convolution kernel of $`B^{-1/2}`$ at displacement $`j\ge0`$ is
```math
     b_j=\sqrt{1+r}\sum_{l\ge0}c_{j+l}c_l\,r^{j+2l}.
```
This follows by expanding the two factors of $`|1-r e^{i\theta}|^{-1}`$. Odd reflection across $`-1/2`$ gives coefficient $`b_j-b_{j+1}`$ at position $`j`$ of the unit half-line profile $`B^{-1/2}e_0`$. For positive $`r`$, $`0\le b_{j+1}\le r b_j`$; for negative $`r`$ the two signs alternate. Consequently the coefficient has absolute value at least $`c|r|^j/\sqrt{j+1}`$ with an absolute constant, by the central binomial bound. With $`j=1+\lfloor\log_q X\rfloor`$ this coordinate is outside the cutoff, proving (MI4).

A common high-region test as in (GW5), at ideal radius $`X`$, uses $`\prod y_i>X^2/(4^dD)`$. Retaining any fixed positive fraction of the unit gamma integral on this region requires $`X^2\le C^d D`$: the normalized variables $`y_i`$ are independent gamma variables of shape two and rate $`4\pi`$, hence $`\mathbb E\prod y_i=(2\pi)^{-d}`$ and Markov's inequality applies. Thus (MI4) is at least $`D^{-2-o(1)}`$. Even the squared error of approximating the unit profile in this common finite-propagation scheme is larger than the new mixed main summand. This obstructs absorbing the error by a sharper norm estimate of that particular remainder. Its size gives no lower bound for the actual automorphic error or for the energy outside the tested rows. A comparison controlling the remainder's correlation with the physical form, or detecting larger contributions, is still needed for a Salem gap.
