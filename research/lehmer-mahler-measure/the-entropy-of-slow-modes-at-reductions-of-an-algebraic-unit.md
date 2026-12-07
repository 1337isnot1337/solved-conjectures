# The entropy of slow modes at reductions of an algebraic unit

Fix a nontorsion algebraic unit $`\alpha`$ with monic irreducible polynomial $`P`$ of degree $`d`$. Write $`H=\ln M(\alpha)>0`$ and count its $`u`$ unit-circle conjugates with both members of each complex pair. At any prime $`p`$ and root $`x`$ of $`P`$ modulo $`p`$, the additive walk on $`\mathbb F_p`$ chooses uniformly among the $`2n`$ signed jumps $`\pm x^j`$, $`0\le j<n`$, with multiplicity. Let $`N_{p,x}(\eta)`$ count its nonprincipal characters of normalized Laplacian eigenvalue at most $`\eta`$.

The rate can be defined on one fixed torus. Put $`K=\mathbb Q(\alpha)`$, $`O=\mathbb Z[\alpha]`$, and use the trace pairing on $`K_{\mathbb R}=K\otimes_{\mathbb Q}\mathbb R`$. Write $`O^\vee`$ for the trace dual, $`X=K_{\mathbb R}/O^\vee`$, $`Tz=\alpha z`$, and $`\varphi(z)=\cos(2\pi\mathop{\mathrm{Tr}}z)`$. For $`0\le s\le1`$ set

```math
 I_P(s)=H-\sup_{\nu:\ T_*\nu=\nu,\ \int\varphi\,d\nu\ge s} h_\nu(T),       \tag{1}
```

where the supremum is over invariant probability measures and entropy uses natural logarithms. For fixed $`0<\eta<1`$, $`n=\lceil C\ln p\rceil`$ and $`0<CH\le1`$, at every such reduction as $`p\to\infty`$,

```math
 \ln\frac{N_{p,x}(\eta)}p=-n I_P(1-\eta)+o_{P,C,\eta}(n).                \tag{2}
```

Here $`0<I_P(s)\le sH`$ for $`0<s<1`$, and $`I_P(s)\to H`$ as $`s\uparrow1`$. The exponent is independent of the choice of root over each prime. The endpoint calculation below gives the first-order behavior of $`H-I_P(1-\eta)`$ as $`\eta\downarrow0`$ after taking the prime limit.

## Coupling the finite characters to Haar measure

Let $`I=\ker(O\to\mathbb F_p,\ \alpha\mapsto x)`$. The cosets $`I^\vee/O^\vee`$ represent the characters of $`O/I`$. The coset indexed by $`h\in\mathbb F_p`$ has $`\mathop{\mathrm{Tr}}(z\alpha^j)\equiv hx^j/p\bmod1`$. Define

```math
 W_\sigma=\sum_{j=0}^{n-1}|\sigma\alpha|^j,\qquad
 V_n=\prod_\sigma W_\sigma\asymp_P n^u e^{nH},                           \tag{3}
```

and multiply each real coordinate or complex plane by its corresponding $`W_\sigma`$. The product in (3) counts complex planes twice. The scaled lattice $`I^\vee`$ has covolume $`\asymp_P V_n/p`$. Every nonzero $`z\in I^\vee`$ satisfies $`|N_{K/\mathbb Q}z|\gg_P 1/p`$. Indeed $`zI\subset O^\vee`$ by the ideal property. Choose a fixed integer $`b>0`$ with $`bO^\vee\subset O`$. Then $`bzI\subset O`$ has index $`p|N_{K/\mathbb Q}(bz)|\ge1`$. The product bound gives shortest scaled length $`\gg_P(V_n/p)^{1/d}`$. Minkowski's second theorem bounds the largest successive minimum and hence the covering radius by $`O_P((V_n/p)^{1/d})`$.

Round a Haar point of $`X`$ to the nearest point of $`I^\vee`$ in the scaled metric, modulo $`O^\vee`$. Translation by $`I^\vee`$ preserves the rule away from a null set, so the resulting $`h`$ is uniform. For the error lift $`z`$ the total circular distance of the first $`n`$ phases is at most $`\sum_\sigma W_\sigma|\sigma z|\ll_P (V_n/p)^{1/d}`$. This also bounds the total discrepancy for any Lipschitz function of the phase after multiplication by its Lipschitz constant. At $`CH<1`$ the error tends to zero. At $`CH=1`$ it is $`O_P(n^{u/d})=o(n)`$, since a nontorsion unit has an expanding conjugate. The normalized cosine averages thus differ by a deterministic $`o(1)`$.

## The large-deviation rate on the torus

Let $`m`$ be Haar probability on $`X`$. In the maximum of the archimedean coordinate norms, choose $`\epsilon>0`$ so small that $`(1+\|T\|)\epsilon`$ is below the shortest lattice length. The lifts of successive differences of points in an $`n`$-step Bowen ball then obey the exact linear recurrence $`v_{j+1}=Tv_j`$. In each coordinate the initial difference is bounded by $`\epsilon/\max(1,|\sigma\alpha|^{n-1})`$. Conversely these inequalities suffice for membership. Thus every such ball has Haar mass $`\asymp_P\epsilon^d e^{-(n-1)H}`$, uniformly in its center. In particular Haar is a weak Gibbs measure for the constant potential $`-H`$, and its metric entropy is $`H`$ by the local entropy formula. [Brin and Katok, *On local entropy*](https://doi.org/10.1007/BFb0061408)

The automorphism is Haar ergodic since multiplication by $`\alpha`$ has no finite orbit on the nonzero characters $`O`$. Dateyama's theorem gives almost weak specification. On equal-length blocks its sublinear gaps give the approximate product property, so ergodic measures are entropy dense by Pfister and Sullivan. Toral automorphisms have upper semicontinuous entropy. These hypotheses give the full large-deviation principle for the Haar empirical measure by the weak Gibbs theorem. Its rate on invariant $`\nu`$ is $`H-h_\nu(T)`$ and elsewhere it is infinite. [Dateyama, corollary of Theorem 1](https://doi.org/10.2969/jmsj/04220341) · [Pfister and Sullivan, Theorem 2.1](https://doi.org/10.1088/0951-7715/18/1/013) · [Quas and Soo, Lemmas 4–5](https://arxiv.org/pdf/1208.3501#page=4) · [Pfister and Sullivan, *Weak Gibbs measures and large deviations*, Theorem 2](https://doi.org/10.1088/1361-6544/aa99a3)

Entropy is affine on invariant measures. Mixing any admissible measure in (1) with arbitrarily little of the fixed point mass $`\delta_0`$ makes its mean strictly exceed $`s<1`$ whenever needed. Consequently the closed and open scalar tail bounds agree. The convex rate $`I_P`$ is continuous on $`(0,1)`$, and the mixture of Haar and $`\delta_0`$ gives $`I_P(s)\le sH`$. To see strict positivity for $`s>0`$, choose $`l`$ with $`|\sigma\alpha|^l\ge2`$ at one expanding embedding. The characters $`\alpha^i`$ in each residue class modulo $`l`$ admit no nonzero signed relation, by domination of the highest power at that embedding. On such a class of size $`m_0`$, the product $`\prod_i(1+t\varphi(T^iz))`$ has Haar mean one. Where the class average is at least $`s`$, its log is at least $`m_0(ts-t^2)`$ for $`0<t\le1/2`$. If the full average exceeds $`s`$, one class does, giving an exponentially small Haar probability. Finally, the only invariant measure with mean one is $`\delta_0`$: invariance forces all its first $`d`$ trace coordinates to be integral almost surely, and $`1,\alpha,\ldots,\alpha^{d-1}`$ form a basis of $`O`$. Upper semicontinuity of entropy now gives $`I_P(s)\to H`$. The coupling transfers the tail exponent at every interior threshold. Even at $`CH=1`$, $`I_P(s)<H`$ leaves exponentially many characters, so deleting $`h=0`$ gives (2).

## The first-order term at the endpoint

Put $`e(t)=1-\cos(2\pi t)`$. For the bilateral orbit of $`z\in X`$ its action is $`E(z)=\sum_{i\in\mathbb Z}e(\mathop{\mathrm{Tr}}(\alpha^iz))`$. Let $`e_*`$ be the infimum of the finite actions over $`z\ne0`$, and set $`e_*=\infty`$ when there are none. Then

```math
 \lim_{\eta\downarrow0}
 \frac{H-I_P(1-\eta)}{\eta\ln(1/\eta)}=\frac1{e_*}.                     \tag{4}
```

The coefficient is positive when $`P`$ has no unit-circle root. It is zero whenever $`u>0`$, including every Salem unit.

To prove the upper bound, write $`P(T)=\sum_{l=0}^d c_lT^l`$ and center the phases $`t_i=\mathop{\mathrm{Tr}}(\alpha^iz)\bmod1`$ in $`[-1/2,1/2]`$. Their carries $`b_i=\sum_l c_lt_{i+l}`$ are integers in a fixed finite alphabet. Every bilateral sequence satisfying this recurrence modulo one comes from a unique $`z\in X`$, as its first $`d`$ phases specify $`z`$ and $`c_0=\pm1`$. A nonzero finite-action sequence has a nonzero carry: its centered phases lie in $`\ell^2(\mathbb Z)`$ and the homogeneous recurrence has no nonzero bilateral $`\ell^2`$ solution, by Fourier transform. Hence $`e_*>0`$ whenever finite, since a nonzero carry forces some $`|t_i|\ge1/\|P\|_1`$.

Fix $`0<A<e_*`$. For some $`L=L(P,A)\ge d`$, a nonzero carry at $`i`$ forces $`\sum_{|j-i|\le L}e(t_j)>A`$. Otherwise take a diagonal limit of centered sequences around such carries with radii tending to infinity. The limiting carry stays a nonzero integer along a subsequence. The limit defines a nonzero bilateral orbit of action at most $`A`$, a contradiction. On an $`n`$-site word of total energy at most $`n\eta`$, greedily select carry positions more than $`2L`$ apart until every nonzero carry is within $`2L`$ of a selected position. The disjoint radius-$`L`$ windows centered at interior selections show that their total number is at most $`n\eta/A+O(1)`$, including boundary selections. If $`\eta/A<1/2`$, the possible selections therefore number at most $`\exp(n h_2(\eta/A)+o(n))`$, where $`h_2(t)=-t\ln t-(1-t)\ln(1-t)`$. Once these positions are given, all carry values can be specified in $`O_{P,A}(n\eta+1)`$ nats, using only their bounded neighborhoods.

Each fixed carry string has Haar mass $`O_P(e^{-nH})`$. Indeed the difference of any two real phase lists with those carries is a bounded homogeneous sequence $`w_j=\sum_\sigma a_\sigma(\sigma\alpha)^j`$. Applying the fixed Vandermonde inverse to its first and last $`d`$ values gives $`|a_\sigma|\ll_P\min(1,|\sigma\alpha|^{-(n-d)})`$. The first $`d`$ centered phases have ordinary uniform volume on the unit cube, by the power basis. The fixed real coordinate change from $`(a_\sigma)_\sigma`$ to the first $`d`$ differences gives the asserted volume bound. Comparing the resulting upper probability with the native rate gives $`H-I_P(1-\eta)\le h_2(\eta/A)+O_{P,A}(\eta)`$. Taking $`\eta\downarrow0`$ and then $`A\uparrow e_*`$ proves the upper bound in (4).

For $`u>0`$, finite action would make the integer carries an $`\ell^2`$ sequence, hence finitely supported. In the bilateral Fourier representation the centered phase sequence has transform $`B/P`$ for an integral Laurent polynomial $`B`$, choosing the convention in which forward shift is multiplication by the variable. Square integrability forces $`B`$ to vanish at a unit-circle root of $`P`$. By irreducibility and monicity $`B/P`$ is an integral Laurent polynomial. Its coefficients are integral centered phases, all zero. This gives $`e_*=\infty`$ and completes (4) in the neutral case. [Lind and Schmidt, Example 3.4, on homoclinic points](https://sites.math.washington.edu/~lind/Papers/HomoclinicPoints.pdf#page=6)

Suppose now that $`P`$ has no root on the circle. The reciprocal $`1/P`$ is analytic on an annulus about it and has an exponentially decaying bilateral Laurent expansion. Its coefficients give an orbit modulo one with one integral impulse in the recurrence. Some coefficient is nonintegral, since an integral decaying Laurent sequence would give a Laurent polynomial inverse to $`P`$. Thus $`e_*<\infty`$. More generally the centered phases $`v_i`$ of every finite-action orbit are in $`\ell^1`$: the carry polynomial $`B`$ is finite and the coefficients of $`B/P`$ decay exponentially.

Take any nonzero such orbit, of action $`E`$. Choose $`i_0`$ with $`\|v_{i_0}\|_{\mathbb R/\mathbb Z}>0`$ and fix a stride $`k`$ so large that $`\sum_{j\ne0}|v_{i_0-jk}|<\|v_{i_0}\|_{\mathbb R/\mathbb Z}/2`$. For independent Bernoulli bits $`\xi_j`$ of parameter $`t`$, form the phases $`\sum_j\xi_jv_{i-jk}\bmod1`$. They obey the native recurrence modulo one by absolute convergence. The map from bit sequences to orbits is injective: if two bits differ at $`j`$, the phase at $`i_0+jk`$ detects the difference even after summing all other tails. The map intertwines the bit shift with $`T^k`$. Its image law has $`T^k`$-entropy $`h_2(t)`$. Averaging its first $`k`$ translates gives a $`T`$-invariant law of entropy $`h_2(t)/k`$.

At each $`0\le r<k`$ the expected unit character of the random phase equals $`\prod_j[1+t(e^{2\pi i v_{r-jk}}-1)]`$. Absolute summability justifies expansion to first order with error $`O_{v,k}(t^2)`$. Taking one minus the real part and averaging the $`k`$ time classes gives mean energy $`tE/k+O_{v,k}(t^2)`$. For any fixed $`0<\epsilon<1`$, take $`t=(1-\epsilon)k\eta/E`$. At small $`\eta`$ this measure meets the energy constraint, giving a lower limit in (4) at least $`(1-\epsilon)/E`$. Let $`\epsilon`$ decrease to zero and take the infimum of $`E`$ over the nonzero finite-action orbits.

## A relative error bound independent of the degree

For every nontorsion algebraic unit with $`0<H\le\ln2`$ define
```math
 A(H)=\max_{r\ge1,\ r\in\mathbb Z}8rH e^{-2rH}.
```
One has $`A(H)\ge2\ln2`$ and $`A(H)\to4/\mathrm e`$ as $`H\downarrow0`$. Uniformly over all these units and $`0<\eta\le1/2`$,
```math
 \eta\ \le\ \frac{H-I_P(1-\eta)}H
 \ \le\ \frac{\eta\ln(1/\eta)}{A(H)}+C\eta .                       \tag{5}
```
Here $`C`$ is absolute. The bound concerns the limiting spectral rate in (2). The prime required for a given approximation in (2) can depend on the polynomial. Combining (4) and (5) shows that every nonzero finite-action orbit satisfies $`H e_*\ge A(H)`$ when $`e_*`$ is finite.

Write $`v(y)=1-\cos(2\pi y)`$ on the circle. For $`t\ge0`$ define the native logarithmic moment $`\Psi_\alpha(t)`$ as the limit of $`N^{-1}\ln\mathbb E\exp(-t\sum_{i<N}v(y_i))`$, where $`y_i=\mathop{\mathrm{Tr}}(z\alpha^i)\bmod1`$ for Haar $`z`$ on $`X`$. This limit exists by the native large-deviation principle above. Its variational expression is the supremum of $`h_\nu(T)-H-t\int(1-\varphi)\,d\nu`$ over invariant probabilities. The point mass at zero gives $`\Psi_\alpha(t)\ge-H`$. We prove
```math
 0\le H+\Psi_\alpha(t)\le C_0 H\exp[-A(H)t/H]                       \tag{6}
```
with an absolute constant $`C_0`$.

Fix a positive integer $`r`$. One can find an exponent $`k`$ with $`k=r e`$ and $`e=[K:\mathbb Q(\alpha^k)]`$. Start at $`k_0=r`$ and put $`k_{j+1}=r[K:\mathbb Q(\alpha^{k_j})]`$. The first term divides the second. Whenever $`k_{j-1}\mid k_j`$ the power fields are nested, so their indices divide in the same order. Thus each term divides the next, and the sequence stabilizes because it is bounded by $`rd`$. For $`\beta=\alpha^k`$ we have $`s=\ln M(\beta)=rH`$ by counting conjugates with multiplicity.

At width $`N=kL`$, partition the sites into $`r`$ sets, indexed by $`0\le b<r`$. The sites in one set have the form $`ki+be+j`$ with $`0\le i<L`$ and $`0\le j<e`$. The $`e`$ lists indexed by $`j`$ in this set have independent Haar phases on the native tori of $`\beta`$. Indeed the sum of the additive lattices $`\alpha^{be+j}\mathbb Z[\beta]`$ is direct by the power basis of $`K`$ over $`\mathbb Q(\beta)`$. It has finite index in $`O`$ by its rank. Restriction of a Haar character gives Haar measure on the dual of this direct sum. Hölder's inequality with exponent $`r`$ on each of the $`r`$ sets now gives
```math
                  \Psi_\alpha(t)\le r^{-1}\Psi_\beta(rt).             \tag{7}
```
No independence between different sets is required. [Decomposition into power subsequences](total-variation-cutoff-at-degree-one-primes-of-a-fixed-algebraic-unit.md#high-fourier-moments-and-disjoint-complete-binary-sums)

For $`t>0`$ put $`w=4rt/\pi^2`$ and $`\Theta(w)=\sum_{j\in\mathbb Z}\exp(-2\pi^2 wj^2)`$. The centered discrete Gaussian $`Z`$ on the integers with mass proportional to $`\exp(-j^2/(2w))`$ satisfies
```math
 e^{-rt v(y)}\le e^{-8rt\|y\|_{\mathbb R/\mathbb Z}^2}
             \le\widehat Z(y).
```
The second inequality follows by pairing opposite terms in the Poisson sum. Integrating the product of these bounds over the torus of $`\beta`$ gives the probability that $`\sum_{i<L}Z_i\beta^i=0`$ for independent copies $`Z_i`$ as an upper bound on the moment. The stable-companion Gaussian comparison bounds this probability by $`[e^{-s}\Theta(we^{-2s})/\Theta(w)]^L`$. [Discrete Gaussian comparison and its proof](total-variation-cutoff-at-degree-one-primes-of-a-fixed-algebraic-unit.md#high-fourier-moments-and-disjoint-complete-binary-sums)

Choose $`r`$ maximizing $`s e^{-2s}`$ with $`s=rH`$. Some dyadic $`r`$ gives $`s\in[(\ln2)/2,\ln2]`$, on which $`s e^{-2s}\ge(\ln2)/4`$. Hence the maximizing $`s`$ belongs to an absolute compact subset of $`(0,\infty)`$ and $`A(H)\ge2\ln2`$. The continuous maximum occurs at $`s=1/2`$, and taking $`r`$ nearest to $`1/(2H)`$ proves the stated limit of $`A(H)`$. For $`t/H`$ above an absolute constant, summing the Gaussian series gives $`\ln\Theta(we^{-2s})\le C_1\exp(-8rt e^{-2s})`$. Now (7), $`\Theta(w)\ge1`$ and $`1/r=H/s`$ prove (6). For bounded $`t/H`$ use $`\Psi_\alpha(t)\le0`$ and enlarge $`C_0`$.

The variational expression gives $`H-I_P(1-\eta)\le H+\Psi_\alpha(t)+t\eta`$. Set $`t=H\ln(1/\eta)/A(H)`$ in (6) for the upper bound in (5). The invariant measure mixing Haar with weight $`\eta`$ and the fixed point with weight $`1-\eta`$ has entropy $`\eta H`$ and mean energy $`\eta`$, giving the lower bound.
