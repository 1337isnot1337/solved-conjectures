# Spinor labels at both ends of a coplanar Salem return

Consider the full-level, even-trace-degree Salem packet in hyperbolic dimension five with quaternion algebra split at all finite places. Write $`C_E`$ for the binary ideal classes and $`C_0=\mathrm{Cl}^+(F)/\mathrm{Cl}^+(F)^2`$ for the fine quaternion spinor classes, choosing a maximal order as origin. Set $`y=\lambda-\lambda^{-1}`$, $`\kappa=[(-y^2)]\in C_0`$. Orient the second axis by parallel transport of the first tangent. The limiting matrix of coplanar counts recording both labels at both ends is positive semidefinite. Its kernel consists exactly of the functions odd under the involution

```math
                  (J,a)\longmapsto(J^{-1},a\kappa).                    \tag{JS1}
```

Consequently a binary observable odd under inversion can survive when multiplied by a quaternion character taking value minus one at $`\kappa`$. The calculation also gives a period identity for the actual individual geodesics at the principal source. [Binary endpoint counts](both-binary-endpoints-of-a-coplanar-salem-return.md). [Fine spinor labels and period covariance](spinor-component-energy-of-the-quaternion-period.md#a-bound-on-each-quaternion-spinor-label-before-joining-components).

## The spinor shift of an individual arc

For target lattice $`J\perp M`$ use (CR1)–(CR5). The timelike normal $`n`$ has norm $`s`$, scalar ideal $`\mathfrak b=\{t:tn\in J\}`$ and primitive norm ideal $`\mathfrak q=(s)\mathfrak b^2`$. At height $`w=1+2k`$ write $`b=z/(2s)\in\mathfrak b M`$, of quaternion norm $`\nu=-k(k+1)/s`$. Decompose $`\mathfrak q=\mathfrak q_-\mathfrak q_+`$ according as its full prime powers divide $`k`$ or $`k+1`$. Then the source spinor label of each individual lift is

```math
         a_{\rm source}=a_{\rm target}[\mathfrak q_+] .                \tag{JS2}
```

Indeed the rational boost fixes the common tangent and the hyperplane perpendicular to $`b`$ in the quaternion space. It sends $`n`$ to $`wn+2sb`$ and $`b`$ to $`-2\nu n+wb`$. It realizes (CR3), since $`w^2+4s\nu=1`$. With $`B`$ the full quaternion polar form and $`r_b`$ reflection in $`b`$, its value on any quaternion $`m`$ has binary part $`-B(m,b)n`$ and quaternion part

```math
      m-\frac{s}{k+1}B(m,b)b
          =r_b(m)-\frac{s}{k}B(m,b)b .
```

Away from $`k+1`$ the preimage of the target lattice on this rational complement contains $`M_v`$, by the first expression and integrality of $`s\mathfrak b^2`$. At a prime dividing $`k+1`$ it contains $`r_bM_v`$ by the second expression, using $`B(r_bm,b)=-B(m,b)`$ and the fact that $`k`$ is a unit. The binary part is integral in both cases by the definition of $`\mathfrak b`$. These included lattices are polar-unimodular, and the preimage is integral, proving equality at every finite place. At each reflection place compose $`r_b`$ on the right with an integral reflection of norm one on $`M_v`$, available in the split determinant lattice. The resulting proper local map has spinor norm $`\nu`$ modulo squares. Its valuation differs from that of $`\mathfrak m_+=(k+1)/\mathfrak q_+`$ by the even valuation of $`\mathfrak b^2`$, because $`(\nu)=\mathfrak b^2(k)(k+1)/\mathfrak q`$. Elsewhere the identity suffices. Since $`k+1`$ is totally positive and $`C_0`$ has exponent two, $`[\mathfrak m_+]=[\mathfrak q_+]`$. This proves (JS2), including at ramified and dyadic primes. [Normal line and exact height conditions](counting-coplanar-returns-from-every-binary-label.md#one-source-lattice-for-each-normal-line-and-height). [Spinor norms of the split integral stabilizer](spinor-components-of-unit-marked-salem-lattices.md#the-spinor-norm-of-the-local-marked-stabilizer).

## The signed Gram matrix and its exact kernel

Let $`K_{Ja,Ib}`$ be the count divided by $`V=V_4(\mathop{\mathrm{arcosh}}H)`$ as the distance-cosine cutoff $`H`$ tends to infinity, at a fixed actual target with labels $`(J,a)`$, summing over actual sources of labels $`(I,b)`$. In counting coordinates on the product of the two class groups this matrix commutes with spinor translations. On the spinor character $`\chi`$ it is

```math
 K_\chi=\sum_{\mathfrak q,s}^{\,\prime}
       2^r c(\mathfrak q)\,u_{\chi,\mathfrak q,s}u_{\chi,\mathfrak q,s}^{\,t},
 \qquad
 u_{\chi,\mathfrak q,s}=2^{-r}\sum_{\epsilon\in\{0,1\}^r}
    \left(\prod_{\epsilon_p=1}\chi([p^{v_p(\mathfrak q)}])\right)
        e_{J(\epsilon)} .                                             \tag{JS3}
```

Use the admissible ideals, norm squareclasses and positive line density $`c(\mathfrak q)`$ in (CR6), (CR9). The $`r`$ split factors of $`\mathfrak q`$ give two choices each for the primitive ideal $`\mathfrak l_\epsilon`$. Its target class is $`J(\epsilon)=[(n)\mathfrak b\mathfrak l_\epsilon^{-1}]`$. The prime on the sum requires $`\chi([p])=1`$ at every ramified prime dividing $`\mathfrak q`$. Such prime exponents are one. Changing the reference side of a split prime can change the sign of $`u`$, which leaves its Gram summand unchanged.

For each prime dividing $`\mathfrak q`$, the condition that its full exponent divides $`k+1`$ rather than $`k`$ is one bit. In the divisor expansion at modulus $`\mathfrak q\mathfrak a`$, fixing these bits leaves exactly $`2^{\omega(\mathfrak q\mathfrak a)-\omega(\mathfrak q)}`$ residues. They have the same main term. Thus the bits are independent and fair in the limiting line density. At fixed field the absolute tail and summed individual-record Brandt errors from (CR7) bound every subsum. The limit therefore holds at each actual target in the given spinor class. At a split prime the bit interchanges the local choices in $`J(\epsilon)`$ by (BE1). At a ramified prime it leaves the binary label fixed. Formula (JS2) multiplies the character by the corresponding prime-power sign in either case. Averaging cancels a ramified minus sign. For the remaining terms the sign of a switch from $`\epsilon`$ to $`\epsilon'`$ is the product of their two signs in (JS3). Summing the initial choices and averaging the switches proves the formula, including its factor $`2^r`$.

Complementing the split choices replaces $`J`$ by $`J^{-1}`$. On a surviving term it multiplies the sign by $`\chi([\mathfrak q])=\chi(\kappa)`$, since $`s/(-y^2)`$ is totally positive. For the converse, fix a norm-one ideal $`J`$. Take an absolute degree-one prime $`\mathfrak P`$ in the narrow ideal class of $`(y)J^{-1}`$ away from the rational ramification of $`E`$. Such primes exist by Chebotarev in the narrow class field, since primes of absolute degree greater than one have density zero. Its prime $`p`$ below in $`F`$ splits in $`E`$. Choose $`(n)=J\mathfrak P`$ with $`n/y`$ totally positive at both real places. This gives the required signs of $`s=N_{E/F}n`$. Primitivity of $`\mathfrak P`$ gives $`\mathfrak b=O_F`$ and $`\mathfrak q=p=(s)`$ as ideals. Thus $`[p]=\kappa`$, and the two split choices give

```math
          u=\pm\frac{e_J+\chi(\kappa)e_{J^{-1}}}{2}.
```

These vectors span the prescribed parity space, including self-inverse classes when the sign is positive. Positivity of all summands proves (JS1). If $`h=|C_E|`$, the rank is $`h|C_0|/2`$ when $`\kappa\ne1`$, and $`|C_0|(h+|C_E[2]|)/2`$ when $`\kappa=1`$. The detecting weight can depend on the least prime in a varying narrow class. [Milne, *Class Field Theory*, Theorem V.3.23](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=173).

## Which pairs of labels occur

There is an exact support test independent of the densities. Define a homomorphism on the narrow class group of $`E`$ by

```math
 \Phi([\mathfrak A])=
 \left([\mathfrak A/\bar{\mathfrak A}],\,[N_{E/F}\mathfrak A]\right)
       \in C_E\times C_0 .
```

Totally positive generators give trivial classes in both factors. Then

```math
          K_{Ja,Ib}>0
        \quad\Longleftrightarrow\quad
          (I J^{-1},ba^{-1})\in\mathop{\mathrm{im}}\Phi .                 \tag{JS7}
```

In fact the forward implication holds for every individual arc. Use the product $`\mathfrak A`$ of the prime-power factors of the target primitive ideal $`\mathfrak l`$ selected by $`\mathfrak q_+`$. Its norm is $`\mathfrak q_+`$. Switching replaces $`\mathfrak A`$ by $`\bar{\mathfrak A}`$ in $`\mathfrak l`$, so the binary displacement is $`[\mathfrak A/\bar{\mathfrak A}]`$. This includes the fixed ramified factors.

Conversely choose a degree-one prime $`\mathfrak P`$ in any prescribed narrow class with the required image. Choose another degree-one prime $`\mathfrak Q`$ in the narrow class of $`(y)J^{-1}\mathfrak P^{-1}`$, away from the first rational prime and all ramification. Exclude ramification also for the first choice. As above take $`(n)=J\mathfrak P\mathfrak Q`$ with $`n/y`$ totally positive. The product of the two primes is primitive, so it gives a target line with $`\mathfrak b=O_F`$. Switching just the factor $`\mathfrak P`$ yields the required displacement. One quarter of the positive line density selects this switch. Thus any two labels in the same coset of $`\mathop{\mathrm{im}}\Phi`$ are joined with positive density, in a single step.

Let $`R\le C_0`$ be generated by the classes of all finite primes ramified in $`E/F`$. There are exactly $`|C_0|/|R|`$ such cosets. Indeed the first projection is surjective by the split-prime valuations of norm-one ideals. If $`[\mathfrak A/\bar{\mathfrak A}]=1`$, its generator has norm one and is $`x/\bar x`$ by Hilbert 90. Hence $`\mathfrak A/(x)`$ is invariant. Invariant ideals are generated by extended base ideals and ramified prime ideals. Their norm classes belong to $`R`$, and every ramified prime class occurs this way. The norm of $`(x)`$ has class one or $`\kappa`$ by its real signs, and $`\kappa\in R`$ since the odd finite valuations of $`y^2`$ occur only at ramified places. This proves that the kernel of the first projection on the image is exactly $`\{1\}\times R`$. It also proves $`K^{\rm bin}_{JI}>0`$ for all binary pairs by summing the fine spinor labels.

There is an unconditional field-dependent lower bound on the entire detected spectrum. Put $`n=[E:\mathbb Q]`$, $`\Delta=|\mathrm{disc}(E)|`$, $`T=\Delta n^n`$ and $`X=A T^{700}`$ for a sufficiently large absolute constant $`A`$. In each narrow class there are at least two degree-one primes of norm at most $`X`$ lying over distinct rational primes unramified in $`E`$. In fact Theorem 3.1 of Thorner and Zaman at finite modulus one gives $`\gg T^{-5}X/(h_E^+\log X)`$ such primes before exclusions, with $`h_E^+=|\mathrm{Cl}^+(E)|`$. Its two dominant threshold terms are $`\Delta^{694}`$ and $`\Delta^{232}n^{290n}`$. Minkowski's class bound and the ideal sum $`\zeta_E(2)\le\zeta(2)^n`$ give $`h_E^+\le C^n\Delta`$ after allowing for signatures. Thus the prime count exceeds $`n(1+\log_2\Delta)`$ for large $`T`$, enough to omit rational ramification and any one further rational prime. Increase $`A`$ for the finitely many bounded exceptions. [Thorner and Zaman, *An explicit bound for the least prime ideal in the Chebotarev density theorem*, Theorem 3.1](https://msp.org/ant/2017/11-5/ant-v11-n5-p04-s.pdf#page=15).

Let $`P`$ be the orthogonal projection onto the functions invariant under (JS1). Then

```math
 K\succeq c(O_F)X^{-2}P,\qquad
   K_{Ja,Ib}\ge \tfrac14 c(O_F)X^{-4}
      \quad\text{on its support}.                                    \tag{JS8}
```

For the first bound use the single-prime detector once per inversion orbit in each character sector. Its weight satisfies $`c(p)/c(O_F)=2/((Np)^2+1)\ge X^{-2}`$ by (CR6). When $`J\ne J^{-1}`$ the term $`2c(p)u u^t`$ has eigenvalue $`c(p)`$ on the unit parity vector. For a fixed class of positive parity it has eigenvalue $`2c(p)`$. Distinct orbits use distinct Gram summands because the binary supports of their single-prime vectors are disjoint. For the second bound take the two primes in the proof of (JS7) with norms at most $`X`$. Their distinct base norms give a multiplicative line intensity relative to $`c(O_F)`$ and the chosen switch has probability $`1/4`$. These bounds quantify fixed-field nonvanishing. Their large discriminant and degree dependence is insufficient for a uniform Mahler gap.

This support is also realized uniformly at an explicit finite height on **every actual target record**. Consider any one target line with $`Q=N\mathfrak q`$, and prescribe any one switch pattern at all its prime factors. There is an absolute $`C>1`$ such that, if

```math
             H\ge C^d(DQ+D^3\sqrt Q),
```

then that line and pattern alone contribute at least $`C^{-d} H^3/(D^2Q^2)`$ incoming lifts on each target quaternion lattice, allowing a larger absolute $`C`$ throughout. To see this, prescribe $`k`$ modulo $`\mathfrak q`$ by the pattern and use the inner box $`H/2\le 1+2k_0\le H`$, $`|1+2k_\sigma|\le1/2`$ elsewhere. The translated-box lower bound supplies at least $`C^{-d}H/(\sqrt D Q)`$ such heights once $`H\ge C^d DQ`$. The effective norm $`m=N((k(k+1))/\mathfrak q)`$ is at least $`C^{-d}H^2/Q`$. The pointwise Brandt estimate in the proof of (JS6) bounds the error about $`\sigma_1(\mathfrak m)/M`$ by $`C^d m^{1/2}\tau_F(\mathfrak m)`$. At every norm $`\tau_F(\mathfrak m)\le C^d m^{1/4}`$ by the prime-power bound, absorbing a fixed factor for each prime above the finitely many small rational primes. Since $`M\le C^d D^{3/2}`$, the condition $`H\ge C^dD^3\sqrt Q`$ makes the representation number at least $`m/(2M)`$. Multiplication gives the stated count. In particular one may take $`Q\le X^2`$ simultaneously for every allowed pair in (JS7), so $`H\ge C^dD X^2`$ suffices for all of them, using $`X\ge D^2`$. [Translated-box estimate and the compact interior bounds](realized-rank-one-perpendiculars.md#a-uniform-lower-estimate-in-a-translated-box).

One can even prescribe a **single height** for all these incidences. Write $`h=h_E^+`$. The same prime count exceeds $`n(2h+1+\log_2\Delta)`$ for large $`T`$. Choose primes $`\mathfrak P_c,\mathfrak Q_c`$ for each narrow class $`c`$, both in that class, over pairwise distinct unramified rational primes, all of norm at most $`X`$. Prescribe $`k\equiv-1`$ at all base primes under the first list and $`k\equiv0`$ at all base primes under the second. The combined modulus has norm at most $`X^{2h}`$. For $`H\ge C^dD X^{2h}`$ the translated box gives one such $`k`$ in the compact interior. For target $`J`$ and any allowed displacement choose $`c`$ mapping to that displacement under $`\Phi`$, and $`c'=[(y)J^{-1}]c^{-1}`$. The normal from $`\mathfrak P_c\mathfrak Q_{c'}`$ switches exactly its first factor. At this same $`k`$ its effective ideal meets the pointwise Brandt threshold just proved, since its own $`Q`$ is at most $`X^2`$. Thus each individual target sees every allowed source label at precisely the distance $`\mathop{\mathrm{arcosh}}(1+2k_0)`$ in the full packet.

## Actual principal-source period energy at each target class

Let $`N_{Ji;It}(H)`$ count the arcs at actual target $`(J,i)`$ from actual source $`(I,t)`$ with the transported orientation, including returns, modulo pure target translations. Let $`\pi_i`$ be the proper quaternion probability and $`a(i)`$ the fine label. For any scalar period adjoint on the principal binary slice, centered or uncentered, write $`p_t`$ for its value on record $`t`$, $`E_*=\sum_t\pi_t|p_t|^2`$ and $`E_b=\mathbb E[|p_t|^2\mid a(t)=b]`$. Then for every target binary class $`J`$ and spinor class $`a`$,

```math
 \lim_{H\to\infty}
     \mathbb E_{i\mid a}\sum_t\frac{N_{Ji;1t}(H)}{V}|p_t|^2
       = E_*\,K^{\rm bin}_{J1},\qquad
 K^{\rm bin}_{J1}=\sum_b K_{Ja,1b}.                                  \tag{JS4}
```

In particular the left side samples the actual period on the individual incoming geodesics. The mean over target records is conditional on their specified fine spinor class. To prove this use the exact detailed balance $`\pi_i N_{Ji;It}=\pi_t N_{It;Ji}`$. Indeed the oriented stabilizer is the pure translations times the quaternion automorphism group of order $`w_i`$. After quotienting by the translations, dividing each orbit count by $`w_i`$ gives the sum of reciprocal stabilizer orders for fully quotiented ordered arcs. The common foot excludes any nonzero pure translation from a pair stabilizer. Interchanging the oriented endpoints preserves this stabilizer, the transported orientation condition and the cutoff. Since $`\pi_i\propto1/w_i`$, the identity follows also for self-returns. [Oriented stabilizers and primitive translations](joint-binary-quaternion-packet.md#2-joint-axes-on-the-actual-compact-quotient).

All fine labels have probability $`1/|C_0|`$. Applying detailed balance and the individual-target limit used in (JS3) gives $`\sum_b E_b K_{1b,Ja}`$ for the left side of (JS4). Symmetry and (JS1) give $`K_{Ja,1b}=K_{Ja,1(b\kappa)}`$. By (SCV4), $`E_b+E_{b\kappa}=2E_*`$. Pairing gives (JS4); projection onto the trivial spinor character recovers the binary matrix (BE1).

There is a degree-uniform version on the principal-to-principal entry even when the period energy concentrates on a single rare set of records. Suppose $`\lambda\le B`$, $`d=[F:\mathbb Q]`$ and $`D^{1/d}`$ both tend to infinity, where $`D`$ is the trace-field discriminant. For fixed $`\eta>0`$, $`K_0>3/2+\eta`$, there exists $`c>0`$ such that for $`D^{3/2+\eta}\le H\le D^{K_0}`$,

```math
 \sup_{a}\left|\mathbb E_{i\mid a}\sum_t
       \frac{N_{1i;1t}(H)}{V}|p_t|^2-E_* K^{\rm bin}_{11}\right|
       \le D^{-c} E_* K^{\rm bin}_{11}.                              \tag{JS5}
```

For details fix a binary target $`I`$. Denote the vector of counts from sources with binary label $`J`$ and spinor displacement $`g`$ at a fixed target record $`t`$ by $`N_{It;J,g}`$. There are nonnegative bounds $`d_{I;J,g}`$ independent of $`t`$ such that

```math
 \left|N_{It;J,g}/V - K_{I a(t),J\,a(t)g}\right|\le d_{I;J,g},
 \qquad \sum_{J,g}d_{I;J,g}\le D^{-2-c_1}                            \tag{JS6}
```

for some $`c_1>0`$ throughout this range. For the mean, apply the small-modulus Poisson argument of (WC1) residue by residue, assigning its absolute error to the corresponding pair $`(J,g)`$. Assign the nonnegative large-modulus terms and their predicted means in the same way. Summing the bounds recovers precisely the unrestricted bounds in (WC2) at the single binary target $`I`$. They save a power of $`D`$ on the scale $`D^{-2}`$. The assignment and the mean are independent of the target fine spinor class by (JS2) and (BP1).

For the centered part the exact Brandt operator has probability kernel $`M r_{xy}`$, atom masses $`\mu_x=1/(Mu_x)`$ and centered operator norm at most $`\sqrt{N\mathfrak m}\,\tau_F(\mathfrak m)`$ by (BP2). Evaluation on normalized point masses therefore gives the uniform pointwise bound

```math
 \left|r_{xy}-\frac{\sigma_1(\mathfrak m)}{M}\right|
       \le \sqrt{u_xu_y}\sqrt{N\mathfrak m}\,\tau_F(\mathfrak m).
```

Here $`u_x\le2\max(60,16d^2)`$ and $`N\mathfrak m\le H^2`$. At each $`k`$ summing the primitive lines over divisors of $`(k(k+1))`$ costs at most $`C_{B,K_0}^d`$ by (WC1)'s polynomial-range divisor bound, for each fixed $`I`$. There are at most $`C^d H/\sqrt D`$ heights in this range by the translated-box bound. Put the preceding pointwise bound into the entry specified by each line and height, independently of $`t`$. Dividing the sum by $`V\asymp H^3`$ costs at most $`C_{B,K_0}^d/(H\sqrt D)`$, which proves (JS6). [Brandt kernels and centered spectrum](brandt-projectors-in-the-principal-period-adjoint.md#the-algebra-of-all-fractional-norm-rows). [Uniform means, divisors and heights](uniform-coplanar-counts-and-collars-on-the-whole-salem-packet.md).

On reversing the arc in (JS5), the error at source label $`b`$ is at most $`E_b d_{1;1,ba}`$. Positivity and (SCV4) give $`E_b\le2E_*`$. Summing over $`b`$ uses each displacement exactly once. Finally the marked parity ideal gives $`K^{\rm bin}_{11}\ge c(\mathfrak r)\ge D^{-2-o(1)}`$ by (CR6), (CR9) and (BE3). This absorbs the absolute error and proves (JS5). These estimates concern coplanar arcs through a target class averaged with its proper probability. The collar criterion still requires a lower bound with large disjoint tubes.

This argument bounds the sum of the absolute errors over **all** target binary classes $`J`$ by $`2E_*D^{-2-c_1}`$ at each target spinor class $`a`$, since (JS6) already sums over $`J`$ and the displacements. In particular, sample an ordered arc with target mass $`\pi_i`$ in each binary class and weight its principal source by $`|p_t|^2`$. If $`E_*>0`$, its normalized target law on $`(J,a)`$ is within $`O(D^{-c})`$ in total variation of the product of uniform spinor measure and the binary probability proportional to $`K^{\rm bin}_{J1}`$. Indeed the predicted total after averaging over $`a`$ is $`E_*\sum_J K^{\rm bin}_{J1}\ge E_*K^{\rm bin}_{11}`$, so normalizing costs the same relative power saving. The target quaternion record within its spinor class and the disjoint collar radius can still vary.

The binary marginal has a stronger uniformity for **arbitrary** source weights, including weights supported on one geodesic. Take any $`w_t\ge0`$ on the principal source with $`\sum_t\pi_tw_t>0`$ and average targets over all fine labels. At each source record $`t`$, sum (JS6) over the displacement. The resulting binary intensity differs from $`J\mapsto K^{\rm bin}_{1J}`$ in $`\ell^1`$ by at most $`D^{-2-c_1}`$, uniformly in $`t`$. Detailed balance transfers this statement to any such source weight after division by its mean. Since $`\sum_J K^{\rm bin}_{1J}\ge D^{-2-o(1)}`$, the normalized binary target law is within $`O(D^{-c})`$ in total variation of the same binary probability, even when $`w_t`$ is the actual disjoint-tube weight times squared period. This identifies the labels reached from whatever weighted mass is present. Its total size still enters the normalization.

## A Salem example with surviving odd binary data

Take $`F=\mathbb Q(\sqrt{15})`$ and $`\lambda+\lambda^{-1}=38+10\sqrt{15}`$. The Salem polynomial is $`X^4-76X^3-54X^2-76X+1`$. Its field has class group of order twelve, its narrow group has type $`(12,2)`$, and $`C_0`$ has type $`(2,2)`$. For a suitable prime $`\mathfrak R`$ over seven the norm-one ideal $`J=\mathfrak R/\bar{\mathfrak R}`$ has ordinary ideal class of order three, so its binary class is different from its inverse. There is a degree-one prime $`\mathfrak P`$ above eleven in the narrow class of $`(y)J^{-1}`$. For the prime-normal construction in the proof, one can take $`s=-23-6\sqrt{15}`$, giving $`p=(23+6\sqrt{15})`$ with nontrivial class $`\kappa`$ in $`C_0`$. The positive coefficient of the signed point mass at $`J,J^{-1}`$ in (JS3) detects the distinction for either character with $`\chi(\kappa)=-1`$. Both switch choices occur already at the heights $`k=23+6\sqrt{15}`$ and $`k=89+23\sqrt{15}`$. The [PARI/GP check](verify_unit_marked_shells.gp) certifies the class groups, prime-normal data, signs and both nonempty genus shells.

The relative discriminant has absolute norm $`204`$. Its three prime factors span $`C_0`$. Extended base ideals and the primes above those factors generate the order-four invariant-ideal subgroup of the ordinary class group of $`E`$. The proof of (JS7) identifies $`C_E`$ with the quotient by this subgroup, so $`|C_E|=3`$. The full twelve-by-twelve limiting matrix therefore has **every entry positive** and rank exactly six.
