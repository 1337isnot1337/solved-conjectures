# Prime-ideal variance and finite geodesic counts on almost all even directions

Let $`K`$ be the limiting matrix of coplanar geodesic counts in the full-level five-dimensional Salem model of (EN2). The binary labels form the norm-one ideal class group $`C=C_E`$ of order $`h`$. Reversing the label sends $`J`$ to $`J^{-1}`$. Write $`g_2=|C[2]|`$. A prime count in the Salem field itself bounds the dimension lost when the prime cutoff is reduced. The resulting lower bound survives an arbitrary probability distribution on the quaternion records at each target label. [Binary labels and the two-ended count](finite-geodesic-counts-on-every-even-binary-direction.md).

## A uniform prime sum in the original field

Put $`n=[E:\mathbb Q]=2d`$, $`\mathcal D=|\mathrm{disc}(E)|`$, and $`A_E=\log(3\mathcal D)+n`$. Fix a nonnegative smooth function $`\psi`$ compactly supported in $`(1,2)`$ with integral one. For $`Q\ge2`$ and $`c\in C`$ set

```math
 W_Q(c)=
 \sum_{\substack{\theta(\mathfrak P)=c,\ f(\mathfrak P/p)=1
                 \\ \mathfrak P\text{ unramified over }F}}
       (\log N\mathfrak P)\psi(N\mathfrak P/Q),
 \qquad \theta(\mathfrak a)=[\mathfrak a/\bar{\mathfrak a}].
```

Here $`p`$ is the rational prime below $`\mathfrak P`$. Conjugating prime ideals gives $`W_Q(c)=W_Q(c^{-1})`$. For the unnormalized finite Fourier transform, uniformly over all $`\chi\in\widehat C`$,

```math
 \left|\sum_{c\in C}\chi(c)W_Q(c)-\mathbf{1}_{\chi=1}Q\right|
          \le C_\psi A_E Q^{31/32}.                                  \tag{PVG1}
```

The character $`\chi\circ\theta`$ is an ordinary ideal class character of $`E`$. It has finite conductor one and trivial infinite type, and its completed conductor factor is $`\mathcal D^{s/2}`$ up to archimedean constants. Since $`\theta`$ is surjective, its Hecke function has a pole at one precisely for $`\chi=1`$. The analytic input is the fixed zero-free half-plane for finite-order Hecke characters over every number field. [Cureton and Thorner, Corollary 1.2](https://hexagonmath.org/pdf/2610.00200v2#page=3).

For details, the Mellin transform $`\widehat\psi(s)=\int_0^\infty\psi(x)x^{s-1}dx`$ decays faster than each inverse power of $`1+|\Im s|`$ on $`-1/2\le\Re s\le2`$. Integrate $`-(L'/L)(s)\widehat\psi(s)Q^s`$ on the line $`\Re s=2`$ with measure $`ds/(2\pi i)`$. Shifting the line to $`-1/2`$ gives the pole term $`\mathbf{1}_{\chi=1}Q`$ and the nontrivial zero terms $`-\widehat\psi(\rho)Q^\rho`$. The order of the trivial zero at zero is at most $`n`$. The functional equation and the absolutely convergent Euler series at real part $`3/2`$ bound the new line integral by $`O_\psi(Q^{-1/2}A_E)`$. The real-part logarithmic derivative identity at $`2+it`$ gives

```math
 \#\{\rho:|\Im\rho-t|\le1\}
       \ll\log(3\mathcal D)+n\log(3+|t|).
```

Indeed each such zero contributes a positive absolute constant to $`\sum_\rho\Re(2+it-\rho)^{-1}`$, and the Euler product and gamma derivatives give the stated upper bound for that sum. This zero count also justifies the contour shift. In each unit interval choose a height at distance at least a small constant divided by the local count plus one from all nearby zeros. The logarithmic derivative there grows at most quadratically in $`\log(3\mathcal D)+n\log(3+|t|)`$ on the bounded horizontal strip, by subtracting its value at real part two in the Hadamard product. The Mellin transform absorbs this growth. Summing the zero terms by unit intervals with $`\Re\rho\le31/32`$ costs $`O_\psi(A_EQ^{31/32})`$. [Thorner and Zaman, equations (2-6)–(2-8) and Lemma 2.1](https://msp.org/ant/2017/11-5/ant-v11-n5-p04-p.pdf#page=9).

To recover $`W_Q`$, remove prime powers of exponent at least two and primes of absolute residue degree at least two. For the powers the underlying rational prime is at most $`\sqrt{2Q}`$, there are at most $`n`$ prime ideals above it, and each possible exponent and logarithmic weight is bounded by $`O(\log(2Q))`$. The same upper bound $`O_\psi(n\sqrt Q\log^2(2Q))`$ covers both removals. At each relatively ramified prime of the quadratic extension $`E/F`$ the unique prime above it has the same absolute norm. The sum of their log norms is at most $`\log N_F\mathfrak d_{E/F}\le\log\mathcal D`$, including dyadic places. This permits rational primes that already ramify in the base field. These bounds imply (PVG1) with an absolute constant once the bump is fixed.

## The exceptional dimension and the finite height

Call $`c`$ good if $`W_Q(c)\ge Q/(2h)`$. Let $`V_Q`$ be the inversion-even coordinate subspace supported on the labels $`J`$ for which $`J^{-2}`$ is good, together with all two-torsion labels. With codimension taken **inside the even space**, one has

```math
 \begin{aligned}
 m_Q=\frac{h+g_2}{2}-\dim V_Q
 &\le\min\!\left(\frac{h-g_2}{2},
              \ 2C_\psi^2 g_2 h^2 A_E^2Q^{-1/16}\right),
 \\ K &\succeq \frac{c_\psi c_0}{R^2hQ\log(2Q)}\,P_{V_Q},
 \qquad R=N_F\mathrm{rad}(\mathfrak d_{E/F}).
 \end{aligned}                                                       \tag{PVG2}
```

Here $`c_0`$ is the intensity of one normal of unit norm and the matrix uses the counting norm on binary labels. Parseval in precisely this normalization gives

```math
 \sum_{c\in C}|W_Q(c)-Q/h|^2
 =\frac1h\sum_{\chi\in\widehat C}
   \left|\sum_{c\in C}\chi(c)W_Q(c)-\mathbf{1}_{\chi=1}Q\right|^2
 \le C_\psi^2A_E^2Q^{31/16}.
```

Each bad class costs more than $`Q^2/(4h^2)`$ in this sum. Each square-image fiber has size $`g_2`$, and the omitted labels occur in distinct inverse pairs after retaining the two-torsion. This proves the dimension bound.

At a good class there are $`\gg_\psi Q/(h\log(2Q))`$ distinct prime ideals in the required range. Each is relatively split because its absolute residue degree is one and its relative ramification index is one. At most two lie over any one prime of $`F`$. For each surviving base prime, the single-split-prime construction (EN1) gives a primitive normal of norm at most $`2RQ`$ on the prescribed orbit $`\{J,J^{-1}\}`$. Its positive term contributes at least $`c_0/(2RQ)^2`$ times the orthogonal projection onto that orbit's even line. Different orbits have disjoint supports, including when their square classes agree. For each two-torsion coordinate use the no-split normal with coefficient at least $`c_0/R^2`$. These selected terms prove the second inequality. [One-prime normal and orbit multiplicities in (EN1)–(EN2)](finite-geodesic-counts-on-every-even-binary-direction.md#the-positive-spectrum-of-the-limiting-count).

For the finite-height statement suppose the quaternion algebra splits at all finite places, the Salem measure is bounded by $`B`$, and both the even trace degree $`d`$ and the trace-field root discriminant $`D^{1/d}`$ tend to infinity. Fix $`\epsilon>0`$ and a polynomial ceiling for the height. In this regime $`A_E,R,\log(2Q)=D^{o_B(1)}`$ whenever $`Q`$ is in a polynomial range. For every family of quaternion target probabilities $`\omega_J`$, the row-normalized physical count $`K_{H,\omega}`$ satisfies

```math
 \begin{gathered}
 H\ge D^\epsilon\max\{D(hQ)^3,\ D^{3/2}hQ\}
 \\ \Longrightarrow\quad
 \|K_{H,\omega}f\|\ge
 \frac{c_\psi c_0}{2R^2hQ\log(2Q)}\,\|f\|
 \quad(f\in V_Q).
 \end{gathered}                                                       \tag{PVG3}
```

Indeed (EN3) bounds the norm error relative to $`c_0`$ by $`D^{o_B(1)}((D/H)^{1/3}+D^{3/2}/H)`$. The same error bounds the norm on the inversion-odd space because $`K`$ vanishes there. Thus at least $`(h+g_2)/2-m_Q`$ singular values meet the displayed floor. For proper quaternion probabilities alone the first height condition $`H\ge D^{1+\epsilon}(hQ)^3`$ suffices. The matrices count geodesics after normalizing the probability separately at each target label. An absolute period bound also requires their unnormalized masses. [Norm error for proper and arbitrary targets](finite-geodesic-counts-on-every-even-binary-direction.md#a-finite-length-cutoff-uniform-in-the-quaternion-targets).

In particular, for any fixed $`\eta>0`$ take $`Q=(hg_2)^{16}D^\eta`$. Then

```math
 \frac{m_Q}{h}\le D^{-\eta/16+o_B(1)},\qquad
 H\ge D^{\epsilon+3\eta}
     \max\{D h^{51}g_2^{48},\ D^{3/2}h^{17}g_2^{16}\}               \tag{PVG4}
```

suffices for (PVG3). When $`g_2=D^{o_B(1)}`$, the class number formula gives $`h=D^{1/2+o_B(1)}`$. Consequently every cutoff $`H=D^{53/2+\kappa}`$ with fixed $`\kappa>0`$ detects all but a power-saving fraction of the even directions, by taking $`\epsilon+3\eta<\kappa`$. The all-directions estimate (EN4) gives $`H=D^{101/2+\kappa}`$ in the same setting. [Class number and primitive relative period](the-binary-class-distribution-and-attainable-salem-collars.md#counting-binary-classes-with-a-short-normal).

In the quartic example $`X^4-18X^3+3X^2-18X+1`$ from (EN2), the ordinary class group has order three and the trace field has class number one. Identifying the binary labels with their ideal classes in $`E`$, the map $`\theta`$ doubles ordinary classes because $`\mathfrak a\bar{\mathfrak a}`$ extends a principal base ideal. The identification is an isomorphism here since its composition with $`\theta`$ is doubling on a group of order three and $`\theta`$ is surjective. In the interval $`30<N\mathfrak P<60`$ the counts in classes $`0,1,2`$ are exactly $`0,3,3`$. The rational prime $`31`$ contributes one ordinary degree-one unramified prime in each nontrivial class, even though a different prime of $`E`$ over $`31`$ ramifies. The other four come from $`59`$. These counts can be reproduced with PARI/GP by applying `idealprimedec` to the quartic field at each prime in the interval, retaining factors with residue degree and ramification index one, and doubling the class returned by `bnfisprincipal` modulo three. The trace field has discriminant five, so absolute and relative ramification indices coincide throughout this interval. [Certified quartic class group and normal costs](verify_unit_marked_shells.gp).

## What individual Fourier errors can detect

There is an exact finite example at the threshold $`Q^{1/16}=hg_2`$. Let $`C=(\mathbb Z/2\mathbb Z)^j\times\mathbb F_p`$ with the additive law, where $`p\equiv1\pmod4`$ is prime. Start with constant weights $`Q/h`$. On the square image $`\{0\}\times\mathbb F_p`$ replace the weight at $`(0,t)`$ by $`(Q/h)(1+\ell(t))`$, where $`\ell`$ is the quadratic character with $`\ell(0)=0`$. These nonnegative weights have total $`Q`$ and are invariant under inversion. For a nontrivial group character trivial on $`\mathbb F_p`$, its weighted sum is zero. For a character nontrivial on $`\mathbb F_p`$, the quadratic Gauss sum gives absolute value

```math
              \frac{\sqrt p\,Q}{h}=\frac{Q}{\sqrt{g_2h}}.            \tag{PVG5}
```

Indeed the squared modulus of $`\sum_t\ell(t)e^{2\pi iut/p}`$ for $`u\ne0`$ is $`p`$, by substituting $`t=xy`$ in its product with the conjugate sum over $`y\ne0`$ and using additive character orthogonality. Yet exactly $`(p-1)/(2p)`$ of the labels have zero weight in their inverse-square class. Taking $`Q=(hg_2)^{16}`$ makes (PVG5) exactly $`Q^{31/32}`$. Thus even with inversion symmetry, positivity and error constant one, individual character estimates of order $`Q^{31/32}`$ alone permit a positive missing fraction at this scale. Further improvement for the prime weights needs arithmetic information on correlations between their Fourier coefficients.
