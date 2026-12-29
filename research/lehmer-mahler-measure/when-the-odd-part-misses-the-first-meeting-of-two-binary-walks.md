# When the odd part misses the first meeting of two binary walks

Start two independent fair binary walks $`z\mapsto xz+B`$ at zero in $`\mathbb F_p`$, for an odd prime $`p`$ and $`x\ne0`$. Their difference has independent digits $`D=B-B'`$ of probabilities $`1/4,1/2,1/4`$ on $`-1,0,1`$. Let $`u_n`$ and $`f_n`$ denote the probabilities of return and first return to zero at time $`n`$. Let $`Q`$ be the transition matrix of the difference walk restricted to nonzero states and $`\nu_t`$ its unrestricted law from zero. Put $`t=n-2`$, for $`n\ge2`$. The two killed entries $`A=(Q^t)_{1,x^{-1}}`$ and $`B=(Q^t)_{1,-x^{-1}}`$ satisfy

```math
      A+B=8f_n,\qquad
      A-B=\nu_t(x^t-x^{-1})-\nu_t(x^t+x^{-1}).                       \tag{1}
```

Indeed reflection negates both states and preserves transition probabilities. Applying the unrestricted kernel to an odd function leaves its value zero at the deleted state, so powers of the killed and unrestricted kernels agree on odd functions. The sum identity follows by giving each first and last nonzero step its probability $`1/4`$. [The punctured transition matrix](when-two-binary-affine-walks-first-meet-again.md#the-entries-of-the-punctured-transition-matrix)

At the original width $`n=\lceil\log_2p\rceil`$, the right side of the difference identity can be **exactly zero while a fixed positive fraction of all bridges first return at $`n`$**. For example, take the golden ratio $`\beta=(1+\sqrt5)/2`$. On a positive proportion of the primes in every sufficiently large dyadic interval there is a multiplier $`x`$ of order greater than $`\sqrt p`$ for which $`A=B`$ and

```math
     \frac{f_n}{u_n}=\left(1-\frac1{2\lambda}\right)^2+o(1)
                       =0.03761\ldots+o(1).
                                                                         \tag{2}
```

Here $`4\lambda=2.481194\ldots`$ is the largest real root of $`z^3-2z^2-2z+2`$. Below we give the construction for any fixed nontorsion algebraic unit $`\beta`$ with $`H=\ln M(\beta)<\ln2`$. In general it gives $`f_n\ge c_\beta u_n`$ and $`-\ln u_n/n\to e_2(\beta)\le H`$. Formula (2), with the corresponding $`\lambda`$, holds whenever no conjugate of $`\beta`$ has modulus one.

## Separate the first and last digits into different coordinates

Write $`u_j(\beta)`$ for the probability that $`\sum_{i<j}D_i\beta^i=0`$, and $`e_2(\beta)=\lim_j-j^{-1}\ln u_j(\beta)`$. The limit exists since bridges concatenate. Conjugate-coordinate counting bounds binary support by $`e^{jH}(C_\beta(2+j))^{\deg\beta}`$. Thus $`e_2(\beta)\le H`$ by Cauchy–Schwarz, and $`H<\ln2`$ guarantees a nonzero signed return. Let $`\ell`$ be the length of a shortest such return. Fix a large prime $`k`$ and take $`\alpha^k=\beta`$ of full relative degree $`k`$. To see that all sufficiently large prime $`k`$ work, an extension degree $`d'<k`$ would give $`N(\alpha)^k=\beta^{d'}`$ in $`\mathbb Q(\beta)`$. Bézout would make $`\beta`$ a $`k`$-th power there. Northcott finiteness excludes nontorsion elements with such roots for unbounded $`k`$. Take $`k\nmid n-1`$. In the ascending-powers description the residue classes of the exponents modulo $`k`$ are independent coordinates over $`\mathbb Q(\beta)`$. A bridge is precisely a bridge in every coordinate. The probability and timing of zero visits on a bridge agree with the forward walk after reversing its digits and taking complementary times.

The first and last sites are in different coordinates. Negating all difference digits in the last site's coordinate preserves their joint probability and every zero condition on a bridge. In particular it interchanges the two terminal orientations without changing the first digit. This proves $`A=B`$ at the native radical and at every reduction preserving the width-$`n`$ binary partition. The same involution pairs unrestricted bridges with these two prescribed orientations. Each coordinate of a conditioned bridge has its ordinary conditioned native law, independently of the others.

For one coordinate of length $`m`$, the conditional probability of an intermediate zero at $`j`$ with $`j,m-j\ge\ell`$ is at most $`a=(1+4^{-\ell})^{-1}<1`$. Indeed the event of a zero at the cut costs $`u_j(\beta)u_{m-j}(\beta)`$. The disjoint event of planting the shortest signed return across the cut immediately after its first letter, between two independent bridges, has mass at least $`4^{-\ell}u_j(\beta)u_{m-j}(\beta)`$, by monotonicity of the maximum atom $`u_j(\beta)`$. Consequently the probability, conditional on the full bridge, of some zero at a cut at least $`k(\ell+1)`$ sites from the ends is at most $`n a^k`$. For the ends take a fixed strict excursion of length $`R>\ell+3`$, obtained by overlapping the last and first sites of signed copies of the shortest return so those two coefficients cancel. Require this excursion at the beginning of the first coordinate and at the end of the last coordinate. Each requirement has conditional probability at least $`4^{-R}u_{m-R}(\beta)/u_m(\beta)\ge4^{-R}`$. They are independent. Their strict interiors cover all preterminal cuts within $`k(\ell+1)`$ sites of either end. This proves $`f_n/u_n\ge4^{-2R}-na^k`$ once each coordinate is long enough. [The bridge estimate and strict excursions](when-two-binary-affine-walks-first-meet-again.md#an-exponentially-small-loss-in-the-radical-degree)

For a hyperbolic unit, put $`\lambda=\exp(-e_2(\beta))`$ and $`a_j=\lambda^{-j}u_j(\beta)`$. The finite primitive chain of carries on native bridges gives $`a_j\to\pi_0>0`$ exponentially and $`b=\sup_{j\ge1}a_j<1`$. At any cut in a coordinate with $`1\le j<m`$, its conditional zero probability is $`a_j a_{m-j}/a_m\le b+o(1)`$ uniformly: one of $`j,m-j`$ is at least $`m/2`$. Thus at most $`n(b+o(1))^k`$ of the full bridges vanish at any cut between $`k`$ and $`n-k`$. At all earlier cuts a nonzero first digit keeps its coordinate nonzero until its second update. At all later cuts a nonzero final digit does the same when read backwards from the terminal zero. The first and last digits are in distinct coordinates; in a bridge of coordinate length $`m`$ either specified end is nonzero with probability $`1-\tfrac12u_{m-1}(\beta)/u_m(\beta)=1-(2\lambda)^{-1}+o(1)`$. This proves (2) if $`k\ge A_\beta\ln n`$, $`k=O_\beta(\ln n)`$, and $`A_\beta`$ is sufficiently large. In both the hyperbolic and general cases the full return probability is the product of coordinate probabilities of lengths $`\lfloor n/k\rfloor`$ and $`\lceil n/k\rceil`$, giving its asserted rate. [The carry chain and the golden value](when-two-binary-affine-walks-first-meet-again.md#the-sharp-correction-at-a-hyperbolic-unit)

## Realization on every sufficiently large prime dyad

For $`X<p\le2X`$ put $`N=\lfloor\log_2 X\rfloor`$. Choose a prime $`k\in[A_\beta\ln N,2A_\beta\ln N]`$ dividing neither $`N`$ nor $`N+1`$. There are $`(A_\beta+o(1))\ln N/\ln\ln N`$ primes in this interval; at most $`(2+o(1))\ln N/\ln\ln N`$ divide $`N(N+1)`$. Taking $`A_\beta>2`$ therefore accommodates both possible widths $`n=N+1,N+2`$. A positive proportion of primes in each large dyad admit a degree-one reduction $`y`$ of the fixed unit $`\beta`$ with order greater than $`\sqrt p`$. Brun–Titchmarsh discards only $`O(X/(k\ln X))`$ primes with $`p\equiv1\bmod k`$. At each remaining prime the unique $`k`$-th root $`x`$ of $`y`$ has the same order. It is a reduction of $`\alpha`$, since the minimal polynomial of $`\alpha`$ is the minimal polynomial of $`\beta`$ evaluated at $`T^k`$; in particular $`\ln M(\alpha)=H`$. If a signed difference of width at most $`n`$ is nonzero natively, its nonzero integral norm is at most $`n^{k\deg\beta}e^{nH}<p`$ for all sufficiently large $`X`$. Thus every endpoint and strict-interior equality used above transfers to the prime cycle. [High-order degree-one reductions of a fixed unit](when-small-strongly-connected-affine-graphs-lift-to-characteristic-zero.md#the-exact-limit-at-fixed-reductions-and-over-high-order-marks)

## The probabilities of nearby endpoints

There are $`3^k`$ distinct offsets $`z_\epsilon=\sum_{j<k}\epsilon_j x^{n+j}`$, $`\epsilon_j\in\{0,1,-1\}`$. Write $`m_j`$ for the number of the first $`n`$ sites in the residue class of $`n+j`$ modulo $`k`$. On the same primes and marks as above,

```math
 \frac{\nu_n(z_\epsilon)}{u_n}
   =\prod_{j:\,\epsilon_j\ne0}
        \left(\frac{2u_{m_j+1}(\beta)}{u_{m_j}(\beta)}-1\right).           \tag{3}
```

The extra site in each coordinate is exactly its next power $`\beta^{m_j}`$ after removal of the coordinate's common factor. If $`\nu_m^\beta`$ is the corresponding native difference law, adding one difference digit and using symmetry gives $`2u_{m+1}(\beta)=u_m(\beta)+\nu_m^\beta(\beta^m)`$. Independence now gives (3). The offsets are distinct natively by linear independence of the $`k`$ coordinates. The same norm argument through width $`n+k`$, allowing coefficients of absolute value at most two to compare offsets, preserves both distinctness and (3) modulo $`p`$. For a hyperbolic unit the factor in parentheses is $`2\lambda-1+O_\beta(\theta^{m_j})`$ with $`2\lambda-1>0`$. As $`k=O_\beta(\ln n)`$, uniformly over all $`3^k`$ offsets the ratio is $`(2\lambda-1)^{|\{j:\epsilon_j\ne0\}|}(1+o(1))`$. At the golden ratio a single changed coordinate gives a near-return probability $`(0.240597\ldots+o(1))u_n`$.

## What observations near the two ends can measure

There is a three-number upper bound requiring only ordinary collision probabilities. For $`n\ge2`$ put $`w_n=u_n-u_{n-1}+u_{n-2}/4`$. This is the probability of returning at $`n`$ with nonzero first and last digits, by subtracting each zero-digit condition and adding back their intersection. Thus $`f_n\le w_n`$. In the hyperbolic example above $`w_n/u_n\to(1-1/(2\lambda))^2`$, so the bound is asymptotically an equality there. More generally, put $`c_0=1`$ and $`c_j=-f_j`$ for $`j>0`$. For $`2s<n`$, the probability of a return with zero-free first and last $`s`$ strict cuts is exactly

```math
       \sum_{0\le i,j\le s} c_i c_j u_{n-i-j}.                           \tag{4}
```

Indeed the subtracted events of a first return at $`i\le s`$ are disjoint, as are the events of a last strict zero at $`n-j`$, $`j\le s`$. Their intersections consist of a strict bridge of length $`i`$, an arbitrary bridge of length $`n-i-j`$, and a strict bridge of length $`j`$. This gives (4) by independence and inclusion–exclusion.

Either individual killed boundary entry in (1) can actually vanish when the other is positive. Take the tribonacci unit $`\beta>1`$ satisfying $`\beta^3=\beta^2+\beta+1`$. An intermediate real state $`z`$ of a finite forward bridge must obey $`|z|<1/(\beta-1)`$ from the remaining digits. After an initial $`+1`$ only two negative digits can occur next, leading in turn to $`\beta-1`$ and $`1/\beta`$. At either of those first two transitions every larger digit produces modulus at least $`1+1/\beta>1/(\beta-1)`$. From $`1/\beta`$, a negative digit returns to zero and a zero digit restarts at $`+1`$. Reflection covers the opposite sign. Hence at $`n=1+3j`$, $`j\ge1`$, every strict return has opposite first and last digits and $`f_n=(1/4)(2/64)^j`$. Replacing $`\beta`$ by $`-\beta`$ alternates the digit signs, interchanging the two endpoint orientations when $`n`$ is even. At primes with $`n=\lceil\log_2p\rceil\equiv4\bmod6`$ this gives the two alternative vanishing entries at high-order reductions of the respective units on positive proportions of their dyads. The fixed-source norm bound applies since $`M(\pm\beta)=\beta<2`$: the cubic is irreducible and its other two roots are complex conjugates of modulus $`\beta^{-1/2}`$.

## Simultaneous cancellation for a linear window of boundary states

Fix an integer height bound $`B\ge1`$ and a nontorsion unit with $`H<(\ln2)/2`$. For some $`c=c_{\beta,B}>0`$, a positive proportion of the primes in every sufficiently large dyad have a mark of order above $`\sqrt p`$ with the following property at the original width. Put $`s=\lfloor cn\rfloor`$, $`t=n-2`$. Take **every** initial state $`y=\sum_{0\le i<s}a_i x^i`$ and terminal state $`z=\sum_{-1\le i<s}b_i x^i`$ with integral coefficients of absolute value at most $`B`$. Then

```math
       \nu_t(z-x^t y)=\nu_t(z+x^t y),
       \qquad f_n\ge c_\beta u_n .                                      \tag{5}
```

In particular the entire matrix of odd differences on these states vanishes. The real plastic unit $`\beta^3=\beta+1`$ realizes the strict measure hypothesis: its positive root is less than $`\sqrt2`$, and the other roots are a conjugate pair of modulus $`\beta^{-1/2}`$.

Choose a large fixed integer $`M>2R`$ and a prime $`k`$ in $`[N/(M+2/3),N/(M+1/3)]`$ by the prime number theorem. Take $`c=1/(24(M+1))`$. For either possible width, $`t`$ modulo $`k`$ is between $`k/3-3`$ and $`2k/3+2`$, and $`s<k/12`$ eventually. Thus the residue classes of exponents in $`t+[0,s)`$ and $`[-1,s)`$ are disjoint. At the full radical $`\alpha^k=\beta`$, change the sign of every difference digit lying in a coordinate used by $`y\alpha^t`$. This preserves the native law and sends the target $`z-y\alpha^t`$ to $`z+y\alpha^t`$, proving the first equality. Each coordinate has at least $`M-1`$ digits at width $`n`$. The two strict endpoint excursions and the interior bound $`n a^k`$ again prove the positive bridge fraction.

To transfer all these tests at once, let $`N_*=N+5+\lceil c(N+2)\rceil`$ and take one representative for each native endpoint formed with digits $`0,\ldots,2B+1`$ through width $`N_*`$. Multiplying by $`\alpha`$ clears the possible exponent $`-1`$; every polynomial equality in (5) becomes an equality of two words in this alphabet. The coordinate count bounds the number $`Y_*`$ of representatives by

```math
        \ln Y_*\le N_*H+O_{\beta,B}\bigl(k\ln(2+N_*/k)\bigr).
```

This follows by counting algebraic integers in each coordinate's conjugate box of radii $`O_{\beta,B}((2+j)\max(1,|\sigma\beta|)^j)`$ for $`j`$ digits. For sufficiently large fixed $`M`$ the strict measure margin gives $`Y_*^2\le X^{1-\delta}`$ with $`\delta>0`$. The nonzero norm of a difference of distinct representatives has logarithm $`O_{\beta,B}(k\ln N_*+N_*H)`$. It has only $`O_{\beta,B}(\ln N_*)`$ prime divisors in the dyad. Removing these primes for all pairs costs $`o(X/\ln X)`$. The surviving marks preserve the entire bounded-digit partition: native equality specializes at every mark, and distinct representative classes stay distinct. Deleting $`p\equiv1\bmod k`$ and taking high-order reductions of the fixed $`\beta`$ as above leaves the asserted positive proportion. This proves (5) simultaneously for the stated initial and terminal states.
