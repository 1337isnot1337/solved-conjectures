# The duration of nearly lossless transmission in the affine walk

For an odd prime $`p`$ and a multiplier $`x\ne0`$, the difference of two independent fair binary affine walks has Fourier evolution $`De_h=w(h)e_{xh}`$, where $`w(h)=\cos^2(\pi h/p)`$. Write

```math
 F_m(h)=\prod_{j=0}^{m-1}w(x^jh),\qquad
 N_m(\epsilon)=\#\{h\in\mathbb F_p:F_m(h)\ge e^{-\epsilon}\}.
```

These are transmission amplitudes. At each frequency one may couple the continuing channel to a fresh exterior channel with orthogonal matrix having rows $`(w,\sqrt{1-w^2})`$ and $`(\sqrt{1-w^2},-w)`$. The amplitude continuing for $`m`$ steps is exactly $`F_m`$. Its mean over $`h`$ is the probability that two independent binary words have equal endpoints. Write $`T_{p,x}(\epsilon)`$ for the largest $`m\ge0`$ for which some **nonzero** channel has $`F_m(h)\ge e^{-\epsilon}`$. Products decrease with time and the product on each nonzero cycle is strictly below one, so this maximum is finite.

Fix a nontorsion algebraic unit $`\alpha`$ of degree $`d`$ with minimal polynomial $`P`$. Put $`H=\ln M(\alpha)`$, and let $`s`$ count all its conjugates of modulus one, counting both members of a complex pair. At **every** prime reduction $`P(x)=0\bmod p`$, for $`m\ge d`$ and $`0<\epsilon\le\epsilon_P`$ with $`\epsilon_P>0`$ sufficiently small,

```math
 \begin{aligned}
 V_m&=p\,\epsilon^{d/2}e^{-(m-1)H}m^{-s/2},
 \\ N_m(\epsilon)&\asymp_P 1+V_m,\qquad
 N_m(\epsilon)=1\quad\text{if }V_m\lt c_P .
 \end{aligned}                                                        \tag{1}
```

In particular, for fixed such loss tolerance, or for tolerances in this range with $`\ln(1/\epsilon)=o(\ln p)`$,

```math
 H T_{p,x}(\epsilon)=\ln p+\tfrac d2\ln\epsilon-\tfrac s2\ln\ln p+O_P(1).
                                                                        \tag{2}
```

The $`s/2`$ correction distinguishes a Salem source of degree $`d`$, where $`s=d-2`$, from a Pisot source, where $`s=0`$. The constants in (1) and (2) depend on the source. The proof below also gives an exact extremal statement as the source varies.

## Reading a channel at a single real phase

Work on the nonzero Fourier modes. Let $`B=(I-DD^*)^{1/2}`$, $`C=(I-D^*D)^{1/2}`$ and $`G(z)=(I-zD)^{-1}`$. The matrix with block rows $`(D,B)`$ and $`(C,-D^*)`$ is unitary, by $`DC=BD`$ and the defect identities. Its stationary scattering matrix is $`S(z)=-D^*+zCG(z)B`$. This follows by summing all internal propagations for $`|z|\lt1`$, then extending to $`|z|=1`$. Every nonzero cycle has spectral radius strictly below one. For $`q=\mathrm{ord}_p(x)`$ and $`1\le m\le q-2`$, at *every* $`|z|=1`$,

```math
       F_m(h)=z^{-m}\frac{C_{hh}}{C_{x^mh,x^mh}}\,
                     \frac{S(z)_{x^mh,h}}{S(z)_{h,h}}.                  \tag{3}
```

Indeed $`B`$ and $`C`$ are positive diagonal, and $`-D^*`$ only contributes at displacement minus one. Summing the cycle gives $`G(z)_{x^mh,h}=z^m F_m(h)/(1-z^qF_q(h))`$ and $`G(z)_{h,h}=1/(1-z^q F_q(h))`$. In particular phase zero suffices. This scattering realization uses the full difference walk on nonconstant modes. The walk killed at physical state zero has its own scalar response. [Scattering at the physical puncture](the-fair-binary-collision-at-one-physical-scattering-frequency.md)

## Energy and the trace lattice

Let $`y_j=[hx^j]_p/p`$ be the centered phases, and put $`\mathcal E_m=\sum_{j<m}y_j^2`$. Since $`-2\ln\cos(\pi y)\ge\pi^2y^2`$ for $`|y|<1/2`$, a counted channel has $`\mathcal E_m\le\epsilon/\pi^2`$. Conversely, $`\mathcal E_m\le c\epsilon`$ suffices for an absolute $`c>0`$ if $`\epsilon\le1`$, by Taylor's inequality on $`[-1/4,1/4]`$. Choose $`\epsilon_P`$ so small that $`\|P\|_1\sqrt{\epsilon_P}/\pi<1`$. The $`P`$-recurrence applied to the centered phases on every available shift then gives an integer of absolute value below one, hence zero.

Put $`O=\mathbb Z[\alpha]`$, $`I=\ker(O\to\mathbb F_p)`$, and write $`I^\vee`$ for its trace-dual lattice. The first $`d`$ phases determine a unique $`v\in\mathbb Q(\alpha)`$ by $`\mathrm{Tr}(v\alpha^j)=y_j`$, $`0\le j\lt d`$. Modulo integers, this functional on $`O`$ is evaluation at $`x`$ times $`h/p`$, so $`v\in I^\vee`$. The recurrence gives the same traces through all $`m`$ sites. Conversely every $`v\in I^\vee`$ defines such a character of $`O/I`$. Lattice points with squared trace sum at most $`c\epsilon`$ yield counted channels. Taking the energy small makes their traces centered and the first $`d`$ traces distinguish them. The covolume of $`I^\vee`$ in real embedding coordinates is $`c'_P/p`$ since $`[O:I]=p`$.

For each conjugate $`\beta`$ give its embedding the weight

```math
 b_\beta=
 \begin{cases}
  1,&|\beta|<1,
  \\ \sqrt m,&|\beta|=1,
  \\ |\beta|^{m-1},&|\beta|>1 .
 \end{cases}
```

With $`v_\beta`$ the corresponding embedding, one has for every $`m\ge d`$

```math
 \sum_{j\lt m}|\mathrm{Tr}(v\alpha^j)|^2
             \asymp_P\sum_\beta b_\beta^2 |v_\beta|^2 .                 \tag{4}
```

To see both bounds, normalize each column $`(\beta^j)_{j<m}`$ by $`1`$, $`\sqrt m`$ or $`\beta^{m-1}`$ in the three respective cases. The contracting columns converge in their Gram matrix to distinct geometric sequences on the nonnegative integers. Reversing time does the same for the expanding columns, with ratios $`1/\beta`$. Each limiting Gram matrix is positive definite by the Vandermonde determinant. Cross terms between the two ends tend to zero by exponential localization, and their inner products with normalized unit-circle columns are $`O_P(m^{-1/2})`$. The neutral block tends to the identity by the finite geometric sum. This gives (4) for large $`m`$, and the first $`d`$ rows are invertible for every remaining $`m`$.

The product of the $`b_\beta`$ over all embeddings is $`J_m=e^{(m-1)H}m^{s/2}`$. In the coordinates $`(b_\beta v_\beta)`$ the lattice has covolume $`c'_P J_m/p`$. A ball of radius $`c''_P\sqrt{\epsilon}`$ in these coordinates suffices for transmission, by (4). Translating the half-sized ball and averaging over a fundamental domain gives at least its volume divided by the covolume many lattice points in some translate. Subtract one of them to put that many points in the original ball. Together with zero this proves the lower bound in (1).

For the converse, $`vI\subset O^\vee=P'(\alpha)^{-1}O`$. For nonzero $`v`$, multiplication by $`P'(\alpha)v`$ maps $`I`$ into $`O`$. Its image has integer index $`p|N(P'(\alpha)v)|\ge1`$. Thus every nonzero scaled lattice vector has sup norm at least $`c_P(J_m/p)^{1/d}`$ by taking the product of its coordinates, with complex coordinates counted twice. The counted points lie in a ball of radius $`C_P\sqrt{\epsilon}`$ by (4). Packing at this separation gives $`N_m\ll_P(1+V_m^{1/d})^d`$ and excludes any nonzero point when $`V_m`$ is sufficiently small. This proves (1). Existence when $`V_m`$ is sufficiently large and nonexistence when it is sufficiently small place the last transmission within $`O_P(1)`$ of the solution of $`mH+(s/2)\ln m=\ln p+(d/2)\ln\epsilon`$. Under the stated tolerance assumption $`m\asymp_P\ln p`$, giving (2).

## The extremal duration over all high-order multipliers

Let $`h_*`$ be the infimum of $`\ln M(\alpha)`$ over nontorsion algebraic units. For any $`\epsilon_p\to0`$ with $`\ln(1/\epsilon_p)=o(\ln p)`$,

```math
 \limsup_{p\to\infty}\ \max_{\mathrm{ord}_p(x)>\sqrt p}
          \frac{T_{p,x}(\epsilon_p)}{\ln p}=\frac1{h_*},                \tag{5}
```

interpreting the right side as infinity if $`h_*=0`$. Thus a uniform finite upper bound for this single near-lossless transmission time, in units of $`\ln p`$, would prove Lehmer. Equation (5) does not supply that upper bound.

For the lower estimate, each fixed unit has reductions of order above $`\sqrt p`$ on a positive proportion of primes in every sufficiently large dyadic interval, by the splitting and order sieve. Apply (2) at such reductions and then take the supremum over units. [High-order reductions and the prime quantifiers](when-small-strongly-connected-affine-graphs-lift-to-characteristic-zero.md#the-exact-limit-at-fixed-reductions-and-over-high-order-marks)

For the upper estimate suppose that $`m=\lfloor C\ln p\rfloor`$ steps survive at a nonzero $`h`$, for fixed $`C>0`$. Set $`z_j=p y_j`$ and $`r=\lceil3\ln p/\ln(1/\epsilon_p)\rceil=o(m)`$. The integer Hankel matrix with entries $`z_{i+j}`$, $`0\le j\lt r`$, $`0\le i\le m-r`$, has rank below $`r`$ over the rationals. Indeed each maximal minor is divisible by $`p^{r-1}`$, since all its columns are proportional modulo $`p`$. Each selected column has Euclidean norm at most $`p\sqrt{\epsilon_p}/\pi`$ by the total energy bound. Hadamard's inequality makes every such minor strictly smaller than $`p^{r-1}`$ for large $`p`$.

Select a nonzero integral column dependence with smallest and largest occupied indices $`a,b`$. It provides a recurrence with nonzero endpoints for $`z_a,\ldots,z_{m-r+b}`$, an interval of length $`m'\ge m-r+1`$. Extend this interval bilaterally over the rationals using that recurrence. Its primitive minimal polynomial $`D_0`$ has degree $`1\le k\lt r`$ because every observed $`z_j`$ is nonzero. It is marked at $`x`$ by reducing its first equation modulo $`p`$.

The mixed Hankel determinant bound, now using the total energy instead of a per-site bound, gives

```math
 M(D_0)^{m'-2k+1}\le p(2\sqrt{\epsilon_p}/\pi)^k .                    \tag{6}
```

Indeed form the first and last consecutive $`k`$-square Hankel matrices $`U,V`$ on this interval. The first is invertible by minimality and $`V`$ is its image under $`m'-2k+1`$ companion shifts. Every coefficient of $`\det(YU-V)`$ is divisible by $`p^{k-1}`$ by column proportionality, including the determinants with mixed first and last columns. The primitive part of this polynomial has Mahler measure $`M(D_0)^{m'-2k+1}`$ by the companion resultant. Each column of $`YU-V`$ on the unit circle has norm at most $`2p\sqrt{\epsilon_p}/\pi`$, giving (6). [Companion resultant and primitivity](recovering-a-common-integer-recurrence-from-one-narrow-orbit.md#one-survivor-supplies-the-polynomial)

An irreducible primitive factor of $`D_0`$ marked at $`x`$ cannot be cyclotomic. If $`\Phi_j(x)=0\bmod p`$ then $`j\ge\mathrm{ord}_p(x)>\sqrt p`$, whereas $`\varphi(j)\ge\sqrt{j/2}`$ exceeds $`r`$ eventually. The marked factor has nonzero constant coefficient. If either endpoint coefficient has absolute value above one its measure is at least two. Otherwise it defines a nontorsion algebraic unit. Since the golden ratio gives $`h_*<\ln2`$, in both cases $`\ln M(D_0)\ge h_*`$. Applying (6) yields $`(m-O(r))h_*\le\ln p`$. When $`h_*>0`$ this excludes every fixed $`C>1/h_*`$ for large $`p`$ and proves (5).
