# The full Fourier spectrum at the adapted cusp

Use the unweighted joint binary and quaternion input with its original probability norm. Let $`d`$ be the even degree of the trace field $`F`$ of a Salem number bounded by $`B`$, $`D=|\mathrm{disc}(F)|`$, and $`r=D^{1/d}`$. The quaternion algebra is totally definite and split at every finite place. Let $`T`$ restrict the synthesis to the entire embedded region $`\prod_\sigma y_\sigma>1/D`$ on the identity finite patch at the adapted cusp. Write $`h`$ for the binary packet size, $`L`$ for the primitive translation length, and $`\kappa'`$ for the compact mass. Put $`\mathcal G=hL T^*T`$. Within this patch, let $`T_{\rm mix}`$ take the terms of the product with a **nonconstant quaternion coefficient**.

Along sequences with $`d\to\infty`$ and $`r\to\infty`$, for each $`0<\epsilon<1`$,
```math
 \mathop{\rm tr}\mathcal G\le C_B^d\frac{\kappa'}L D^{-2},
 \qquad hL\|T_{\rm mix}\|_{\rm HS}^2
       \le C_B^d\frac{\kappa'}L D^{-3}.            \tag{FC1}
```
Order the eigenvalues of $`\mathcal G`$ decreasingly and extend them by zeros. Uniformly in the packet rank, for every $`m\ge1`$,
```math
 \sum_{j>m}\lambda_j\le C_{B,\epsilon}^d\frac{\kappa'}L D^{-2}m^{-1+\epsilon},
 \qquad
 \lambda_m\le C_{B,\epsilon}^d\frac{\kappa'}L D^{-2}m^{-2+\epsilon}.
                                                                         \tag{FC2}
```
For the input Gram $`\mathcal G_{\rm pr}`$ restricted to $`N\eta<5^d`$, the full horizontal spectrum has
```math
 \limsup\left(\frac{\|\mathcal G-\mathcal G_{\rm pr}\|}{\|\mathcal G_{\rm pr}\|}\right)^{1/d}
 \le\frac15,\qquad
 \limsup\left(\frac{\mathop{\rm tr}(\mathcal G-\mathcal G_{\rm pr})}
                    {\mathop{\rm tr}\mathcal G_{\rm pr}}\right)^{1/d}
 \le\frac15.                                                            \tag{FC3}
```
These estimates concern this physical cusp region. To bound the full period covariance one must also control its complement and the other finite patches. [Adapted cusp and its measure EC2–EC3](covariance-outside-the-unit-return-sector.md#a-cusp-at-the-adapted-compact-level). [Protected Gram PF6–PF13](protected-fourier-modes-on-the-principal-packet.md).

## The coefficient at an output frequency

Write $`b_\alpha=(a_\alpha(H_a))_a`$ for the binary row at the totally positive frequency $`\alpha`$. The exact orbit estimate gives $`\|b_\alpha\|_2\le 2\tau_F((\alpha))/L`$, including all binary classes. In fact an eligible integral relative ideal for this exact generator belongs to one binary class, and its at most two signed primitive orbits each have absolute coefficient at most $`1/L`$. Write $`r_i(\nu)`$ for the number of norm-$`\nu`$ vectors in quaternion lattice $`M_i`$, with proper-genus probability $`\pi_i`$. At the identity finite patch its series has coefficient $`1`$ at zero and $`r_i(\nu)`$ at $`4\nu`$: the finite condition is membership in $`2M_i`$. The adapted compact acts by a common unit phase on the product line, including its translated inputs. Class phases may be absorbed in input coordinates. Thus the nonconstant row at $`\eta`$ is the vector with components
```math
         V_{\eta,a,i}=\sum_{\nu\in S_\eta}a_{\eta-4\nu}(H_a)r_i(\nu),
 \qquad S_\eta=\{\nu\in O_F:0<4\nu_\sigma<\eta_\sigma
                              \text{ at every real place}\}.             \tag{FC4}
```
We may take absolute values of the binary coefficients for upper bounds. No cancellation or equal phase between different summands is assumed. The squared row norm below is $`\sum_a\sum_i\pi_i|V_{\eta,a,i}|^2`$. The full row is $`V_\eta+b_\eta`$, with $`b_\eta`$ constant in $`i`$. The $`1/\sqrt h`$ in the synthesis cancels against $`h`$ in the normalized Gram. [Literal finite cutoff and scalar covariance](all-binary-genus-covariance.md#8-the-literal-line-level-and-the-exact-cusp-measure). [Exact-generator binary coefficients](all-binary-genus-covariance.md#10-all-binary-coefficients-in-the-unchanged-norm-window).

Put $`A=N_{F/\mathbb Q}\eta`$. The box ensures $`N\nu,N(\eta-4\nu)\le A`$, also a consequence of norm superadditivity PF2. For each $`t>0`$, $`\tau_F(\mathfrak a)\le C_t^d(N\mathfrak a)^t`$ for all integral ideals. Indeed $`e+1\le q^{te}`$ for $`q\ge2^{1/t}`$, and the remaining prime ideals lie over finitely many rational primes depending on $`t`$, with at most $`d`$ choices above each. The triangle inequality in binary row space at each $`i`$, then averaging, gives
```math
 \|V_\eta\|^2\le \frac{C_t^d A^t}{L^2}
               \mathbb E_i\left(\sum_{\nu\in S_\eta}r_i(\nu)\right)^2. \tag{FC5}
```
Here the divisor estimate is used with exponent $`t/2`$. This step retains the Hilbert–Schmidt norm across every input class.

## The mixed row for an ideal of moderate norm

Define $`P(A)=\sqrt A+A/\sqrt D`$. In this section assume $`1\le A\le D^2`$. The translated-box estimate GI1 gives $`|S_\eta|\le C^dP(A)`$. In expanding the square in FC5, first consider ordered pairs of vectors independent over $`F`$. For fixed norms $`\nu,\nu'`$ their polar entry $`\rho\in O_F`$ has $`|\rho_\sigma|<2\sqrt{\nu_\sigma\nu'_\sigma}`$. The product of the half-widths is at most $`2^d A`$, so GI1 again gives at most $`C^dP(A)`$ entries. The Gram discriminant satisfies $`|N(\rho^2-4\nu\nu')|\le4^d A^2\le D^5`$ eventually. SM2 bounds each positive-definite Gram mean by $`C_B^d A/D^{5/2}`$. Summing over the entries and the two norm indices bounds the independent mean by $`C_B^d A P(A)^3/D^{5/2}`$. [Translated boxes GI1](gaussian-interpolation-for-short-perpendiculars.md#primal-and-dual-estimates). [Uniform Gram estimate SM2](second-moment-of-realized-rank-one-returns.md#a-genus-mean-with-an-exponential-constant-at-polynomial-discriminant-size).

For dependent pairs the ratio $`\nu'/\nu`$ must be a square in $`F`$. For such a ratio the exact genus contribution is $`2\sigma_1(\gcd((\nu),(\nu')))/M`$, where $`M=D^{3/2}\zeta_F(2)/(4\pi^2)^d`$. This follows by requiring the first vector to lie in the denominator ideal of a scalar square root times $`M_i`$. In particular common factors in the norms are retained. Group the indices by the integral ideal $`\mathfrak n=(\nu)`$ and let $`k_{\mathfrak n}`$ be their number in $`S_\eta`$. Unlike the distinct generating ideals in the binary-vector construction, these multiplicities need a bound. Subdivide the first coordinate of the box for $`\nu`$ into $`\lfloor A/(4^dN\mathfrak n)\rfloor+1`$ equal strips. Two distinct indices generating $`\mathfrak n`$ in one strip would have difference in $`\mathfrak n`$ of absolute norm less than $`N\mathfrak n`$. Hence
```math
               k_{\mathfrak n}N\mathfrak n\le 2 A,
       \qquad \sum_{\mathfrak n} k_{\mathfrak n}=|S_\eta|.              \tag{FC6}
```
Enlarge each squareclass to an ideal parity class $`\mathfrak n=\mathfrak b\mathfrak a^2`$ with fixed squarefree part $`\mathfrak b`$. On distinct ideals of this class the symmetric kernel
```math
       W_{\mathfrak n,\mathfrak n'}=
        \frac{N\gcd(\mathfrak n,\mathfrak n')}{\sqrt{N\mathfrak n\,N\mathfrak n'}}
```
has every row sum at most $`C_B^d`$. In fact for a fixed $`\mathfrak a`$ and $`\mathfrak h=\gcd(\mathfrak a,\mathfrak a')`$ the summand is $`1/(N(\mathfrak a/\mathfrak h)N(\mathfrak a'/\mathfrak h))`$. The two quotient ideals determine $`\mathfrak a'`$ and the product of their norms is at most $`A`$. Rankin's inequality bounds the row by $`A^{1/\log d}\zeta_F(1+1/\log d)^2\le C_B^d`$, by LF2 and SM4. The polynomial-discriminant divisor estimate gives $`\sigma_1(\mathfrak g)\le C_B^dN\mathfrak g`$ for each greatest common divisor here. Apply the row bound to the vector $`(k_{\mathfrak n}\sqrt{N\mathfrak n})_{\mathfrak n}`$ and sum the parity classes. The dependent contribution is at most
```math
 \frac{C_B^d}{M}\sum_{\mathfrak n} k_{\mathfrak n}^2 N\mathfrak n
       \le C_B^d\,\frac{A P(A)}{D^{3/2}} .
```
[Prescribed content and the greatest-common-divisor kernel](mass-of-self-returns-from-binary-vectors.md#first-and-second-moments). [Divisors and the field Euler product SM3–SM4](second-moment-of-realized-rank-one-returns.md).

For these moderate norms SM3 gives $`\tau_F((\eta-4\nu))\le C_B^d`$ in FC5, since $`N(\eta-4\nu)\le D^2`$. Combining this sharper bound with the independent estimate gives
```math
 L^2\|V_\eta\|^2\le C_B^d
 \begin{cases}
    (A/D)^{3/2}, & 1\le A\le D,
    \\ (A/D)^4, & D\le A\le D^2 .
 \end{cases}                                                            \tag{FC7}
```
In the first range the independent power is $`(A/D)^{5/2}`$, and in the second range the dependent power is $`(A/D)^2`$.

## High frequencies and the rank estimate

For $`A>D^2`$ a direct packing bound suffices. At the real places rescale the four-dimensional Euclidean norm of $`M_i`$ by $`\nu_\sigma^{-1/2}`$ in length. Each norm-$`\nu`$ vector then has total length $`\sqrt d`$. The squared norm of a nonzero difference before rescaling is a totally positive algebraic integer. The arithmetic–geometric mean inequality gives distance at least $`\sqrt d\,(N\nu)^{-1/(2d)}`$ in the rescaled space. Disjoint balls of half this radius in $`4d`$ dimensions give $`r_i(\nu)\le (1+2(N\nu)^{1/(2d)})^{4d}\le 3^{4d} A^2`$. Now $`|S_\eta|\le C^d A`$ and FC5 gives $`L^2\|V_\eta\|^2\le C_t^d A^{6+t}`$.

For any $`u\ge0`$, the product-height restriction in PF6 gives
```math
 J_d((A/D)^{1/d})\le (D/A)^u
              \left(\frac{\Gamma(2+u)}{(4\pi)^{2+u}}\right)^d .
                                                                         \tag{FC8}
```
This follows by multiplying the unit integrand cutoff by $`(D\prod y_j/A)^u`$ on its support. Set $`u=0,4,12`$ on the three successive norm ranges. In the last range $`A^6(D/A)^{12}\le1`$. Thus the product of $`J_d`$ with the mixed squared row norm is at most $`C_{B,t}^d A^t/L^2`$ everywhere, with the additional factor $`(A/D)^{3/2}`$ up to $`D`$. The same uniform bound holds for the full row by the binary divisor estimate and the triangle inequality.

Horizontal Parseval and unfolding by base-unit squares give the positive sum of row Grams with weights
```math
 \frac{\kappa' L}{2V_{\rm src}\sqrt D}\,
         A^{-2}J_d((A/D)^{1/d}),\qquad
             V_{\rm src}=D^{3/2}\zeta_F(2)/\pi^d.                     \tag{FC9}
```
This is PF7 applied to the literal product coefficients. There are at most $`2^{d-1}`$ positive generators of an ideal modulo unit squares. Put $`u=1/\log d`$. For norms up to $`D`$, FC7 and the zeta sum give
```math
 D^{-3/2}\sum_{N\mathfrak n\le D}(N\mathfrak n)^{-1/2}
 \le D^{-1+u}\zeta_F(1+u)\le C_B^d/D .
```
The last bound uses LF2 and SM4. For $`D<N\mathfrak n\le D^2`$ the same bound follows from $`(N\mathfrak n)^{-2}\le D^{-1+u}(N\mathfrak n)^{-1-u}`$ and FC7–FC8. Above $`D^2`$ take $`t=1/8`$ in the packing bound, so the summands are at most a constant to the degree times $`(N\mathfrak n)^{-15/8}\le D^{-1}(N\mathfrak n)^{-11/8}`$. Now $`\zeta_F(11/8)\le\zeta(11/8)^d`$. Thus FC9 proves the exact mixed discriminant power in FC1. For the full trace the sum of $`(N\mathfrak n)^{-2+t}`$ over all ideals is at most $`\zeta(2-t)^d`$. Fixing $`t=1/8`$ proves the first assertion of FC1.

For any fixed $`0<t<1/4`$, the full squared Hilbert–Schmidt mass above any ideal norm $`X\ge1`$ is at most $`C_{B,t}^d(\kappa'/L)D^{-2}X^{-1+2t}`$ by the same tail sum. The lower rows number at most $`C_t^d X^{1+t}`$ by the positive-generator bound and $`\zeta_F(1+t)`$. Dropping those rows leaves the indicated positive trace, so the variational principle bounds the eigenvalue sum beyond their rank by this trace. For $`m\ge C_t^d`$ use $`X=(m/C_t^d)^{1/(1+t)}`$. For smaller $`m`$ increase the base constant in the total trace estimate. Taking $`t`$ small enough that $`(1-2t)/(1+t)\ge1-\epsilon`$ gives the first inequality of FC2. Monotonicity of the eigenvalues applied from $`\lfloor m/2\rfloor`$ to $`m`$ gives the second.

## The protected fraction of the spectrum

The Gram difference in FC3 is positive because it restricts the **output** to $`A\ge5^d`$. At these frequencies split the output into the pure-binary term and FC4. For the pure-binary Gram above the cutoff, PF12 and FC9 bound its operator norm divided by $`B_{\rm ad}`$ by
```math
        g_E\sum_{N\mathfrak n\ge5^d}
                    \frac{\tau_F(\mathfrak n)^2}{(N\mathfrak n)^2}
       \le g_E\,5^{-(1-t)d}\frac{\zeta_F(1+t)^4}{\zeta_F(2+2t)},
       \qquad 0\lt t<1 .
```
Here $`g_E\le2`$ and the estimate uses the same positive binary matrices as PF12 at every frequency. For the trace, let $`U=O_F^{\times,+}\cap N_{E/F}(E^\times)`$ and $`U_E=O_F^{\times,+}\cap N_{E/F}(O_E^\times)`$. At a given ideal, any two generators with nonzero binary rows differ by a member of $`U`$, since each occurs as the relative norm of a vector in $`E`$. Thus at most $`[U:O_F^{\times2}]=g_E[U:U_E]`$ rows contribute. Each has squared norm at most $`4\tau_F(\mathfrak n)^2/L^2`$. PF13 gives exact trace $`g_E[U:U_E] B_{\rm ad}`$ for the unit-ideal Gram on the full packet. Dividing the pure-binary high trace by this unit trace cancels the generator factor, leaving the same ideal tail. The field Euler bound is $`\zeta_F(1+t)=\exp(o_{B,t}(d))`$ at every fixed $`t>0`$. PF13 gives $`\|\mathcal G_{\rm pr}\|\ge B_{\rm ad}`$ and $`\mathop{\rm tr}\mathcal G_{\rm pr}\ge B_{\rm ad}`$, while PF6 gives $`B_{\rm ad}\ge c^d(\kappa'/L)D^{-2}`$ for an absolute $`c>0`$ eventually. By FC1 the mixed Gram divided by $`B_{\rm ad}`$ then tends to zero in degree-root. The squared norm of the sum of the pure-binary and mixed restrictions is at most twice the sum of their squared norms, also in Hilbert–Schmidt norm. Taking degree-root upper limits and then $`t\downarrow0`$ proves FC3. [Protected operator PF12–PF13](protected-fourier-modes-on-the-principal-packet.md#5-joint-bound-over-every-binary-class). [Fixed-argument field Euler bounds](relative-lvalue-damping.md).
