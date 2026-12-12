# The maximum length and number of integral interlacing prefixes

Let $`h>0`$, $`t=2\cosh h`$ and $`k\ge1`$ be an integer. Write $`u_0=0`$, $`u_1=k`$. Call an integer list $`u_2,\ldots,u_{m+1}`$ feasible at $`t`$ if some even positive circle measure $`\mu`$ of mass $`k`$ satisfies
```math
 u_j=\int\frac{\cosh(jh)-\cos(j\theta)}{\cosh h-\cos\theta}\,d\mu(\theta)
 \qquad(0\le j\le m+1).
```
This is the divided-difference functional on the integral Chebyshev basis. When $`m`$ does not exceed the number of coefficients below the leading coefficient $`k`$, the list specifies the first $`m`$ of them in the interlacing simplex on the compact conjugates of a Salem number.

**At each fixed positive integral leading coefficient $`k`$, the maximum feasible length has order $`1/h`$.** There are constants $`B_k<\infty`$ and $`h_k>0`$ such that every integral list on the full circle satisfies $`m\le B_k/h`$ when $`0<h<h_k`$. The argument gives the explicit bound $`m<133/h`$ at $`k=1`$. The circle attains $`m\ge c/h`$ for every fixed $`0<c<2y_0`$ and all sufficiently small $`h`$, where $`y_0\tanh y_0=1`$ and $`2y_0\approx2.39936`$. Along any sequence of Salem bases tending to one, strictly positive weights on the actual compact nodes attain the same lower bound eventually. Both lower bounds follow by multiplying the level-one weights by $`k`$. The proof gives no numerical dependence of $`B_k`$ on $`k`$.

**There are at most $`O((m+1)^9)`$ feasible integral lists at leading coefficient one.** The corresponding bound at leading coefficient $`k`$ is $`O_k((m+1)^{16k^2})`$. A list specifies at most one compact interlacer when all its coefficients are included. The counting argument also gives an explicit enumeration and a polynomial bound for the union as the trace varies across an interval of length $`O(m^{-2})`$ at $`2`$.

For the count one can take any real $`t`$ and use the equivalent positivity condition
```math
 c_0=k,\qquad c_j=(u_{j+1}+u_{j-1}-tu_j)/2,\qquad
 T_{m+1}=(c_{|i-l|})_{0\le i,l\le m}\succeq0.
```
A positive measure gives this matrix as a Gram matrix. Conversely realize a positive semidefinite matrix by Gram vectors. Shifting the first $`m`$ vectors to the last $`m`$ vectors is an isometry of their spans. Extend this to a unitary on the joint ambient space, take its spectral measure at the first vector and average with reflection. For $`t=2\cosh h`$, the displayed integral and the given list then solve the same second-order recurrence with $`u_0=0,u_1=k`$ and these cosine moments.

## The finite Fourier obstruction at every leading coefficient

Set $`A=\int(\cosh h-\cos\theta)^{-1}\,d\mu`$ and $`a=(\cosh h-1)A`$. For each fixed $`k`$, uniformly over the measure and every integer vector, all sufficiently small $`h`$ satisfy
```math
 hm < \log(1/a)+C_k
      \le 2\log(1/h)+O_k(1).
 \tag{1}
```
An explicit choice is $`N=\lceil 4 e^{8\pi k}\rceil`$, $`t_k=[1000(k+1)N^2]^{-1}`$, $`C_k=\log[4/(Nt_k^2)]+2Nt_k`$, with $`0<h\le t_k/2`$. In particular the compact interlacing simplex has no point with its first $`m`$ coefficients integral at leading coefficient $`k`$ once $`m`$ exceeds the horizon. This is an upper bound on the possible length.

Extend the finite list evenly by $`u_{-j}=u_j`$. The integer second differences $`r_j=u_{j+1}+u_{j-1}-2u_j`$, $`0\le j\le m`$, satisfy $`r_0=2k`$ and
```math
 r_j=2a\cosh(jh)+\widehat\nu(j),\qquad
 d\nu=\frac{2(1-\cos\theta)}{\cosh h-\cos\theta}\,d\mu(\theta),
 \qquad \nu(\mathbb T)=2(k-a).
```
Here $`k\tanh^2(h/2)\le a\le k`$. The term $`a e^{-jh}`$, for $`j\ge0`$, is the Fourier transform of $`a`$ times the Poisson probability at $`e^{-h}`$. Thus $`r_j=a e^{jh}+\widehat\sigma(j)`$ with $`\sigma\ge0`$ and $`\|\sigma\|=2k-a\le2k`$.

We give the finite block in the single-real-mode curvature argument of [Integer moments with finitely many rotating expanding conjugates, “Aligning the phases and locating a Fourier block”](integer-moments-with-finitely-many-rotating-expanding-conjugates.md). Take $`q=\lfloor t_k/h\rfloor`$, so $`t_k/2\le v=qh\le t_k`$. After pushing $`\sigma`$ forward under $`z\mapsto z^q`$, the expanding term on this progression is $`F(x)=a e^{vx}`$. Put $`x_0=v^{-1}\log(1/(Na v^2))>0`$, $`b=\lfloor x_0\rfloor`$. Then $`F''(x_0)=1/N`$. On $`[b,b+2N]`$,
```math
 |F''(x)-1/N|\le (e^{2Nv}-1)/N\le4v.
```
Taylor expansion at $`b`$ gives $`|F(b+s)-F(b)-sF'(b)-s^2/(2N)|\le8N^2v`$ for $`0\le s\le2N`$. Therefore the matrix $`(e^{2\pi\mathrm{i}F(b+r+s)})_{0\le r,s<N}`$ is entrywise within $`1/4`$ of the matrix $`(e^{2\pi\mathrm{i}rs/N})_{0\le r,s<N}`$ after unit diagonal multiplications on each side. Indeed $`2\pi\cdot8N^2t_k<1/4`$.

If $`q(b+2N-2)\le m`$, integrality identifies these entries with Fourier coefficients, at indices $`b+r+s`$, of the convolution exponential of $`-2\pi i`$ times the pushed measure. Its total variation is at most $`e^{4\pi k}`$. Every character contributes a rank-one matrix with row and column vector norms $`\sqrt N`$. Pairing with the diagonally modified Fourier matrix therefore has absolute value at most $`e^{4\pi k}N^{3/2}\le N^2/2`$. Entrywise approximation gives real part at least $`3N^2/4`$, a contradiction. Consequently $`hm < v(x_0+2N)\le\log(1/a)+C_k`$, proving (1).

## The sharp order at leading coefficient one

At $`k=1`$ there is an absolute $`C`$ such that every feasible integer vector satisfies
```math
                         m\lt C/{h}                                                \tag{2}
```
for all sufficiently small $`h>0`$, already on the full circle. For genuine Salem bases tending to one, the [actual-node construction](an-integral-projection-of-growing-rank-for-compact-salem-interlacers.md#transferring-the-subcritical-range-to-the-conjugates) with $`u_j=j`$ attains $`m\ge c/h`$ for each fixed $`0<c<2y_0`$, where $`y_0\tanh y_0=1`$, eventually (choose a slightly larger constant first). Thus the maximum over all integral coefficient vectors has order $`1/h`$, with absolute constants. The assertion concerns the length of a prefix.

Take $`h\le\min(t_k/2,1/100)`$, $`b=\lceil1/h\rceil`$ and $`s=6b`$. Suppose $`m\ge s-1`$, so all integers $`r_0,\dots,r_{s-1}`$ and all $`u_0,\dots,u_s`$ are available. The symmetric Toeplitz matrix $`R=(r_{|i-l|})_{0\le i,l<s}`$ has diagonal two. If $`R`$ were positive semidefinite, take Gram vectors $`v_i`$. For each consecutive block of $`j`$ vectors contained in this list, its sum has squared norm
```math
 j r_0+2\sum_{l=1}^{j-1}(j-l)r_l=2u_j,
```
by telescoping the ordinary second differences. Split the $`s`$ vectors into six consecutive blocks of size $`b`$. The triangle inequality gives $`u_{6b}\le36u_b`$. But the defining integral yields
```math
 A[\cosh(6bh)-1]\le u_{6b},\qquad u_b\le A[\cosh(bh)+1].
```
This contradicts $`1\le bh\le1.01`$ since $`\cosh6-1>36(\cosh1.01+1)`$. Hence $`R`$ has a negative eigenvalue.

A theorem of Vijayakumar states that a symmetric hollow integer matrix with an eigenvalue below $`-2`$ has a principal submatrix of order at most ten with an eigenvalue below $`-2`$. Apply this to $`R-2I`$, obtaining a principal submatrix $`B`$ of $`R`$ of order at most ten with a negative eigenvalue. [Vijayakumar, Theorem 4.2](https://doi.org/10.1016/S0195-6698(87)80024-0). [Jiang, precise integer-matrix formulation and reduction](https://arxiv.org/html/2408.16860v2#S1).

Let $`a_0=1/(500\cdot20^{10})`$. If $`a\le a_0`$, $`R`$ is entrywise within $`2a(\cosh(6.06)-1)<500a`$ of the positive semidefinite Toeplitz matrix with moments $`2a+\widehat\nu(j)`$. The entries of this comparison matrix are bounded in absolute value by its diagonal two. Consequently all integer entries of $`B`$ have absolute value at most two. All its eigenvalues have absolute value at most twenty. The product of its nonzero eigenvalues is, up to sign, a nonzero integer coefficient of its characteristic polynomial. Thus any negative eigenvalue is at most $`-20^{-9}`$. On the other hand $`B`$ is within operator norm $`<10\cdot500a_0<20^{-9}`$ of a positive semidefinite principal matrix. This contradiction implies $`a>a_0`$.

When $`m\ge s-1`$, (1) gives $`hm<\log(1/a_0)+C_1`$. For $`m<s-1`$ we have $`hm<6.06`$. This proves (2) with the larger of those two constants. For the displayed choices $`N<3.3\cdot10^{11}`$ when $`k=1`$. Hence $`C_1+\log(1/a_0)=\log(16\cdot10^6 N^3\cdot500\cdot20^{10})+2Nt_k<133`$. The ten-index step uses the diagonal value two.

## The linear horizon at every fixed level

Fix $`k\ge1`$. We show that $`mh`$ stays bounded as $`h\to0`$ for all feasible integral lists of leading coefficient $`k`$.

Suppose to the contrary that $`h_l\to0`$ and $`m_lh_l\to\infty`$ with such measures. Write $`A_l=\int(\cosh h_l-\cos\theta)^{-1}\,d\mu_l>0`$ and $`a_l=(\cosh h_l-1)A_l`$. By (1), $`m_lh_l\le\ln(1/a_l)+O_k(1)`$, so $`a_l\to0`$. The even second differences $`r_l(j)=u_{j+1}+u_{j-1}-2u_j`$ for $`|j|\le m_l`$, using $`u_{-j}=u_j`$, are integers and satisfy
```math
 r_l(j)=2a_l\cosh(jh_l)+\widehat{\nu_l}(j),\qquad
 d\nu_l=\frac{2(1-\cos\theta)}{\cosh h_l-\cos\theta}\,d\mu_l,\qquad
 \nu_l(\mathbb T)=2(k-a_l).
```
Here the index $`l`$ on $`u`$ is suppressed. We use the chirp estimate only in the implication $`m_lh_l\to\infty\Rightarrow a_l\to0`$.

### From integral moments to local progressions

Put $`b_l=\lceil1/h_l\rceil`$. Fix a nonprincipal ultrafilter $`\mathcal U`$ on the indices. Two integer sequences represent the same element of the ultrapower if they agree on a set belonging to $`\mathcal U`$; call such a set large. In this ultrapower take the discrete abelian subgroup
```math
 \Gamma=\{[j_l]: |j_l|\le C b_l\ \text{on a large set for some ordinary } C\}.
```
For purposes of finite Boolean formulas extend $`r_l`$ arbitrarily as an integer function on all of $`\mathbb Z`$. The value of this extension outside its original domain does not affect any expression at a member of $`\Gamma`$ since $`m_l/b_l\to\infty`$.

For $`j=[j_l]\in\Gamma`$, $`r_l(j_l)`$ takes one fixed integer value on a large set: the compact Fourier term is bounded by $`2k`$, and $`2a_l\cosh(j_lh_l)\to0`$ along $`\mathcal U`$. Denote the value by $`f(j)`$. This is well-defined, integer-valued, bounded by $`2k`$, and positive definite on $`\Gamma`$. Indeed on every fixed finite set of group elements all the matrix entries are the ultralimits of the corresponding Fourier coefficients of positive measures $`\nu_l`$. By Bochner's theorem $`f`$ is a Fourier–Stieltjes transform on this discrete group. Polynomial interpolation on its finite integer range makes each indicator $`1_{\{f=c\}}`$ a Fourier–Stieltjes transform, using the convolution algebra and the constant function. The Cohen–Helson–Rudin idempotent theorem puts each level set in the coset ring of $`\Gamma`$. [Green and Sanders, Theorem 1.1](https://annals.math.princeton.edu/wp-content/uploads/annals-v168-n3-p09.pdf).

The following additional property is essential: for a member $`S`$ of the coset ring of an abelian group, there are finitely many cosets whose Boolean algebra contains $`S`$ **and which themselves belong to the Boolean algebra generated by translates of $`S`$**. This is Cohen's lemma in Schreiber, §1.2. Apply it to each of the finitely many level sets. Expanding the Boolean expressions as signed sums of products of indicators, and replacing intersections of cosets by the resulting cosets (discarding empty intersections), gives finitely many integers $`e_s`$ and cosets $`C_s=x_s+H_s`$ such that
```math
 f=\sum_s e_s\,1_{C_s}.
```
The full group, if it occurs, is an admissible coset here. Each $`C_s`$ is expressed by one fixed finite Boolean formula using translates of level sets of $`f`$. [Schreiber, On the coset ring and strong Ditkin sets, Lemma 1.2](https://msp.org/pjm/1970/32-3/pjm-v32-n3-p24-s.pdf).

Replace the parameters in those formulas by representative integer sequences and apply the formulas to $`r_l`$ on $`\mathbb Z`$. This gives sets $`C_{s,l}`$. For every $`[j_l]\in\Gamma`$ we have $`[j_l]\in C_s`$ if and only if $`j_l\in C_{s,l}`$ on a large set. Fix representatives $`x_{s,l}`$ of $`x_s`$ and let $`H_{s,l}=C_{s,l}-x_{s,l}`$; they likewise represent membership in $`H_s`$. For each fixed $`R`$, the following two statements hold on a large set of $`l`$:

1. The signed sum of the $`1_{C_{s,l}}`$ equals $`r_l`$ at **all** integers in $`[-Rb_l,Rb_l]`$.
2. Each $`H_{s,l}`$ contains zero, and for **all** $`a,b\in H_{s,l}\cap[-Rb_l,Rb_l]`$ one has $`a-b\in H_{s,l}`$.

If either uniform assertion failed on a large set, choosing one counterexample for each of its indices would define one or two elements of $`\Gamma`$ contradicting the signed-sum identity or the subgroup property. The number of sets $`s`$ is fixed and finite.

If $`H_s=\{0\}`$ then on each fixed such box $`H_{s,l}`$ equals $`\{0\}`$ for a large set, by the same single-counterexample argument. Otherwise $`H_s`$ contains some positive member as an element of the ordered ultrapower. Choose a representative which is positive and at most $`C_sb_l`$ on a large set for a fixed $`C_s`$. Thus the least strictly positive member $`q_{s,l}`$ of $`H_{s,l}`$ exists and is at most $`C_sb_l`$ on a large set. Define it arbitrarily at other indices. In any fixed box of size $`Rb_l`$ with $`R>C_s+1`$, local subtraction closure implies
```math
 H_{s,l}\cap[-Rb_l,Rb_l]=q_{s,l}\mathbb Z\cap[-Rb_l,Rb_l]
```
on a large set. Indeed negatives belong when the corresponding positives do, by subtraction from zero. Successive additions of $`q_{s,l}`$ inside that finite interval give every multiple; repeated subtraction from any positive member leaves a nonnegative remainder below $`q_{s,l}`$, hence zero. All intermediate operands used here stay in the box, where statement 2 holds simultaneously. Shrinking to a smaller fixed box preserves the identity. Translating by $`x_{s,l}=O_{\mathcal U}(b_l)`$, each coset in the signed sum therefore agrees on every fixed-size box with a single residue class, or with a singleton at $`x_{s,l}`$. All statements refer to large sets separately for each *fixed* size; no countable intersection of large sets is used.

### An exact filter on one far block

For every nonsingleton coset choose a stride $`v_{s,l}=q_{s,l}\lceil b_l/q_{s,l}\rceil`$. On a large set,
```math
 b_l\le v_{s,l}\le(1+C_s)b_l .
```
Let their number be $`D`$ and write $`S`$ for ordinary forward translation. Choose an ordinary constant $`T`$ larger than all bounds on $`|x_{s,l}|/b_l`$ for singleton cosets and large enough that
```math
 [e^T(e-1)^{D+2}-e^{-T}]/2>2^{D+2}.
```
Let $`j_l=\lceil Tb_l\rceil`$. Choose one fixed $`R`$ so large that the interval from $`j_l`$ to $`j_l+2b_l+\sum_s v_{s,l}`$, including two additional endpoint sites, lies in $`[-Rb_l,Rb_l]`$ on a large set. Enlarge $`R`$ by the fixed bounds for the translations when checking coset membership. The whole interval is eventually inside the known moment range, and is past the singleton sites on a large set. There $`r_l`$ agrees exactly with the restriction of the sum of the genuine periodic indicators extended to $`\mathbb Z`$. Consequently any product containing one factor $`S^{v_{s,l}}-1`$ for each of the $`D`$ cosets annihilates $`r_l`$ whenever its needed shifts lie in this interval.

In particular the operator
```math
 L_l=(S^{b_l}-1)^2\prod_{s=1}^D(S^{v_{s,l}}-1)
```
annihilates $`u`$ at $`j_l`$, since $`(S^{b_l}-1)^2=(1+S+\cdots+S^{b_l-1})^2(S-1)^2`$ and $`(S-1)^2u(j)=r_l(j+1)`$. This remains valid with an empty product, when the far block has $`r_l=0`$.

Normalize $`d\mu_l/(\cosh h_l-\cos\theta)`$ by $`A_l`$ to obtain a positive probability $`\eta_l`$. The original formula gives $`u_j/A_l=\cosh(jh_l)-\int\cos(j\theta)\,d\eta_l`$. The modulus of the filtered compact integral is at most $`2^{D+2}`$. The expanding half of the filtered hyperbolic cosine is at least $`e^T(e-1)^{D+2}/2`$ since all strides times $`h_l`$ are at least one. Its contracting half has modulus at most $`e^{-T}/2`$. This contradicts $`L_lu(j_l)=0`$ on a large set, and proves the all-level horizon.

For sufficiently small $`h`$ at fixed leading coefficient, the complete sequence of second differences, including both endpoints, equals a signed sum of congruence-class and singleton indicators. The number of terms depends only on the leading coefficient. [Finite-interval theorem for the entire sequence](how-many-integer-toeplitz-prefixes-can-encode-a-binary-endpoint.md#toeplitz-matrices-and-the-interlacing-moments).

## Exact prediction budget

Before choosing $`u_{j+1}`$ suppose $`T_j`$ is positive definite. Let $`\rho_j=\det T_j/\det T_{j-1}`$, with empty determinant one. For $`j\ge2`$, set $`v=(c_1,\ldots,c_{j-1})^\top`$, let $`Jv`$ be its reversal, and put $`s_j=v^\top T_{j-1}^{-1}Jv`$. At $`j=1`$ use $`s_1=0`$, $`\rho_1=k`$. In the Schur complement of the middle $`j-1`$ indices of $`T_{j+1}`$ the two endpoint variances are both $`\rho_j`$, and the off-diagonal entry is $`c_j-s_j`$. With $`b_j=2s_j+tu_j-u_{j-1}`$, $`e_j=u_{j+1}-b_j`$, we obtain
```math
 |e_j|\le2\rho_j,\qquad
 \rho_{j+1}=\rho_j-e_j^2/(4\rho_j).                                    \tag{3}
```
Strict inequality gives positive definiteness; equality gives the first singular step. The interval length is at most $`4k`$. Since $`e_j^2=4\rho_j(\rho_j-\rho_{j+1})\le4(\rho_j^2-\rho_{j+1}^2)`$, every positive-definite path, optionally including its first singular step, satisfies
```math
 \sum_j e_j^2\le4(k^2-\rho_{\mathrm{last}}^2)\le4k^2.                       \tag{4}
```
Always choose the lower integer at a nearest-integer tie. Every other choice than this deterministic nearest integer costs at least $`1/4`$ in (4). Thus there are at most $`16k^2`$ departures on an entire path.

At $`k=1`$, each departure gives $`\rho_{\mathrm{new}}\le f(\rho_{\mathrm{old}})`$, $`f(x)=x-1/(16x)`$ increasing for $`x>0`$. Other steps cannot raise $`\rho`$. Starting at one, successive upper bounds after nine departures, each obtained by rounding $`f`$ of the preceding bound upwards, are
```math
 .938,\ .872,\ .801,\ .724,\ .638,\ .541,\ .426,\ .280,\ .057.
```
A tenth departure requires $`\rho\ge1/4`$, which is impossible. With $`b=9`$ for $`k=1`$, $`b=16k^2`$ otherwise, the number of paths through $`m`$ choices is at most
```math
 \sum_{r=0}^{\min(b,m)}\binom mr(4k+1)^r .                             \tag{5}
```
Choose the departure positions, and at each choose the rank of an integer in its ordered interval; any unspecified step uses the deterministic nearest integer. An admissible nonempty interval contains that nearest integer. For a singular prefix, every representing measure is supported on the circle zeros of a nonzero polynomial in the Gram nullspace, of degree at most $`j`$ at a first singular step of order $`j+1`$. The first $`j`$ moments determine all masses on this set by Vandermonde inversion. Thus the measure and all subsequent moments and prospective integers are forced. Failure of integrality ends the path. This rule extends the encoding to singularity without charging further choices.

There is also a bound uniform in the leading coefficient. With the same tie convention record the integer $`z_j=u_{j+1}-\mathrm{round}(b_j)`$ whenever $`T_j`$ is positive definite, including the choice that first makes $`T_{j+1}`$ singular. Put all later entries equal to zero. This record reconstructs the path because a singular tail is forced. Nearest-integer rounding gives $`|z_j|\le2|e_j|`$. Thus $`\sum z_j^2\le16k^2`$ by (4). For each $`w>0`$, with $`\vartheta(w)=\sum_{r\in\mathbb Z}e^{-wr^2}`$,
```math
 \#\{\text{feasible prefixes at }t\}\le e^{16wk^2}\vartheta(w)^m .
```
When $`k^2\le m/2`$, take $`w=\ln(m/k^2)\ge\ln2`$. The geometric bound $`\vartheta(w)\le1+4e^{-w}`$ gives logarithmic count at most $`16k^2\ln(m/k^2)+4k^2`$. In particular it is $`o(m)`$ uniformly in $`t`$ whenever $`k=o(\sqrt m)`$.

## Full coefficient vectors at a fixed Salem trace

Let $`t=t_d`$ be the distinguished trace of a Salem number of degree $`2d`$, let $`p`$ be the trace polynomial and $`t_1,\ldots,t_{d-1}`$ its compact nodes. Put $`V_i(X)=p(X)/[(X-t)(X-t_i)]`$ and $`r(X)=p(X)/(X-t)`$. By interpolation and the leading coefficient, a degree-$`(d-2)`$ polynomial $`K`$ of positive leading coefficient $`k`$ strictly interlaces all compact nodes exactly when $`K=\sum_{i<d}w_iV_i`$ with $`w_i>0`$, $`\sum_iw_i=k`$. With $`C_j(z+z^{-1})=z^j+z^{-j}`$ set
```math
 L(A)=\sum_{i\lt d}w_i\frac{A(t)-A(t_i)}{t-t_i},\qquad u_j=L(C_j).
```
Here $`L(1)=0`$, $`L(T)=k`$, and $`C_0=2`$ yields $`u_0=0`$. For $`p(X)=\sum_\ell p_\ell X^\ell`$ put $`B_a(Y)=\sum_{\ell>a}p_\ell Y^{\ell-a-1}`$. The secant of $`B_a`$ at $`t,t_i`$ is the $`X^a`$ coefficient of $`V_i`$, by evaluating $`(p(X)-p(Y))/(X-Y)`$ at these two points. Thus the lower coefficients of $`K`$ are $`L(B_{d-3}),\ldots,L(B_0)`$. Both $`1,T,B_{d-3},\ldots,B_0`$ and $`1,T,C_2,\ldots,C_{d-1}`$ are monic integral bases through degree $`d-1`$. Therefore these lower coefficients and $`u_2,\ldots,u_{d-1}`$ are related by a unimodular integral affine transformation; for $`d=2`$ the path is empty.

The identity $`L(TA)-tL(A)=\sum_iw_i A(t_i)`$ and $`TC_j=C_{j-1}+C_{j+1}`$ give $`c_j=\sum_iw_i\cos(j\theta_i)`$ for $`t_i=2\cos\theta_i`$. The corresponding matrices are positive definite through order $`d-1`$ because the even measure has $`2d-2`$ distinct positive-mass sites. Formula (5) thus bounds the number of actual full integral $`K`$ by $`O_k(d^{16k^2})`$, or $`O(d^9)`$ at $`k=1`$. A finite procedure enumerates feasible prefixes by (3), recovers each polynomial by the triangular change of basis and checks $`K(t_i)/r'(t_i)>0`$ on every compact node. The number of prefixes across all depths is $`O_k((d+1)^{b+1})`$. This counts prefixes for arithmetic evaluation at the supplied algebraic input; a bit complexity bound requires accounting for the cost of each evaluation. The enumeration establishes an upper bound, and allows an empty output.

Recursive integer coefficient intervals for Pisot and Salem numbers occur in work of Dufresnoy and Pisot and Boyd. Guichard and Verger-Gaugry also use Schur–Cohn coefficient restrictions for expansive associations over a prescribed Salem polynomial. Here the cumulative variance loss applies to the affine cosine moments at one target. [Boyd, Pisot and Salem numbers in intervals of the real line](https://doi.org/10.1090/S0025-5718-1978-0491587-8). [Guichard and Verger-Gaugry, On Salem numbers, expansive polynomials and Stieltjes continued fractions](https://doi.org/10.5802/jtnb.923).

## One list as the exterior trace varies

Fix $`B>0`$ and allow every $`t=2\cosh h`$ with $`0\le h\le B/m`$, $`m\ge1`$. The union of all feasible prefixes has size $`O_{k,B}((m+1)^{b+1})`$ with the exponent in (5). For a given prefix its true set of trace parameters in this interval is one closed interval, possibly empty or a point: $`T_{m+1}`$ is affine in $`t`$ and positive semidefiniteness is convex and closed.

The even representing measure at any feasible parameter, projected onto $`[-2,2]`$ and denoted by $`\mu`$, has mass $`k`$. The recurrence gives $`u_j=\int (C_j(t)-C_j(x))/(t-x)\,d\mu(x)`$, using the derivative at equality. On $`[-2,2\cosh h]`$, $`|C_j'|\le j^2 e^{(j-1)h}`$ since $`C_j'(z+z^{-1})=j(z^{j-1}+z^{j-3}+\cdots+z^{1-j})`$ and one may take $`|z|=1`$ or $`1\le z\le e^h`$. Hence $`|u_j|\le k m^2 e^B`$ through $`j=m`$. Moving the parameter by $`\Delta`$ changes the matrix by operator norm at most $`\Delta k(m+1)m^2e^B/2`$ by the maximum row sum. Use a grid including the endpoints of mesh at most $`\delta_k/[k(m+1)m^2e^B]`$ for $`\delta_k=1/(1000k)`$. The interval has length $`2\cosh(B/m)-2=O_B(m^{-2})`$, so $`O_{k,B}(m+1)`$ grid points suffice. At a neighboring grid point adding $`\delta_kI`$ to the matrix restores positivity. This auxiliary recursion retains $`u_1=k`$ and every off-diagonal formula, while its initial variance is $`k+\delta_k`$.

By (4) at most $`\lfloor16(k+\delta_k)^2\rfloor=16k^2`$ departures are possible per auxiliary path, with $`O_k(1)`$ choices at a step. At $`k=1`$ iterating the increasing function $`f`$ from initial variance $`1.001`$ gives the successive rounded upper bounds $`.939,.873,.802,.725,.639,.542,.427,.282,.061`$ after departures, again ruling out a tenth. Combining the grid lists proves the uniform union bound. Filter the candidates by the original affine positive-semidefinite condition to recover the exact intervals. For $`B=C\ln(2m)`$ with fixed $`C`$ the list still has polynomial size: the same grid now has $`O_{k,C}(m e^B B^2+1)`$ points for large $`m`$ since $`2\cosh(B/m)-2=O(B^2/m^2)`$. The count imposes no degree bound on the varying trace.
