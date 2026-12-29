# The intermediate proper-time profile of the punctured affine walk

Let $`D`$ be the transition matrix for $`v\mapsto xv+B-B'`$ on $`\mathbb F_p`$, with two independent fair bits. In coordinates with zero first let $`K`$ be the principal submatrix on the nonzero states and $`A=0\oplus K`$. Write $`Q=\ln p`$, $`L=\lfloor\sqrt Q\rfloor`$. We take multipliers of order $`q>\sqrt p`$ whose first $`L`$ powers have at most $`e^{L/2}`$ binary subset sums. Choose as host any marked irreducible factor of a nonzero signed prefix collision after removing its initial monomial. It is a nontorsion unit of degree $`d<L`$. Write $`H`$ for its log Mahler measure. Take any sequence of these primes and hosts with $`H\to0`$, on the simultaneous density-one set of the scaled spectral theorem. The existence of such a sequence would disprove Lehmer's conjecture. The result gives the profile at every fixed polynomial cutoff along each such sequence. [Host and prime quantifiers](the-scaled-punctured-spectrum-in-the-small-measure-limit.md#the-common-set-of-primes-and-the-limiting-count)

For $`u\in\mathbb C`$, put $`z=1-Hu`$, $`a=\mathrm{Re}\,u`$ and $`S_C=(zI-C)^*(zI-C)`$. Fix $`c>0`$ and use the regulator $`\eta=p^{-c}`$. On each compact subset of $`\mathbb C\setminus\{0\}`$,
```math
 \frac1{2Q}\ln\frac{\det(S_A+\eta^2 I)}{\det(S_D+\eta^2 I)}
       \ \longrightarrow\ \Phi_c(a)=
 \begin{cases}
       0,&a\le1,
       \\ (1-1/a)\min(a,c),&a>1
 \end{cases}
       \qquad\text{in }L^1.                                             \tag{1}
```
At $`c\to\infty`$ this gives the unregularized potential $`(a-1)_+`$. For a real smooth function $`f`$ compactly supported away from zero, use the relative heat trace
```math
 \mathcal T(t,u)=\mathrm{Tr}\,e^{-tS_D}-\mathrm{Tr}\,e^{-tS_A}.
```
On the logarithmic time variable $`y=\ln t/Q>0`$, the signed measures with densities $`(4\pi)^{-1}\int\Delta f(u)\,\mathcal T(p^y,u)\,d^2u`$ converge weakly on bounded intervals to the density
```math
 h_f(y)=\frac1{4\pi}
      \int_{\mathrm{Re}\,u>\max(1,y/2)}
                 (1-1/\mathrm{Re}\,u)\Delta f(u)\,d^2u .                 \tag{2}
```
Thus the density is constant up to $`y=2`$. Its integral over all positive times is $`(2\pi)^{-1}\int_{\mathbb R} f(1+iv)\,dv`$. Either sign is possible on an individual time interval.

## Singular values on a power scale

On a nonzero Fourier basis vector $`e_l`$, the $`j`$th power of $`D`$ has coefficient
```math
 F_j(l)=\prod_{i=0}^{j-1}\cos^2(\pi l x^i/p),\qquad
                 D^j e_l=F_j(l)e_{x^jl}.
```
The scaled spectral theorem gives a time $`T=(1+o(1))Q/H`$ such that $`\max_{l\ne0} F_T(l)=p^{-\omega(1)}`$. Here and below this last notation means a bound by $`p^{-N}`$ eventually for every fixed $`N`$. Dobrowolski's bound gives $`H^{-1}\ll(\ln(2Q))^3`$, so $`T=p^{o(1)}`$ and $`q>4T`$ eventually. On the nonconstant Fourier space let $`M=zI-D`$ and $`R=M^{-1}`$. On any fixed compact set of $`u`$, the series for $`R`$ can be cut off at $`T`$:
```math
 R=\sum_{j\lt T}z^{-j-1}D^j+O_{\mathrm{op}}(p^{-\omega(1)}),
              \qquad \|R\|\le p^{a_++o(1)} .                           \tag{3}
```
Indeed the finite sum has norm at most $`T\max(1,|z|^{-T})/|z|`$, and the geometric block ratio is $`|z|^{-T}\max F_T`$. The Fourier vector of frequency zero is stationary and contributes one singular value $`|z-1|`$ to the full matrix. On compact sets avoiding $`u=0`$, its reciprocal is $`p^{o(1)}`$. [Fourier contraction at the saturation time](the-scaled-punctured-spectrum-in-the-small-measure-limit.md#fourier-contraction-just-after-the-native-saturation-time)

For fixed $`0<v<1`$ and $`j=\lfloor vQ/H\rfloor`$ we use two counts. For each fixed $`N>0`$,
```math
 \#\{l\ne0:F_j(l)>p^{-N}\}\le p^{1-v+o(1)},\qquad
 \#\{l\ne0:\max_{i\lt j}\|lx^i/p\|\le H\}\ge p^{1-v-o(1)} .             \tag{4}
```
For the upper count put $`A_j=\pi^2\sum_{i<j}\|lx^i/p\|^2`$. Since $`F_j\le e^{-A_j}`$, it suffices to test $`A_j<NQ`$. At $`t=\sqrt H`$ the full-field Gaussian estimate gives $`\mathbb E e^{-tA_j}\le\exp[-(1-o(1))Hj]`$, and the Markov factor $`e^{tNQ}`$ is $`p^{o(1)}`$. The norm cutoff for that estimate holds since $`(j\lceil Q^2\rceil)^d e^{jH}<p`$. For the lower count the trace-box fraction is at least $`(c_0H/d)^d e^{-jH}`$ for an absolute $`c_0>0`$. Its dimension loss is $`e^{o(Q)}`$. On this box $`F_j\ge e^{-O(jH^2)}=p^{-o(1)}`$. The two counts hold also for the reversed products $`F_j(x^{-j}l)`$ by an exact permutation at each length. [Finite Gaussian estimate](how-many-frequencies-preserve-a-slow-binary-fourier-product.md#gaussian-tests-that-transfer-at-each-prime) · [Trace-box estimate](how-many-frequencies-preserve-a-slow-binary-fourier-product.md#the-starts-with-uniformly-small-phases)

For fixed $`a>0`$ and $`0<b<a`$, the actual punctured matrix satisfies
```math
 \#\{s_i(zI-K)\le p^{-b}\}
      =p^{\,1-b/a+o(1)} .                                               \tag{5}
```
The same holds for $`zI-D`$. The estimates remain valid along $`u_p\to u`$ away from the indicated thresholds. To see the upper bound for $`D`$, take $`0<v_-<b/a`$ and cut (3) at $`j_-=\lfloor v_-Q/H\rfloor`$. The initial part has norm $`\le p^{a v_-+o(1)}`$. In all later terms keep only the input columns with $`F_{j_-}>p^{-N}`$ for $`N>a+2`$. The total omitted norm is at most $`T\max(1,|z|^{-T})p^{-N}/|z|`$ by monotonicity. Thus $`R`$ is within operator distance $`o(p^b)`$ of a matrix of rank at most $`p^{1-v_-+o(1)}`$.

For the lower bound take $`b/a<v_+<1`$, $`j_+=\lfloor v_+Q/H\rfloor`$, and the starts of the lower count (4). Select greedily a subfamily with no two starts related by an $`x`$-shift of absolute length at most $`2T`$. Each selection costs at most $`4T+1`$ candidates. Compress the polynomial in (3) from the span of the selected $`e_l`$ to the span of the $`e_{x^{j_+}l}`$. It is diagonal in these two bases. Every diagonal entry has modulus $`|z|^{-j_+-1}F_{j_+}(l)\ge p^{a v_+-o(1)}`$. The negligible remainder in (3) preserves the singular-value lower bound. Send $`v_-,v_+`$ to $`b/a`$. Finally $`A-D`$ has rank at most two, so the counts of singular values below any threshold for $`zI-A`$ and $`zI-D`$ differ by at most two. The extra scalar $`z`$ in $`zI-A`$ costs at most one.

## Boundary entries of the regularized inverse

In this section $`M=zI-D`$ includes the stationary mode, and $`e`$ is the unit vector at the physical state zero. Its coordinates in the Fourier basis are all $`p^{-1/2}`$. Put
```math
 G_1=(M^*M+\eta^2 I)^{-1},\quad G_2=(MM^*+\eta^2 I)^{-1},\quad
 B_\eta=M^*G_2,\quad g_i=\langle e,G_i e\rangle,\quad
 h_\eta=\langle e,B_\eta e\rangle .
```
At $`\eta=0`$ all these inverses exist on the compact windows under consideration for large $`p`$. Deleting the two coordinates belonging to $`e`$ in the Hermitian linearization gives the exact formula
```math
 \frac{\det(S_A+\eta^2 I)}{\det(S_D+\eta^2 I)}
        =(|z|^2+\eta^2)(|h_\eta|^2+\eta^2 g_1g_2).                     \tag{6}
```
Indeed the matrix with diagonal blocks $`i\eta I`$ and off-diagonal blocks $`M^*,M`$ has inverse with diagonal blocks $`-i\eta G_1,-i\eta G_2`$ and off-diagonal blocks $`B_\eta,B_\eta^*`$. Jacobi's complementary minor identity at the two deleted coordinates gives (6), including the scalar block from $`A`$.

There is an additional estimate from the actual Fourier cycles. On each nonconstant cycle $`M^*M+\eta^2 I`$ is tridiagonal with cyclic boundary conditions. Its diagonal entries are unchanged when $`z`$ is replaced by $`|z|`$, and each off-diagonal entry has the absolute value of the corresponding nonpositive entry at $`|z|`$. The latter real matrix is positive definite even at $`\eta=0`$ by (3). After scaling its diagonal to one, the remaining off-diagonal part is the negative of a nonnegative symmetric matrix of spectral radius below one, by positive definiteness and Perron's theorem. The Neumann expansion and the resolvent identity for increasing $`\eta^2`$ therefore bound the absolute entries of $`G_1`$ by those of $`G_1`$ at real $`|z|`$ and $`\eta=0`$. The same argument applies to $`G_2`$. These real inverses are products of two resolvents in (3), with one adjointed. They are within $`p^{-\omega(1)}`$ in norm of matrices supported at cyclic distances at most $`2T`$. Consequently each entry of $`G_1,G_2,B_\eta,B_\eta-B_0`$ beyond cyclic distance $`2T+1`$ is $`p^{-\omega(1)}`$ in absolute value. The assertion for $`B_0`$ follows directly from (3). All four matrices preserve each Fourier cycle.

For any of these matrices $`X`$, summing the absolute entries at a fixed displacement along every cycle costs at most the sum $`\|X\|_1`$ of all its singular values. This follows by duality against the corresponding permutation with separately chosen phases at its nonzero entries. Summing the near displacements and bounding the far entries separately gives
```math
 |\langle e,Xe\rangle|
           \le (4T+4)\|X\|_1/p+p^{-\omega(1)} .                        \tag{7}
```
The stationary scalar can be counted separately in the same bound.

To estimate $`p^{-1}\sum_i W(s_i)`$ for a singular-value weight $`W`$, combine (3) and (5). Write $`s_i^{-1}=p^b`$. All exponents lie in $`[-o(1),a_++o(1)]`$. If $`W(p^{-b})=p^{w(b)+o(1)}`$ with Lipschitz $`w`$, and $`a>0`$, then the upper exponent for the normalized sum is
```math
                 \max_{0\le b\le a}\{w(b)-b/a\}.                       \tag{8}
```
Partition $`[0,a]`$ on a fixed fine mesh, use (5) at its interior left endpoints, use $`p`$ at zero, and let the mesh shrink. At $`a\le0`$ only $`b=0`$ is needed. The sequential form of (3)–(5) makes these estimates locally uniform when the displayed bound varies continuously with $`a`$.

For $`G_i`$, the weight exponent is $`2\min(b,c)`$. For $`B_\eta`$, it is $`2\min(b,c)-b`$; using the larger $`\min(b,c)`$ suffices. For $`B_\eta-B_0`$, whose weights are $`\eta^2/[s_i(s_i^2+\eta^2)]`$, it is $`b-2(c-b)_+`$. Hence (7)–(8) give for $`a>0`$
```math
 \limsup Q^{-1}\ln g_i\le (2-1/a)_+\min(a,c),\qquad
 \limsup Q^{-1}\ln|h_\eta|\le(1-1/a)_+\min(a,c).                      \tag{9}
```
For $`0<a<1`$ the exponent of $`|h_\eta-h_0|`$ is strictly negative: for $`b>0`$ already $`b-b/a<0`$, while $`b=0`$ costs $`-2c`$. For $`a>0`$ with $`c>a`$, the exponent is at most $`(a-1)_+-2(c-a)`$. For $`a\le0`$ it is at most $`-2c+o(1)`$ and the exponents in (9) have upper bound zero. This proves the upper half of (1) using (6).

## A lower bound at the physical hole

The matching boundary estimate is
```math
 Q^{-1}\ln g_i\ \longrightarrow
  \begin{cases}(2-1/a)_+\min(a,c),&a>0,\\0,&a\le0\end{cases}
                        \quad\text{in }L^1_{\mathrm{loc}}.                    \tag{10}
```
The trivial lower bound $`g_i\gg1`$ follows from the bounded norm of $`M`$. For the rest work on any bounded open rectangle in the $`u`$-plane with closure in $`a>0`$. Choose a larger such rectangle containing it and a positive real point, and take a fixed $`v\in(0,1)`$. Choose $`N`$ greater than the maximum real part there plus two, $`j_0=\lfloor vQ/H\rfloor`$, and $`j_1=\lfloor(v+\delta_p)Q/H\rfloor`$, where $`\delta_p\downarrow0`$ sufficiently slowly. Equations (4) yield a set of at least $`p^{1-v-o(1)}`$ nonzero starts satisfying $`F_{j_0}\ge p^{-o(1)}`$ and $`F_{j_1}\le p^{-N}`$. Indeed for each fixed positive $`\delta<1-v`$ the discarded size is at most $`p^{1-v-\delta+o(1)}`$; choose $`\delta_p`$ by successive fixed thresholds. Thin these starts along the cycles as in the proof of (5). The remaining set $`E`$ still has $`\ln|E|/Q\ge1-v-o(1)`$.

Use the trial vectors
```math
 f_l=\sum_{j\lt T}z^{-j-1}D^j e_l,\qquad
 Mf_l=e_l-z^{-T}D^T e_l,\qquad P_l(u)=\sqrt p\langle e,f_l\rangle .
```
The different packets have disjoint supports, as do their images under $`M`$. The second identity gives $`\|Mf_l\|\le2`$. Uniformly on the larger rectangle,
$`\|f_l\|,\ |P_l(u)|\le p^{av+o(1)}`$: terms up to $`j_1`$ cost at most $`Tp^{a(v+\delta_p)+o(1)}`$ and the later terms use $`F_j(l)\le p^{-N}`$. At the positive real test point all coefficients of $`P_l`$ are positive. The $`j_0`$th term there gives $`Q^{-1}\ln|P_l|\ge av-o(1)`$. The functions $`Q^{-1}\ln|P_l|`$ are subharmonic on the rectangle and bounded above by the harmonic function $`av+o(1)`$. Subharmonic compactness, Hartogs' lemma at the test point and the strong maximum principle show that they converge to $`av`$ in local $`L^1`$. This holds uniformly over $`l\in E`$, since the same argument works for every sequence of selected indices.

Apply the variational formula for $`\langle e,(M^*M+\eta^2 I)^{-1}e\rangle`$ on the span of the $`f_l`$. The energy form is diagonal there by disjointness, so
```math
 g_1\ge \sum_{l\in E}
     \frac{|P_l(u)|^2}{p(\|Mf_l\|^2+\eta^2\|f_l\|^2)}.
```
The arithmetic-geometric mean inequality on the numerator sum, followed by the uniform $`L^1`$ convergence of the scalar logarithms, shows that the negative part of
$`Q^{-1}\ln g_1-[2\min(av,c)-v]`$ tends to zero in local $`L^1`$. For $`g_2`$ use the adjoint packets, with multipliers $`F_j(x^{-j}l)`$. They decrease along each reversed trajectory, have the same counting estimates at each length, and their scalar polynomials are holomorphic after complex conjugation. This proves the identical lower bound. The supremum over $`0\le v\le1`$ is the right side of (10), including the trivial bound zero. On compacts one can take successively finer finite grids in $`v`$, since the affine-piecewise functions $`2\min(av,c)-v`$ are equicontinuous there. Equations (7)–(9) and the bound $`g_i\le\eta^{-2}`$ give (10) across the remaining measure-zero interfaces.

For the unregularized scalar $`h_0=J(1/z)/(z-1)`$, the scaled cofactor limit gives $`Q^{-1}\ln|h_0|\to(a-1)_+`$ in local $`L^1`$ away from $`u=0`$. On compact subsets of $`a<1`$ or $`c>a`$, the strict error estimates after (9) therefore give the same lower exponent for $`|h_\eta|`$ in measure, by discarding the set on which $`|h_0|`$ is exponentially smaller than its limiting scale. On $`1<a`$ and $`c<a`$, the lower bound from the term $`\eta\sqrt{g_1g_2}`$ in (6) is $`-c+(2-1/a)c=\Phi_c(a)`$ in measure by (10). The boundaries $`a=1,c`$ have planar measure zero. Finally the logarithm in (1), divided by $`2Q`$, is bounded in absolute value locally: use $`g_i\gg1`$ in (6) below, and the elementary inverse bounds $`g_i\le\eta^{-2}`$, $`|h_\eta|\le1/(2\eta)`$ above. This upgrades convergence in measure to (1). [Unregularized scalar potential](the-scaled-punctured-spectrum-in-the-small-measure-limit.md#the-limiting-potential-and-individual-outliers)

## Proper time and the sign of the spatial density

Frullani's identity recovers the integral of $`e^{-p^{-2c}t}\mathcal T(t,u)`$ against $`dt/t`$ from the logarithm in (1). Replacing the Abel factor by the indicator $`t\le p^{2c}`$ costs $`O_f(1/Q)`$ after the spatial integral and normalization, since the heat trace difference has absolute value at most four. The part $`0<t<1`$ also costs $`O_f(1/Q)`$. Thus the cumulative integral from $`y=0`$ to $`2c`$ converges to $`(2\pi)^{-1}\int\Phi_c(a)\Delta f(u)\,d^2u`$. The time densities are uniformly bounded by $`\|\Delta f\|_1/\pi`$. Taking differences of cumulative values and differentiating the limit gives (2). For $`c`$ above the support in the real direction the potential has reached $`(a-1)_+`$, which gives the stated total mass by integration by parts. [Relative determinant and the comparison of Abel and sharp cutoffs](the-proper-times-detecting-the-punctured-affine-spectrum.md#relative-logarithmic-determinant)

The spatial limit at an intermediate cutoff is signed. Writing $`\delta_s`$ for a unit point mass at $`a=s`$, its density in the real direction, before multiplication by $`dv/(2\pi)`$ in the imaginary direction, is
```math
 \partial_a^2\Phi_c=
 \begin{cases}
   c\delta_1-2c\,\mathbf1_{a>1}\,da/a^3,&0\lt c\le1,
   \\ \delta_1-(1-1/c)\delta_c-2c\,\mathbf1_{a>c}\,da/a^3,&c>1 .
 \end{cases}
```
At every finite cutoff the positive line mass and the negative part have equal total mass per unit imaginary length. This cancellation is consistent with the difference of two Hermitian heat traces in (2).

## An unconditional profile at the doubling multiplier

Take $`x=2`$ and let $`p`$ run through all odd primes. In this section $`z`$ itself ranges over the fixed annulus $`1/4<|z|<1`$, and $`a=-\log_2|z|`$. Set $`Q=\ln p`$ as before. For every fixed $`c>0`$ and $`\eta=p^{-c}`$, the relative log determinant in (1) converges in local $`L^1(d^2z)`$ to precisely $`\Phi_c(a)`$. For $`0<b<a`$ the singular count (5) holds with this $`a`$. No order condition beyond that forced by $`2`$ is needed.

Here are the estimates replacing the small-measure hypothesis. Write $`L_2=\lfloor\log_2 p\rfloor`$, $`q=\mathrm{ord}_p(2)>L_2`$ and $`T=\lceil L_2\ln(2L_2)\rceil`$. For $`l\ne0`$,
```math
 F_j(l)=4^{-j}\frac{\sin^2(\pi 2^j l/p)}{\sin^2(\pi l/p)}
              \le\min(1,C4^{-j}\|l/p\|^{-2}),\qquad F_q(l)=4^{-q}.       \tag{11}
```
This is the sine duplication formula. On compacts in the annulus the resolvent polynomial through time $`T-1`$ has error $`p^{-\omega(1)}`$: each later operator norm is at most $`C p^2 |z|^{-1}(4|z|)^{-j}`$. If $`q<T`$, use instead the exact polynomial through $`q-1`$ multiplied by $`[1-(4z)^{-q}]^{-1}`$. This factor tends uniformly to one. In either case use $`T'=\min(q,T)`$ distinct positions per input in the compressed matrices and packets.

For $`0<v<1`$, on all input columns with $`\|l/p\|\ge p^{-v}`$, (11) bounds the norm of the $`j`$th summand by $`C2^{aj}\min(1,p^{2v}4^{-j})`$. The sum is $`O(p^{av})`$ by summing geometrically on each side of $`j=v\log_2p`$. The constants are uniform on compact subannuli since $`0<a<2`$. There are at most $`2p^{1-v}+1`$ other input columns. Taking $`v<b/a`$ proves the upper in (5), and applying the same bound with $`v=1`$ gives $`\|R\|\ll p^a`$. Conversely let $`J=\lfloor vL_2\rfloor`$ and take integers $`k`$ between $`p2^{-J}/16`$ and $`p2^{-J}/8`$. There are $`\asymp p2^{-J}`$ choices. The exact ratio in (11) gives $`F_J(k)\gg1`$, and $`J<q,T`$. As before, thin candidates along the orbits by a factor at most $`4T+1`$. Compression onto their $`J`$th shifts yields diagonal entries of modulus $`\gg p^{av}`$; the full-period formula above applies also when the truncated polynomial fills the entire cycle. This proves the lower of (5) by taking $`v>b/a`$. The localization (7) holds with this $`T`$: when $`q\ge T`$ use the resolvent tail from (11), and when $`q<T`$ each full cycle already has size below $`T`$. Thus all upper estimates (8)–(9) hold on the annulus.

For the forward trials at $`k`$ in this interval, the same geometric sum gives $`\|f_k\|,|P_k|\ll p^{av}`$. For the adjoint trials start at $`l=2^Jk\bmod p`$. The first $`J`$ reverse steps have product $`F_J(k)\gg1`$. Fix an upper bound $`a_0<2`$ for $`a`$ on a compact subannulus. For $`j=J+t`$, $`t>0`$, the exact formula shows that
```math
  2^{a_0j}F_j(2^{-j}l)>2^{a_0J}
          \quad\Longrightarrow\quad
       \|2^{-t}k/p\|\le C\,2^{-J}2^{-(1-a_0/2)t}.                      \tag{12}
```
Here $`2^{-t}k`$ inside the norm denotes its residue modulo $`p`$. At each $`t`$ the right side excludes at most $`1+C p2^{-J}2^{-(1-a_0/2)t}`$ candidates because multiplication by $`2^{-t}`$ is bijective. For $`\lceil\sqrt{L_2}\rceil\le t<T'`$ their union has size $`O(T+p2^{-J}2^{-(1-a_0/2)\sqrt{L_2}})=o(p2^{-J})`$. At smaller $`t`$ the trivial bound costs $`2^{a_0\sqrt{L_2}}=p^{o(1)}`$ beyond $`2^{aJ}`$. For the retained candidates this proves the required $`p^{av+o(1)}`$ upper on the norm and the scalar sum throughout the subannulus; the bound from (12) at $`a_0`$ applies at all $`a\le a_0`$. Thin the reverse starts for disjointness just as for the forward starts. If $`T'=q`$, the trial residual is $`(1-(4z)^{-q})e_k`$ in the forward case, and its conjugate analogue at the reverse start. Disjointness of the energy forms still holds.

In this application the harmonic majorant for each scalar trial logarithm divided by $`Q`$ is $`-v\log_2|z|`$. The $`J`$th term at a positive real $`z`$ in the subannulus again attains it, so compactness proves the matching physical boundary lower (10). The scalar limit $`Q^{-1}\ln|h_0|\to (a-1)_+`$ in local $`L^1`$ follows from the exact doubling cofactor potential, whose original normalization is $`L_2`$; here $`L_2/Q\to1/\ln2`$. Formula (6) and the same scalar difference estimate from (8) finish (1). [Every-prime doubling cofactor potential](the-bulk-circle-and-forest-coefficients-of-the-punctured-affine-graph.md#a-logarithmic-bound-when-a-short-power-is-doubling)

For any smooth compactly supported $`f`$ in $`1/4<|z|<1`$, the log-time densities of the actual walk therefore converge weakly on bounded intervals to
```math
 y\longmapsto\frac1{4\pi}
 \int_{a(z)>\max(1,y/2)}
                (1-1/a(z))\Delta f(z)\,d^2z .                            \tag{13}
```
The integral of (13) over $`y>0`$ is $`(2\pi\ln2)^{-1}\int_0^{2\pi}f(e^{i\theta}/2)\,d\theta`$, by the radial derivative jump of $`(a-1)_+`$ at radius $`1/2`$. For a nonnegative test positive on an arc of this circle, the total tends to a positive constant along all odd primes. At the original binary width $`\lceil\log_2p\rceil`$ the doubling subset sums already cover the entire field. This gives a concrete proper-time profile in the positive-growth case, at a spectral edge separated from one. [Shrinking annuli at the same edge](a-nonzero-sum-over-shrinking-annuli-for-the-punctured-doubling-walk.md)

## Proper time at one real spectral parameter

Both settings also give a limit without a spatial test function. In the small-measure setting take $`z=1-Ha`$ for any fixed real $`a>0`$. In the doubling setting take $`z=2^{-a}`$ for any fixed $`0<a<2`$. At this single value of $`z`$, the finite signed measures
```math
 \left(\mathrm{Tr}\,e^{-p^y S_D(z)}
              -\mathrm{Tr}\,e^{-p^y S_A(z)}\right)dy
   \ \longrightarrow\ (1-1/a)_+\,\mathbf1_{0\lt y\lt 2a}\,dy. \tag{14}
```
converge weakly on every bounded interval of positive logarithmic time. The limiting density is nonnegative.

Indeed all scalar packet coefficients at the positive real $`z`$ are nonnegative. The $`j_0`$th term in each retained packet already attains $`p^{av-o(1)}`$ for both orientations. The lower bound in (10) is therefore pointwise on this axis, including the doubled walk. For the scalar $`h_0`$, its stationary contribution is $`-1/[p(1-z)]`$, while the nonstationary contribution from $`j=0`$ alone is $`(p-1)/(pz)`$. This gives $`h_0\gg1`$ at large $`p`$. If $`a>1`$, fix $`0<v<1`$. At length $`j=\lfloor vQ/H\rfloor`$ in the small-measure setting, or $`j=\lfloor vL_2\rfloor`$ for doubling, at least $`p^{1-v-o(1)}`$ nonzero starts have $`F_j\ge p^{-o(1)}`$. Their terms in $`h_0`$ are positive with factor $`p^{-1}z^{-j-1}`$; in the short-cycle formula the geometric prefactor is at least one. Thus $`\liminf Q^{-1}\ln h_0\ge v(a-1)`$. Sending $`v`$ to one and using (7)–(8) at weight $`1/s_i`$ gives the pointwise limit $`(a-1)_+`$.

For $`a<1`$ or $`c>a`$, the scalar difference estimate after (9) transfers this pointwise lower exponent to $`h_\eta`$. For $`a\ge1`$ and $`c\le a`$ the pointwise diagonal term $`\eta\sqrt{g_1g_2}`$ gives $`\Phi_c(a)`$, including equality on the two boundaries. Therefore (1) holds pointwise at these real parameters for every $`c>0`$. The normalized sharp heat integral through $`p^{2c}`$ differs from the normalized Abel integral by $`O(1/Q)`$ by the rank bound, also pointwise. Its limit is $`2\Phi_c(a)`$. Taking differences and using the uniform bound of four for the absolute heat trace difference proves (14).

For instance at $`x=2`$ set $`z=2^{-3/2}`$. For every fixed $`0<s<t<3`$, along all odd primes,
```math
 \frac1{\ln p}\int_{p^s}^{p^t}
   \left(\mathrm{Tr}\,e^{-vS_D(z)}-\mathrm{Tr}\,e^{-vS_A(z)}\right)
              \frac{dv}{v}\longrightarrow\frac{t-s}{3},\qquad
 \frac1{\ln p}\int_0^\infty e^{-v/p^3}
   \left(\mathrm{Tr}\,e^{-vS_D(z)}-\mathrm{Tr}\,e^{-vS_A(z)}\right)
              \frac{dv}{v}\longrightarrow1 .                            \tag{15}
```
The normalized contribution of each individual factor-of-two time interval is at most $`4\ln2/\ln p`$ in absolute value. Equation (15) gives the positive sum of those vanishing contributions on any of the indicated windows.
