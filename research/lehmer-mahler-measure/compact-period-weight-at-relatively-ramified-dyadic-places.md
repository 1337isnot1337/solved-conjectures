# The compact period weight at relatively ramified dyadic places

Let $`E_v/F_v`$ be a ramified quadratic extension of dyadic fields, $`O=O_{F_v}`$, $`S=O_{E_v}`$, $`q=|O/\pi|`$, $`e=v_F(2)`$ and $`\delta=v_F(\mathfrak d_{E/F})`$. Take the DF choice of the binary unit character. If $`e\ge5\delta/2`$, the only possible positive eigenvalue of the binary compact Gram on any scalar block is
```math
                  g_v=\frac{2q^{-2e}}{1-q^{-2}}.                     \tag{RG1}
```
The compact orbit of its unit seed spans exactly $`g_v^{-1}`$ dimensions. At the remaining relatively ramified dyadic places the sum of the absolute local degrees is $`o_B(d)`$ along growing-degree Salem families with measure bounded by $`B`$. These are the only places where a further local spectral bound is needed for the degree-root limit of the inverse-weighted period. [Unramified and split dyadic calculation OG1](odd-absolute-ramification-in-the-binary-compact-gram.md). [Compact scalar comparison SC3](split-quaternion-comparison-with-the-binary-compact-gram.md).

## Fourier support on a single position cell

The two possibilities for the relative discriminant exponent are an even $`\delta`$ or $`\delta=2e+1`$, by taking the discriminant of an Eisenstein generator. Under the stated hypothesis write $`\delta=2s`$. The relative trace dual of $`S`$ is $`S^\#=\pi^{-s}S`$. The DF character $`\lambda`$ is trivial on $`1+\pi^{e+s} S`$. Use the different-adjusted additive character $`\psi`$ of conductor $`O`$ and the polar form $`\mathrm{Tr}(h\bar\xi)`$. After the SC dilation the unit seed $`b(x)`$ is proportional to $`\lambda(2x)1_{S^\times}(2x)`$. [Conductor of the ramified character](dyadic-conductor-and-smaller-orthogonal-frame.md#1-the-permitted-local-choice).

Put $`r=\delta`$, $`j=2\delta`$ and use $`h\in\pi^{-r}S`$. The function $`\lambda(1+2h)`$ on this additive group is an additive character. The product error $`4hh'`$ lies in $`\pi^{2e-2r}S\subseteq\pi^{e+s}S`$ since $`e\ge5\delta/2`$, and $`1+2h`$ is a unit. The character is trivial on $`\pi^sS`$, hence there exists $`\alpha\in\pi^{-s}S^\#=\pi^{-\delta}S`$ such that
```math
              \lambda(1+2h)=\psi(\mathrm{Tr}(h\bar\alpha)).
```
Its parameter is determined modulo $`\pi^r S^\#`$. Fix a unit $`z_0`$ modulo $`\pi^{3s}S`$ and restrict $`b`$ to the position cell $`z=2x\equiv z_0\bmod\pi^{3s} S`$. Translations by $`\pi^{-r}S`$ preserve this cell because $`e-r\ge3s`$. The translation character of the restricted vector has parameter $`\alpha/\bar z_0`$. Indeed the multiplicative factor is $`\lambda(1+2h/z)`$ and replacing $`z`$ by $`z_0`$ changes the parameter by an element of $`\pi^{3s-\delta}S=\pi^rS^\#`$. Its polar Fourier support thus lies in
```math
                 \pm\alpha/\bar z_0+\pi^r S^\#.                     \tag{RG2}
```
The norm is constant modulo $`O`$ on (RG2). The center belongs to $`\pi^{-r}S`$, the polar dual of $`\pi^r S^\#`$, and $`\pi^r S^\#=\pi^sS`$ has integral norm. For every $`c\in O`$, the lower unipotent therefore acts on that cell by the scalar $`\psi(\pm c N\alpha/Nz_0)`$, by Fourier conjugation of multiplication by a norm phase. The trace ideal is $`\mathrm{Tr}(S)=\pi^s O`$, since its polar dual inside $`F_v`$ is $`S^\#\cap F_v=\pi^{-s}O`$. Expanding the norm of $`z_0+\pi^{3s}u`$ gives $`Nz\equiv Nz_0\bmod\pi^{4s}O`$. The linear increment belongs to $`\pi^{3s}\mathrm{Tr}(S)`$ and the quadratic increment to $`\pi^{6s}O`$. Since $`N\alpha\in\pi^{-2\delta}O`$, the phase depends only on $`Nz\bmod\pi^j O`$. The entire Fourier support of every cell is contained in $`\pi^{-r}S`$.


## Counting the unit norm residues

Let $`C=N(S^\times)\subset O^\times`$. The local norm subgroup has index two on units for a ramified quadratic extension. The quadratic norm character has conductor $`\delta`$, so $`C`$ contains $`1+\pi^\delta O`$. Indeed local reciprocity identifies the norm subgroup with the kernel of the quadratic character, whose conductor is the relative discriminant. The unit norm index follows because the extension has residue degree one and norms realize every valuation. Therefore the number of norm residues modulo $`\pi^j`$ is
```math
                m=|(C\bmod\pi^j)|=\tfrac12(1-q^{-1})q^j .
```
Under $`|b|^2dx`$, $`z=2x`$ is Haar-uniform on $`S^\times`$, and $`Nz`$ is Haar-uniform on $`C`$. [Local reciprocity and conductor-discriminant, Milne](https://www.jmilne.org/math/CourseNotes/CFT.pdf).

In $`K=\mathrm{SL}_2(O)`$ let $`J`$ consist of the matrices with upper-right entry in $`\pi^{2e-j}O`$. For $`\nu\in C\bmod\pi^j`$ put $`b_\nu=b\,1_{\{N(2x)\equiv\nu\bmod\pi^j\}}`$. Equation (RG2) shows that lower unipotents preserve each of their lines. Diagonal units permute them by multiplying norms by squares and act on the seed by a unit character. Upper unipotents at depth $`2e-j`$ act by the distinct characters $`t\mapsto\psi(t\nu/4)`$. These three subgroups generate $`J`$ by integral Gauss decomposition. Each of the mutually orthogonal $`b_\nu`$ has squared norm $`1/m`$. Averaging the rank-one seed operator over the upper subgroup removes the off-diagonal terms and gives $`1/m`$ times the projection onto their span. The span is $`J`$-invariant, so this is also the $`J`$-averaged operator.

Its distinct $`K/J`$ translates are orthogonal. For a matrix outside $`J`$ with nonunit upper-right entry, integral Gauss decomposition gives a lower triangular factor followed by an upper unipotent $`n(t)`$ with $`v(t)<2e-j`$. The lower triangular factor preserves the indicated span. The matrix entry of $`n(t)`$ between two different $`b_\nu`$ is zero by support. On a single $`b_\nu`$ it is proportional to the mean of $`\psi(tu/4)`$ on $`\nu+\pi^jO`$. This whole ball lies in $`C`$ and the conditional norm distribution is additive Haar there, giving zero. For a unit upper-right entry the matrix lies in the lower triangular double coset of the Weyl element, by integral elimination. Its middle Fourier transform has image supported in $`\pi^{-r}S`$ on the span by (RG2). This is disjoint from $`(1/2)S^\times`$ because $`e>r`$. All entries again vanish.

The index is $`[K:J]=(1+q^{-1})q^{2e-j}`$. Averaging over the translates gives the scalar $`1/(m[K:J])`$ times the orbit projection. This equals (RG1). If $`f(k)=\langle\omega(k)b,b\rangle`$, inserting the frame gives $`f*f=g_v f`$. Integration in any scalar block gives $`G_b^2=g_v G_b`$ and positivity proves the spectral assertion there. [Scalar Gram and transfer by convolution SC7](split-quaternion-comparison-with-the-binary-compact-gram.md#4-positive-eigenvalues-at-odd-ramified-places).

## What remains in the global spectrum

Write $`f_v=[O/\pi:\mathbb F_2]`$. On the relatively ramified dyadic places missed by (RG1), $`e_v<5\delta_v/2`$. Thus
```math
 \sum_{\mathrm{remaining}}[F_v:\mathbb Q_2]
       \le \tfrac52\sum_{v\mid2} f_v\delta_v
       \le \tfrac52\log_2 N_{F/\mathbb Q}\mathfrak d_{E/F}=o_B(d).           \tag{RG3}
```
Combining (RG1), OG1 and SC7 with SC3 shows that if the absolute local degrees on this remaining set are uniformly bounded by a fixed $`M`$, all positive Rallis eigenvalues are $`4^{-d}\exp(\pm o_{B,M}(d))`$. Here bounded degree gives a fixed positive floor on positive compact eigenvalues over the finite list of local data, as in OG1. This yields $`(D^2\mu_{\rm inv})^{1/d}\to1/(16\pi)`$ for the full joint period on these even-degree finite-split families when the trace-field root discriminant tends to infinity. The floor hypothesis permits arbitrarily large local degrees at relatively ramified dyadic places satisfying $`e_v\ge5\delta_v/2`$. [Relative discriminant bound RC3](relative-lvalue-damping.md). [Sharp period scale and inverse-weight convention](sharp-period-scale-from-the-dyadic-weil-action.md#trace-inverse-weight-and-disjoint-tubes).

For general fields it would suffice to prove a lower bound $`q_v^{-C\delta_v}`$ with an absolute $`C`$ for all positive compact eigenvalues at the remaining places. Multiplying such bounds costs at most $`\exp(o_B(d))`$ by (RG3) and RC3. The degree sum alone gives no lower bound on the smallest positive eigenvalue of a varying local block.


## A quantitative lower bound on the remaining finite blocks

There is an absolute constant $`C`$ such that at each remaining place every positive compact eigenvalue satisfies
```math
                  \lambda_{\min}^+\ge
                       \exp(-C q^{5\delta}\delta\log q).               \tag{RG4}
```
In particular the full inverse-weighted limit in (RG3) holds whenever
```math
                 \sum_{\mathrm{remaining}}
                       q_v^{5\delta_v}\delta_v\log q_v=o(d).          \tag{RG5}
```
This criterion permits unbounded absolute local degrees. If $`k_d=\sum_{\rm remaining}f_v\delta_v>0`$ and $`m_d=\max_{\rm remaining}f_v\delta_v`$, it suffices that $`2^{5m_d} k_d=o(d)`$. Relative discriminant control already gives $`k_d=o_B(d)`$.

To prove (RG4) let $`M=\pi^{2\delta}S`$ and take the finite-function space supported on $`M^\#=\pi^{-2\delta}S^\#`$ and periodic under $`M`$. Its dimension is $`n=[M^\#:M]=q^{9\delta}`$, since $`[S^\#:S]=q^\delta`$. It contains the dilated seed. Indeed $`S^\#`$ has valuation $`-\delta`$ in $`E_v`$, so $`M^\#`$ has valuation $`-5\delta`$ there, while the seed support has valuation $`-2e>-5\delta`$. For period invariance, $`2M\subseteq\pi^{e+\delta}S`$ and DF gives that period on the unit cutoff. Integral upper unipotents preserve the space by the duality of $`M,M^\#`$ and the integrality of $`N(M)`$. Diagonal units preserve both ideals, and the Weyl element acts by their finite Fourier transform. Use the orthonormal basis of indicators of the $`M`$-cosets in $`M^\#`$.

The principal subgroup of depth $`6\delta`$ acts trivially on frames in this space. Upper unipotents at that depth have trivial norm phase, since $`v_F(Nx)\ge-5\delta`$ on $`M^\#`$. Fourier conjugation gives the same conclusion for lower unipotents. Diagonal units congruent to one at that depth preserve each coset and act by a common scalar. These three groups generate the principal subgroup by Gauss decomposition. Thus its cosets suffice for averaging, and their number $`I`$ is at most $`q^{24\delta}`$ by counting four matrix entries.

All upper norm phases and finite Fourier entries, after removal of the Fourier normalization, lie in a fixed cyclotomic field $`K_0=\mathbb Q(\zeta_{2^{18}})`$. Indeed all norm and polar arguments lie in $`\pi^{-6\delta}O`$, and $`\delta\le2e+1\le3e`$. Multiplication by $`2^{18}`$ brings them into the conductor. One may omit the common phase of a unitary matrix acting on a frame. The Fourier matrix then has entries roots of unity divided by $`\sqrt n`$, and $`n`$ clears these denominators in the ring of integers of $`K_0`$. Here $`\sqrt2\in K_0`$. In integral Gauss and Weyl factorizations every compact element needs at most six such Fourier transforms or inverses. In fact a nonunit upper-right entry uses a lower, a diagonal and an upper subgroup, and the other cell uses two lower subgroups and one Weyl element with diagonal units.

Write $`n_b`$ for the number of cosets on which the seed is supported. Its unit frame has entries in $`\{0,1/n_b,-1/n_b\}`$ because the DF character is quadratic. If $`F_b`$ is the average of its conjugated frames, then $`Q F_b`$ has algebraic integer entries for $`Q=I n_b n^{12}\le q^{141\delta}`$. Every Galois conjugate of $`F_b`$ is positive of trace one, since complex conjugation commutes with the cyclotomic automorphisms and unitary matrices stay unitary under them. Let $`a`$ denote the product of its nonzero eigenvalues, and $`l`$ its rank. All conjugates of $`a`$ lie in $`(0,1]`$, since rank is preserved and $`a`$ is the sum of the order-$`l`$ principal minors. The nonzero algebraic integer $`Q^l a`$ has absolute field norm at least one. Consequently
```math
                   \lambda_{\min}^+(F_b)\ge a\ge
                           Q^{-l[K_0:\mathbb Q]} .
```
The torus orbit count below gives $`l\le C_1 q^{5\delta}`$, proving (RG4) for the compact orbit frame. Its nonzero spectral values include those of the scalar compact Gram on any block. To see this, each convolution power $`f^{*k}`$ is the matrix coefficient obtained by inserting $`F_b^{k-1}`$ in $`f`$. The polynomial $`x\prod_t(x-t)`$, with $`t`$ ranging over the distinct positive eigenvalues of $`F_b`$, therefore annihilates scalar convolution by $`f`$, since $`b`$ belongs to the range of $`F_b`$. Thus (RG4) also holds on the physical scalar blocks. The product comparison (SC3), the total local degree bound (RG3) and (RG4) now prove the criterion (RG5).


Every compact translate of $`b`$ transforms by the same character under $`T=S^\times\cap\ker N`$, since $`T`$ commutes with the Weil action. Thus $`l`$ is at most the number of $`T`$-orbits on the coset indicators. On a transitive permutation orbit a fixed character has multiplicity at most one. Choose a uniformizer $`\varpi`$ of $`E_v`$. Scaling by $`\varpi^{5\delta}`$ identifies the positions $`M^\#/M`$ with $`S/\varpi^{9\delta}S`$, equivariantly under $`T`$. At nonzero positions of valuation $`9\delta-m`$, $`1\le m\le9\delta`$, the orbit count equals
```math
 [S^\times:T(1+\varpi^m S)]=[C:N(1+\varpi^m S)].
```
If $`m>2e`$, logarithm and exponential are inverse on that multiplicative filtration. The trace ideal is $`\mathrm{Tr}(\varpi^mS)=\pi^{\lfloor(m+\delta)/2\rfloor}O`$, since its dual is $`F_v\cap\varpi^{-m}S^\#`$. This exponent exceeds $`e`$ because a ramified quadratic dyadic discriminant has $`\delta\ge2`$. Taking logs of norms gives $`N(1+\varpi^m S)=1+\pi^{\lfloor(m+\delta)/2\rfloor}O`$. If $`m\le2e`$, use inclusion of the subgroup at $`m=2e+1`$. Summing the indices for $`m>2e`$ gives at most $`4q^{5\delta}`$ by a geometric series, with each exponent occurring at most twice. For the smaller $`m`$ their total is at most $`2e\,q^{\lfloor(2e+1+\delta)/2\rfloor}\le5\delta\,q^{3\delta}`$. Here $`2e<5\delta`$ on the remaining places. Including the zero position proves the asserted absolute bound $`l\le C_1 q^{5\delta}`$.
