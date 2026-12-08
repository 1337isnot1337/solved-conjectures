# When a small Mahler measure determines escape from a fixed arc

Let $`P`$ be the minimal polynomial of a nontorsion algebraic unit $`\alpha`$, let $`d=\deg P`$ and let $`H=\ln M(P)`$. Given a root $`x\bmod p`$, a width $`m`$ and a starting law $`\nu`$ on $`\mathbb F_p`$, write

```math
 R_{\nu,m}(\rho)=\Pr_{l\sim\nu}\{\|lx^i/p\|_{\mathbb R/\mathbb Z}\le\rho
                             \text{ for every }0\le i\lt m\}.
```

Consider moving sources with $`H\to0`$ and $`p\to\infty`$. Their existence would disprove Lehmer's conjecture. A sequence of compatible marks is understood throughout. The theorem holds at every such prime, with uniform starting measure on the whole field. It also holds for any law of additive bias $`\max_{v\ne0}|\widehat\nu(v)|\le p^{-\kappa}`$ with fixed $`\kappa>0`$. For the whole field take $`\kappa=1`$. This includes each prescribed coset and each segment of at least $`p^\gamma`$ distinct consecutive multiplicative powers, with $`\kappa`$ depending only on fixed $`\gamma>0`$. [Character bounds for multiplicative windows](multiplicative-windows-and-products-of-small-prime-cycle-frequencies.md#heat-averages-on-multiplicative-windows)

Fix $`0<\rho<1/2`$, or let the aperture move, and write $`\epsilon=1/2-\rho`$, $`M=\lceil 4/\sin^2(\pi\epsilon)\rceil`$. Assume that for some fixed $`\delta>0`$,

```math
 d\ln(2dmM/\rho)=o(mH),\qquad  mH\le(1-\delta)\kappa\ln p.               \tag{1}
```

Choose a conjugation-invariant set of $`s`$ expanding roots of $`P`$, counting a complex pair twice. One can use the inverse unit throughout instead. Write $`H_S=\sum_{z\in S}\ln|z|`$, $`h=\max_{z\in S}\ln|z|`$, and $`L=\ln(1/h)`$. Suppose $`H_S\gg H`$, $`s\le L^{1/10}`$ and $`s^2\ln(2M)=o(L)`$. Then

```math
       (1-o(1))mH_S\ \le\ -\ln R_{\nu,m}(\rho)\ \le\ (1+o(1))mH.         \tag{2}
```

In particular $`-\ln R_{\nu,m}(1/5)\sim mH`$ if the selected roots account for $`(1-o(1))H`$. This includes every near-one Salem sequence and every sequence with a bounded number of expanding conjugates. There is no condition on the angular separation of those conjugates. For bounded $`s`$ the excluded antipodal interval may even shrink with $`\ln(1/\epsilon)=o(\ln(1/h))`$. At the original width $`m=\lceil\log_2p\rceil`$ the second condition of (1) is automatic. The exact zero-carry count at a fixed source requires an aperture depending on its polynomial. The hard interval in (2) permits nonzero carries. [Fixed-source exit times](the-time-delays-of-a-multiplicative-orbit-leaving-the-central-arc.md#the-exponential-rate-at-a-fixed-algebraic-unit) · [One-choice construction at one expanding place](sampling-powers-at-a-prescribed-weight-in-the-prime-cycle.md#the-largest-fiber-for-positive-real-powers)

## A code that tolerates different harmonics on its sites

We construct a library of $`s`$-tuples of exponents in one block of length $`D`$. Entries of a tuple may be chosen dependently. In each block independently choose one tuple uniformly from the library. Assign any integer coefficients $`c_1,\ldots,c_s`$ with $`1\le |c_j|\le M`$ to its positions, using the same coefficients for every candidate tuple in that block. Coefficients can vary from one block to the next. If $`k=\lfloor m/D\rfloor`$, every such specification gives distinct native sums for all choices in the $`k`$ blocks. For a library of size $`Y`$ we will obtain

```math
 \ln Y\ge D H_S-o(DH_S),\qquad kD\sim m,\qquad s\ln(2M)=o(DH_S).          \tag{3}
```

First discard roots with $`\ln|z|< h L^{-1/4}`$. Their combined height is at most $`s hL^{-1/4}=o(H_S)`$. Relabel the retained count as $`s`$ and call their smallest logarithmic modulus $`h_0`$. On the real algebra $`V=\mathbb R[T]/\prod_{z\in S}(T-z)`$ of dimension $`s`$, let $`U`$ be multiplication by $`T`$ and $`v=1`$. The determinant of $`U`$ has absolute value $`e^{H_S}`$, using the retained sum for the construction. Put $`N=\lceil1/h\rceil`$. Give $`V`$ Euclidean coordinates in which the symmetric convex hull of $`U^jv`$, $`0\le j\le sN`$, lies between the unit ball and its $`\sqrt s`$ dilation, by John's ellipsoid theorem. These vectors span since $`v`$ is cyclic. Choose $`s`$ of them, at indices $`b_j`$, successively with perpendicular component of length at least one relative to the previous span. This is possible by the inner ball. Their column matrix has determinant of magnitude at least one, operator norm at most $`s`$ and least singular value at least $`s^{1-s}`$.

For $`0\le i\le N`$, $`\|U^i\|\le e^{Cs}`$ with an absolute $`C`$. Indeed the characteristic polynomial of $`U^N`$ has coefficient one-norm at most $`(1+e^{Nh})^s`$. For any generator whose index after a shift exceeds $`sN`$, its image is a linear combination of generators at indices obtained by subtracting $`N,2N,\ldots,sN`$. They all lie in the original hull. This proves the bound on the unit ball. Since $`|\det U^i|\ge1`$, it also gives $`\|U^{-i}\|\le e^{Cs^2}`$.

Put $`K=\lfloor e^{L/(s+1)}\rfloor`$. Simultaneous Dirichlet approximation of the root arguments supplies $`1\le a\le K^s`$ such that every eigenvalue of $`U^a`$ is within $`C/K`$ of one. The modulus estimate uses $`ah\le1/K`$. Choose $`J=\lfloor cK\rfloor`$ with a small absolute $`c`$. Then $`Ja\le N`$ and the operator $`B=J^{-1}\sum_{j<J}U^{aj}`$ has norm at most $`e^{Cs}`$. Every eigenvalue of $`B`$ lies within $`1/2`$ of one, by summing the corresponding geometric progression. Its inverse norm is at most $`e^{Cs^2}`$ by its determinant. Thus

```math
 \|U^a-I\|=\|(U^{aJ}-I)B^{-1}/J\|\le e^{Cs^2}/K .
```

Take $`w=\lfloor K e^{-C_1s^2}\rfloor`$ with a sufficiently large absolute $`C_1`$, so $`\ln w\sim L/(s+1)`$ along growing or bounded $`s`$. The raw tuples are $`(b_j+a r_j)_{j=1}^s`$ with $`0\le r_j<w`$. Normalize their weighted outputs by the invertible map $`[w(U^a-I)]^{-1}`$, which commutes with $`U`$. A difference at a single site, after normalization, is $`c_j(r_j-r'_j)/w`$ times a column obtained by averaging powers of $`U^a`$ on $`U^{b_j}v`$ between the two indices. An unchanged site can use the original column. The operator distance of any such average to the identity is bounded by $`e^{w\|U^a-I\|}-1`$. With the chosen $`C_1`$ the perturbed column matrix still has least singular value at least $`s^{1-s}/2`$. Consequently distinct raw outputs for a fixed harmonic tuple have Euclidean separation at least $`e^{-Cs^2}/w`$. Their pairwise differences have norm at most $`e^{Cs^2}M`$. These estimates apply even to nearly coincident expanding roots.

Set $`D=\lfloor[\ln w-C_2(s^3+s\ln(2L))]/h\rfloor`$ for a large absolute $`C_2`$. Then $`hD\sim\ln w`$, and $`sN+aw<D`$ eventually, so all raw positions fit. The norms of both powers of $`U`$ needed at this depth satisfy

```math
 \|U^D\|\le w,\qquad \|U^{-D}\|\le1/2 .
```

For details write $`D=jN+i`$, $`0\le i<N`$. In the complex Schur triangular form of $`U^{\pm N}`$ its strictly upper triangular part has norm at most $`2e^{Cs^2}`$. In a product of $`j`$ triangular matrices, terms with more than $`s-1`$ strictly upper triangular factors vanish. Bounding the other factors by their maximal diagonal modulus gives
$`\|U^{D}\|\le e^{Cs^3}(1+j)^s e^{hD}`$ and $`\|U^{-D}\|\le e^{Cs^3}(1+j)^s e^{-h_0 D}`$. The bounded leftover of length $`i`$ and at most $`s-1`$ omitted diagonal factors are absorbed in the prefactor. Now $`j=O(L)`$ and $`h_0D\gg L^{3/4}/(s+1)`$, which dominates $`s^3+s\ln(2L)`$. This proves both estimates.

At the latest differing block, all earlier normalized block differences together lie in the ellipsoid $`2e^{Cs^2}M U^{-D}\mathbb B`$, where $`\mathbb B`$ is the Euclidean unit ball. This follows by summing the geometric series of norms after removing the common $`U^{-D}`$. Each semiaxis of this ellipsoid is at least $`1/w`$ by the bound on $`\|U^D\|`$. For any fixed harmonic tuple, pack disjoint balls of radius $`e^{-Cs^2}/(3w)`$ about the raw outputs lying in any translate of the ellipsoid. Enlarging the ellipsoid by that radius costs at most a factor $`2^s`$ in volume. The determinant of $`U^{-D}`$ therefore bounds the number packed by
$`w^s\exp[-D H_S+O(s^3+s\ln(2M))]`$.
Take the union over the at most $`(2M)^s`$ harmonic tuples and greedily retain labels, deleting the points in these forbidden ellipsoids after each selection. The resulting library satisfies $`\ln Y\ge D H_S-O(s^3+s\ln(2M))`$. No two library labels have a difference inside the forbidden ellipsoid at any fixed harmonic assignment. Thus equality at the highest differing block is impossible, even with different assignments in earlier blocks. Here $`D H_S\ge hD\gg L/(s+1)`$, enough to absorb the error. Also $`m h\ge m H_S/s\gg\ln(2m)`$ by (1), $`s\le d`$, and $`H_S\gg H`$. This implies $`m/D\to\infty`$ since $`L\le\ln m`$ eventually. It proves (3).

## From the code to the actual aperture

For any harmonic assignments, the coefficient one-norm of a difference of two code sums is at most $`2skM\le2smM`$. At the modulus $`p`$ every nonzero native difference stays nonzero, since its integral norm has logarithm at most $`d\ln(2smM)+(m-1)H<\ln p`$ by (1). This proves the same injection at the actual prime, including when different positions in a raw tuple happen to overlap. For the inverse unit reverse all indices by multiplication by $`x^{m-1}`$. Every resulting position belongs to the original window and nontrivial additive bias is invariant under such a dilation.

The degree-$`M-1`$ Fejér kernel $`K_M(t)=M^{-1}|\sum_{j<M}e^{2\pi ijt}|^2`$ centered at $`1/2`$ has $`K_M(t-1/2)\le1/4`$ on $`\|t\|\le\rho`$. The trigonometric polynomial $`1-K_M(t-1/2)`$ has zero mean, Fourier coefficient one-norm at most $`M`$, and is at least $`1/2`$ on the entire inside arc. For a start inside at every site, multiply this polynomial on the $`s`$ entries of each candidate label, then average over the library in one block. The result is at least $`2^{-s}`$. Its Fourier expansion uses only harmonics with **every component nonzero**. Thus some harmonic tuple in the block has mean exponential of modulus at least $`(2M)^{-s}`$. This argument allows any correlations among the entries of a library label.

Multiply over the $`k`$ blocks, square, and bound the product of maxima by the sum over harmonic assignments. Each squared product is the squared characteristic function of an independently sampled sum with $`Y^k`$ equally likely, distinct endpoints. Its field mean equals $`Y^{-k}`$ and its Fourier coefficients are nonnegative and sum to one. Replacing the uniform law by $`\nu`$ adds at most $`p^{-\kappa}`$. Consequently

```math
 R_{\nu,m}(\rho)\le (2M)^{3sk}\big(Y^{-k}+p^{-\kappa}\big).               \tag{4}
```

Together (1), (3) and (4) give the lower bound on the negative logarithm in (2).

For the opposite bound, the trace-dual box gives at least $`p(c\rho/d)^d e^{-mH}`$ field starts inside the arc of radius $`\rho/2`$, after reducing that radius to $`1/8`$ if necessary. The normalized autocorrelation of that set is bounded by one, supported on the radius-$`\rho`$ event, and has nonnegative Fourier coefficients summing to one. Its mean on $`\nu`$ is at least $`(c\rho/d)^d e^{-mH}-p^{-\kappa}`$. Equation (1) absorbs both errors. This proves (2). [The trace-dual box at every reduction](how-many-frequencies-preserve-a-slow-binary-fourier-product.md#the-starts-with-uniformly-small-phases)

## Complete radicals

One can also use independent copies of the construction in field-independent residue classes. For example suppose $`\alpha^a=\beta`$ has full relative degree $`[\mathbb Q(\alpha):\mathbb Q(\beta)]=a`$. Then $`H_\alpha=H_\beta=H`$. If $`\beta`$ satisfies the signature and aperture hypotheses for (2), that conclusion holds for $`\alpha`$ with the height contribution $`H_S`$ of $`\beta`$, under (1) using the actual degree $`d`$ of $`\alpha`$. Indeed take $`a`$ lanes of width $`\lfloor m/a\rfloor`$ in the original powers. In each lane use the code over $`\beta`$ just constructed. Native injectivity across all lanes follows from linear independence of $`1,\alpha,\ldots,\alpha^{a-1}`$ over $`\mathbb Q(\beta)`$. Since $`d/a\ge s`$, (1) gives $`(m/a)h\gg\ln(2m)`$, so rounding the block lengths still costs a vanishing fraction. The full collection of labels has degree below $`m`$ and coefficient one-norm at most $`2smM`$ for differences. Its prime transfer, bias estimate and Fourier test are unchanged with $`ak`$ blocks. This includes complete radicals of arbitrarily growing relative degree. When the selected embeddings carry only part of the Mahler measure, (2) supplies that part of the escape rate. It leaves open the full rate for unrestricted numbers of expanding directions.

## The gap containing a uniform orbit site

Take a prescribed multiplicative coset of order $`q\ge p^\gamma`$ with fixed $`\gamma>0`$, and put an exit at each site outside the central arc. Sample a site uniformly and let $`G`$ be the length of the gap containing it, counting the first exit and its following inside sites. This samples the exit delays in proportion to their lengths. Under (1) and the hypotheses of (2), including its complete radical extension, assume $`H_S/H\to1`$. Then for every fixed $`\lambda\ge0`$,

```math
  \frac{-\ln\Pr(G\ge m)}{mH}\longrightarrow1,\qquad
  \frac{\ln\mathbb E\exp(\lambda H\min(G,m))}{mH}
                 \longrightarrow(\lambda-1)_+.                          \tag{5}
```

Indeed (2) gives $`R_{\nu,m}<1`$ eventually, so the orbit has an exit. Write its cyclic gap lengths as $`g`$. Each gap contributes $`(g-j)_+`$ possible starting sites that stay inside for $`j`$ consecutive steps, hence $`qR_{\nu,j}=\sum_g(g-j)_+`$. Each $`g\ge j`$ contributes at least $`\tau g`$ to the sum for $`\lfloor(1-\tau)j\rfloor`$. Thus for fixed $`0<\tau<1`$,
$`R_{\nu,j}\le\Pr(G\ge j)\le\tau^{-1}R_{\nu,\lfloor(1-\tau)j\rfloor}`$. Every fixed positive fraction of $`m`$ still satisfies (1). Apply (2) at both widths, let $`\tau\downarrow0`$, and obtain the first limit, also with $`m`$ replaced by $`\lfloor c m\rfloor`$ for each fixed $`0<c\le1`$. [Exit counts and the Wigner–Smith delay matrix](the-time-delays-of-a-multiplicative-orbit-leaving-the-central-arc.md#measuring-the-time-between-exits)

The expectation in (5) is at least one and at least $`e^{\lambda Hm}\Pr(G\ge m)`$. For the upper bound divide $`[0,m]`$ into $`J`$ equal intervals and round their endpoints down. On interval $`i`$, bound the exponential by its value at the upper endpoint and bound the probability by the tail at the lower endpoint. The last interval includes the atom of the truncated variable at $`m`$. The finite sum has upper log rate at most $`(\lambda-1)_++\lambda/J`$. Sending $`J\to\infty`$ proves (5).
