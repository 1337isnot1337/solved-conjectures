# Both binary endpoints of a coplanar Salem return

Fix the full-level, even-trace-degree Salem packet with quaternion algebra split at every finite place. Orient each target geodesic. On an incoming coplanar lift choose the orientation obtained by transporting the target tangent along the common perpendicular. Its binary label is then intrinsic to this ordered return, including for self-translates. Let $`N_{J,i;I}(H)`$ be the count from binary class $`I`$ at target $`(J,i)`$, modulo pure target translations, with distance cosine at most $`H`$. It sums to the all-source count (CR2)–(CR3). Set $`V=V_4(\mathop{\mathrm{arcosh}}H)`$. The matrix
```math
       K_{JI}=\lim_{H\to\infty}N_{J,i;I}(H)/V
```
is independent of the target quaternion record $`i`$. It has a positive Gram decomposition on the binary class group $`C_E`$. Its kernel consists **exactly of functions odd under class inversion**. Thus its rank is $`(|C_E|+|C_E[2]|)/2`$. This statement concerns the geometric count with its two binary endpoints recorded. [Geometric labels and reversal](joint-binary-quaternion-packet.md#2-joint-axes-on-the-actual-compact-quotient). [The count and its one-endpoint density CR1–CR9](counting-coplanar-returns-from-every-binary-label.md).

## The Gram matrix from local source choices

Use counting coordinates on $`C_E`$, writing $`e_J`$ for a point mass. Let $`\mathfrak q`$ range over relative norms of primitive integral $`E`$-ideals, with primitivity relative to extended $`F`$-ideals. There are no inert factors, and ramified exponents are at most one. Let $`r`$ count the distinct split primes of $`F`$ in $`\mathfrak q`$. Write $`s`$ for a squareclass passing the three tests of (CR9) at $`\mathfrak q`$. It is a relative element norm, negative at the primary place and positive elsewhere, and $`\mathfrak q(s)^{-1}`$ is a square of an ideal. These tests depend only on $`\mathfrak q`$. At this squareclass choose $`n\in E`$ of norm $`s`$ and $`\mathfrak b`$ with $`(s)\mathfrak b^2=\mathfrak q`$. Each primitive ideal $`\mathfrak l`$ of relative norm $`\mathfrak q`$ gives one target and line by
```math
                 J(\mathfrak l)=[(n)\mathfrak b\,\mathfrak l^{-1}]
                        \ \in C_E .
```
There are $`2^r`$ choices of $`\mathfrak l`$. At each split prime of exponent $`e`$ put the entire exponent at either prime above it. Define $`\mu_{\mathfrak q,s}`$ as the distribution of $`J(\mathfrak l)`$ for these independent fair choices. Repeated binary classes retain their multiplicities. Then
```math
 K=\sum_{\mathfrak q}\ \sum_{s}
          2^r c(\mathfrak q)\,\mu_{\mathfrak q,s}\mu_{\mathfrak q,s}^{\,t}.
                                                                  \tag{BE1}
```
Here $`c(\mathfrak q)`$ is the intensity of a single target normal line in (CR6). The row sums of (BE1) are the previous $`c_J`$.

Indeed, at height $`1+2k`$ the formula (CR4) chooses the target lattice locally if $`\mathfrak p^e\mid k`$, and its reflection if $`\mathfrak p^e\mid(k+1)`$, at each split prime of $`\mathfrak q`$. In the latter case, interchange the two primes in the corresponding factor of $`\mathfrak l`$, leaving the other factors as they were. This gives an ideal $`\mathfrak l'`$. The source label from the isometry fixing the common tangent is exactly $`J(\mathfrak l')`$. In fact, at a split prime the first exponent of $`(n)\mathfrak b\,\mathfrak l^{-1}`$ is $`j`$, and reflecting replaces it by $`v_{\mathfrak P}(n)-v_{\bar{\mathfrak P}}(n)-j`$, the result of interchanging the exponents of $`\mathfrak l`$. Nonsplit primes require no change.

In the divisor expansion for the quaternion mean, at modulus $`\mathfrak u=\mathfrak q\mathfrak a`$ the two allowed residues modulo every prime power are $`0,-1`$. Specifying which split factors to interchange leaves exactly $`2^{\omega(\mathfrak u)-r}`$ residues by the Chinese remainder theorem. Each residue contributes the same zero Fourier coefficient, including at dyadic primes. Consequently all $`2^r`$ interchange patterns have equal density for each $`\mathfrak l`$. Independently choosing the initial ideal and the pattern makes the final ideal independent of the initial one, with the same uniform law. This gives (BE1) at each $`(\mathfrak q,s)`$. The absolutely summable tail and the pointwise quaternion error for each fixed field are bounded by the unrestricted estimates proving (CR7), since selection by a pattern only splits the sums.

## Which functions can be detected

Complex conjugation of fractional ideals here denotes the nontrivial $`E/F`$ involution. For fixed $`n,\mathfrak b`$ one has $`J(\bar{\mathfrak l})=J(\mathfrak l)^{-1}`$ in the class group, because their product is the principal norm-one ideal $`(n/\bar n)`$. Complementing every split choice pairs these two classes. Every vector $`\mu_{\mathfrak q,s}`$ is therefore inversion-even.

For the converse, let $`J`$ be any representative norm-one ideal and take $`y=\lambda-\lambda^{-1}`$. At target $`O_E`$ let $`\mathfrak b_0`$ be the scalar ideal of $`y`$ and put $`\mathfrak l_0=(y)\mathfrak b_0`$. This primitive ideal is invariant under conjugation. It has only ramified prime factors. Choose an absolute residue-degree-one prime $`\mathfrak P`$ in the narrow ideal class of $`J^{-1}`$, outside the finitely many rational primes ramified in $`E/\mathbb Q`$ or dividing $`\mathfrak l_0`$. Such primes exist by Chebotarev in the narrow class field of $`E`$, since the higher-degree primes have Dirichlet density zero. Its prime below in $`F`$ splits in $`E`$. Take $`(x)=\mathfrak P J`$ with $`x`$ positive at both real places. Then $`n=yx`$ has the required norm signs, and
```math
       (n)\mathfrak b_0 J^{-1}=\mathfrak l_0\mathfrak P .
```
The right side is primitive, so $`\mathfrak b_0`$ is precisely the scalar ideal required by (CR1). There is one split factor, and its two choices give exactly $`\mu=(e_J+e_{J^{-1}})/2`$. This applies also to self-inverse classes. Positivity in (BE1) now proves the stated kernel and rank. A lower bound uniform over fields for all the even eigenvalues would require quantitative control on the weights of these or other detecting terms. [Milne, Class Field Theory, ray class fields and the prime density theorem](https://www.jmilne.org/math/CourseNotes/CFT.pdf).

There is also a relative spectral bound separately in **every** character space of the first-frequency subgroup $`H_2`$. Let $`\lambda_{j,\chi}`$ be the decreasing eigenvalues of $`K`$ on the $`\chi`$-space for translations by $`H_2`$, completed by zeros. For fixed $`0<\epsilon<1`$ along bounded Salem families of growing degree,
```math
  \lambda_{1,\chi}\ge m_0 c(\mathfrak r),\qquad
  \frac{\lambda_{j,\chi}}{\lambda_{1,\chi}}
       \le \exp(o_{B,\epsilon}(d))\,j^{-2+\epsilon},
  \qquad m_0=|\ker(\mathcal S\to H_2)|.                              \tag{BE3}
```
Here $`\mathfrak r=N_{E/F}\mathfrak l_0`$ is the marked parity ideal. It has no split factors. Its squareclasses give point masses at the elements of $`H_2`$, each with multiplicity $`m_0`$, so its contribution is exactly $`m_0 c(\mathfrak r)`$ times the coordinate projection onto $`H_2`$. Every character sector contains one dimension of that projection.

For fixed $`\mathfrak q`$ all the vectors $`\mu_{\mathfrak q,s}`$ are translates of one vector by the elements of $`H_2`$ counted with multiplicity $`m_0`$, by (CR9). Hence $`K`$ commutes with these translations. In one character space the orthogonal projections of these translates are scalar multiples of each other. The projection of a point mass has squared norm $`1/|H_2|`$, so the projection of the probability vector $`\mu`$ has squared norm at most $`1/|H_2|`$ by convexity. It follows that each $`\mathfrak q`$ contributes rank at most one in that space, with trace at most $`m_0\,2^r c(\mathfrak q)`$. This holds even when different translates give the same probability vector.

For every fixed $`0<e<1`$ the rank from $`N\mathfrak q\le U`$ is at most $`U^{1+e}\exp(o_{B,e}(d))`$, by the ideal sum at exponent $`1+e`$. Relative to $`m_0 c(\mathfrak r)`$ the remaining trace is at most $`U^{-1+e}\exp(o_{B,e}(d))`$ by the normalized Euler sum and marked-ideal lower bound in (CR9). Both bounds are uniform for $`U\ge1`$. Choose a common factor $`A_d=\exp(o_{B,e}(d))\ge1`$ for these two estimates. When $`j\ge2A_d`$ take $`U=(j/(2A_d))^{1/(1+e)}`$. After at most $`j/2`$ dimensions, the remaining eigenvalues have sum at most the tail trace by the variational principle. Thus $`\lambda_{j,\chi}/\lambda_{1,\chi}\le 2A_d U^{-1+e}/j`$. For $`j<2A_d`$ use monotonicity. Choosing $`e`$ with $`2/(1+e)>2-\epsilon`$ proves (BE3). Taking all ideals in the same trace bound also gives $`\|K\|\le m_0c(\mathfrak r)\exp(o_B(d))`$. There are at least $`|H_2|`$ eigenvalues within this subexponential factor of the global leader. The unresolved degree factor in (BE3) matters for fixed $`j`$.

## A relative error for the actual two-ended counts

Suppose $`d,D^{1/d}\to\infty`$ at bounded Salem measure, where $`D`$ is the absolute trace-field discriminant. For fixed $`\eta>0`$ and $`K_0>1+\eta`$ there is $`c>0`$ such that, for $`D^{1+\eta}\le H\le D^{K_0}`$,
```math
 \sum_J\left\|\sum_I
     \left|N_{J,i;I}(H)/V-K_{JI}\right|\right\|_{L^2(i)}
                \le D^{-c}\sum_J c_J .                               \tag{BE2}
```
The norm is in the proper quaternion probability at fixed target class. This estimate takes the absolute values before summing over source labels. In particular all bounded inversion-odd functions of the incoming label cancel up to the error (BE2), even with an additional target weight of conditional $`L^2(i)`$ norm at most one in each $`J`$.

To prove (BE2), first take the quaternion mean. For $`N\mathfrak u\le D^{\eta/4}`$ use the small-modulus Poisson estimate in (WC1) separately on each residue. Its relative power saving is uniform in the residue, so segregating residues by their source labels preserves the sum of the absolute error bounds. For larger moduli bound the two nonnegative contributions by their sum before grouping. The sum over targets is at most $`|\mathcal S|`$ times the ideal tail (WC2), since each primitive ideal occurs on exactly $`|\mathcal S|`$ target lines when admissible. Here $`\mathcal S`$ is the group of positive even-valuation norm squareclasses (FSH3). The main-term tail has the same factor. Divide by the lower bound $`\sum_J c_J\ge |\mathcal S|D^{-2}\exp(-O_B(d))`$ from the marked parity ideal to get a relative power saving. [Uniform Poisson estimates, divisor tails and all-label mean](uniform-coplanar-counts-and-collars-on-the-whole-salem-packet.md).

For the centered quaternion fluctuations take the triangle inequality in $`L^2(i;\ell^1(I))`$ before summing over $`J`$. At a fixed $`k`$ each target line contributes one centered Brandt row to a **single** source label; the row has conditional $`L^2`$ norm at most $`C_{B,K_0}^d H D^{-3/4}`$. Across all target classes there are at most $`|\mathcal S| C_{B,K_0}^d`$ such lines, by summing primitive ideals over divisors of $`(k(k+1))`$ and using (CR9) and the polynomial-range divisor estimate. There are at most $`C^d H/\sqrt D`$ choices of $`k`$. After division by $`V\asymp H^3`$ the result is $`|\mathcal S|C_{B,K_0}^d H^{-1}D^{-5/4}`$. Relative to the same lower bound this is at most $`D^{3/4+o(1)}/H`$. This proves (BE2) for individual quaternion targets in the stated mixed norm. The period operator in the Mahler criterion also depends on the incoming quaternion coordinate and on potentially large tube weights. Its required lower bound remains open.

In particular the finite-height, quaternion-averaged matrix $`K_H=(\mathbb E_iN_{J,i;I}(H)/V)_{JI}`$ has a **relative operator-norm** approximation in every character sector, including when $`|H_2|`$ is large. In counting coordinates one has
```math
         \|K_H-K\|_{\mathrm{op}}\le D^{-c'}m_0c(\mathfrak r)             \tag{BE4}
```
for some $`c'>0`$ in the same range. At fixed $`\mathfrak q,s,k`$ the quaternion mean is independent of the local choices of $`\mathfrak l`$ of that norm, since its Brandt weight depends only on $`(k(k+1))/\mathfrak q`$. The initial choices range uniformly over the vertices of a cube. The final choices are obtained by interchanging a fixed subset of prime factors, an involution of that cube. Its joint matrix on the class labels is symmetric, even if some cube vertices give the same label. Summing over $`s`$ commutes with simultaneous $`H_2`$ translation as above. Thus $`K_H-K`$ is symmetric and its absolute row sums are constant on each $`H_2`$-coset. Each coset has $`|H_2|`$ elements. Its largest absolute row sum is therefore at most $`1/|H_2|`$ times the entrywise absolute sum, which (BE2) bounds by $`D^{-c}\sum_Jc_J`$. Finally $`\sum_Jc_J/(|H_2|m_0c(\mathfrak r))\le\exp(o_B(d))`$ by (CR9). The symmetric row-sum bound proves (BE4). Consequently all inversion-odd singular values of the averaged finite-height count are power-suppressed on the scale of the leading even eigenvalues. The ordered singular values in each character sector obey (BE3) with an additional relative error $`O(D^{-c'})`$, by the singular-value perturbation inequality.

## Overlap with the actual unweighted period

Let $`A=hL\,T^*T`$ be the physical quaternion genus-mean period Gram, with the permitted local binary characters of the dyadic period estimate. Identify its binary probability space with counting coordinates by the scalar isometry. Write $`A_\chi,K_\chi`$ for restriction to one $`H_2`$-character space. In every such space, under the hypotheses of (BE2),
```math
 \frac{\lambda_{\max}(A_\chi^{1/2}(K_H)_\chi A_\chi^{1/2})}
      {\|A_\chi\|\,\|K_\chi\|}=\exp(o_B(d)).                          \tag{BE5}
```
The same estimate holds with $`K`$ in place of $`K_H`$. In particular the geometric count and the physical period have substantial overlap on the degree-exponential scale, even when the binary class group grows.

Indeed let $`u_\chi`$ be the unit character vector supported on $`H_2`$. The term at $`\mathfrak r`$ in (BE1) gives $`K_\chi\succeq m_0c(\mathfrak r)\,u_\chi u_\chi^*`$. The actual unit-index period rows give $`\langle u_\chi,A_\chi u_\chi\rangle\ge Z\exp(-o_B(d))`$ and $`\|A_\chi\|=Z\exp(o_B(d))`$, with $`Z`$ the absolute scale in (1) of the dyadic period estimate. Conjugation of the rank-one lower bound by $`A_\chi^{1/2}`$ yields a top eigenvalue of at least $`m_0c(\mathfrak r)\langle u_\chi,A_\chi u_\chi\rangle`$. The reverse estimate is the product of operator norms, and (BE3) bounds $`\|K_\chi\|/(m_0c(\mathfrak r))`$ subexponentially. Replacing $`K`$ by $`K_H`$ costs at most $`\|A_\chi\|m_0c(\mathfrak r) D^{-c'}`$, negligible on this scale. This detects period energy on binary labels sampled by actual coplanar arcs. The collar criterion requires period energy on records carrying large **disjoint** tubes, for which the quaternion labels and tube weights can be decisive. [Physical period scale and its unit-index lower bound](sharp-period-scale-from-the-dyadic-weil-action.md#a-matching-lower-bound-on-unit-index-rows).

## A cubic binary class group

Take $`F=\mathbb Q(\phi)`$ with $`\phi^2=\phi+1`$ and trace generator $`\lambda+\lambda^{-1}=5+8\phi`$. The expanding root satisfies $`X^4-18X^3+3X^2-18X+1=0`$. The extension has discriminant $`-31775`$ and class group of order three. Here $`C_E`$ also has order three. Indeed $`\mathfrak A\mapsto\mathfrak A/\bar{\mathfrak A}`$ surjects onto the norm-one fractional ideals by their split valuations. Hilbert 90 shows its class-group kernel is generated by invariant ideals. These are products of extended base ideals and ramified primes. The base class group is trivial, and the ramified classes have order dividing two. Also $`|\mathcal S|=1`$, since the base has class number one and every totally positive base unit is a square.

The base prime $`(2)`$ has norm four and splits as $`\mathfrak P\bar{\mathfrak P}`$ with nonprincipal factors. Put $`J=[\mathfrak P/\bar{\mathfrak P}]`$. For the representative $`\mathfrak P/\bar{\mathfrak P}`$ and $`n=\lambda-\lambda^{-1}`$ the primitive ideal is $`\mathfrak l_0\bar{\mathfrak P}^2`$. Its base norm is $`\mathfrak q=\mathfrak r(2)^2`$, where $`\mathfrak r=N_{E/F}\mathfrak l_0`$ has absolute norm $`1271=31\cdot41`$. Formula (CR6) gives $`c(\mathfrak q)=c(\mathfrak r)/136`$. The two terms for $`\mathfrak r`$ and $`\mathfrak q`$ alone give, in the order $`(1,J,J^{-1})`$,
```math
 K\succeq c(\mathfrak r)
 \begin{pmatrix}
 1&0&0\\ 0&1/272&1/272\\ 0&1/272&1/272
 \end{pmatrix}.
```
They already detect both even directions. The full count annihilates $`(0,1,-1)`$. The field, ideal classes, local ratio and the eigenvalues of this lower bound are checked by the [PARI/GP verifier](verify_unit_marked_shells.gp).
