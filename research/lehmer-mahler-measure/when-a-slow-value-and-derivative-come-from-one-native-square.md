# When a slow value and derivative come from one native square

Let $`n=\lceil\log_2p\rceil`$ and let $`x\in\mathbb F_p^\times`$ have order greater than $`\sqrt p`$. Observing the value and derivative of a random binary polynomial at $`x`$ is evaluation at $`y=x+\varepsilon`$ in $`\mathbb F_p[\varepsilon]/(\varepsilon^2)`$. For independent fair bits put $`W(T)=\sum_{j<n}(B_j-B'_j)T^j`$, $`u=\Pr(W(y)=0)`$, $`E=-\ln u`$ and $`h=E/n`$. On any mask $`J\subseteq\{0,\ldots,n-1\}`$ use only its sites and write $`u_y(J)`$ for the corresponding collision probability. For a monic integral polynomial $`A`$, let $`u_A(J)`$ be the probability that the masked signed difference is divisible by $`A`$ in $`\mathbb Z[T]`$.

At every sufficiently large prime, for $`h`$ less than a small absolute constant, there is a monic polynomial $`D`$ with unit constant term such that

```math
 D(x)=D'(x)=0\pmod p,\qquad
 d=\deg D\ll\frac{E}{\ln(2+n/E)},\qquad \ln M(D)\ll h.                \tag{1}
```

Every irreducible factor of $`D`$ vanishing at $`x`$ is a nontorsion unit polynomial. At least one such factor occurs. Choose a divisor $`A`$ by the following rule.

- If some marked factor occurs at least twice in $`D`$, take $`A=P^2`$ for one such factor.
- Otherwise, if two distinct factors $`P,Q`$ vanish at $`x`$, take $`A=PQ`$.
- In the remaining case there is a unique marked factor $`P`$, it occurs once, and $`P'(x)=0\bmod p`$. Take $`A=P`$.

In each case $`A(y)=0`$, and the same divisor works on every mask with absolute positive constants in the following bound.

```math
 0\le\ln\frac{u_y(J)}{u_A(J)}\le C\min(|J|,E)\exp[-c\exp(c'/h)].                         \tag{2}
```

In the second and third cases $`x`$ is a repeated root of the reduction of the squarefree part of $`D`$. Such roots admit the dyadic count below. In the third case every ordinary native relation at $`P`$ already gives a modular value-and-derivative relation. For example, $`T^3-T^2-1`$ and its derivative both vanish at $`11\bmod31`$, of order $`30`$. [A signed example at the original width](a-phase-at-the-origin-detects-nontrivial-double-roots.md)

## Why the whole low-dimensional relation space satisfies both tests

Write $`L=\ln p`$, $`w=(\ln2)L/(8E)`$, $`b=\lfloor2L/w\rfloor`$. For $`t\ge n`$ let $`\Lambda_t\subset\mathbb Z^t`$ be the relation lattice at $`y`$. Evaluation is surjective since $`1,y`$ span the two-dimensional target, hence $`\det\Lambda_t=p^2`$. Among primitive sublattices $`M_t`$ of $`\Lambda_t`$ minimize $`\ln\det M_t-w\,\mathrm{rank}(M_t)`$, choosing largest rank among minimizers. Put $`V_t=\mathrm{span}_{\mathbb R}M_t`$ and let $`\Gamma_t`$ be the orthogonal projection of $`\Lambda_t`$ off $`V_t`$. Every rank-$`j`$ lattice quotient of $`M_t`$ by a primitive kernel has determinant at most $`e^{wj}`$, by comparison with the kernel. Every nonzero rank-$`j`$ sublattice of $`\Gamma_t`$ has determinant greater than $`e^{wj}`$, by comparison with its saturated inverse image. As $`\det M_t\ge1`$, the codimension of $`V_t`$ is at most $`b`$. [Slope filtration and the cubical enlargement estimate](binary-growth-from-the-order-or-a-moving-rational-return.md#lifting-with-the-observed-atom)

We claim $`V_t\cap\mathbb Z^t=M_t`$ at every $`n\le t\le n+b+1`$. The quotient determinant bound says that every sublattice of $`(e^{-w}M_t)^*`$, within its own real span, has determinant at least one. The Euclidean covering theorem gives covering radius at most $`C_0 e^w\sqrt{\mathrm{rank}(M_t)}`$ for $`M_t`$. If $`V_t\cap\mathbb Z^t`$ had a nonzero image at $`y`$, that additive image would have at least $`p`$ elements, even if it were contained in the derivative coordinate. Subtracting nearest elements of $`M_t`$ gives integral representatives of $`p`$ different outputs with one-norm at most $`R=C_0e^w t`$. [Letwin, Reis and Rothvoss, Theorem 1.2](https://arxiv.org/pdf/2610.29238#page=4)

Translate any one output fiber of the uniform digit cube $`\{0,\dots,2^j-1\}^t`$ by these representatives. All translates are disjoint. Their unit cubes lie inside a cube of side $`2^j`$ enlarged by the one-norm ball of radius $`R`$. The relative enlarged volume is at most $`\exp(2\sqrt{2tR/2^j})`$, by summing the volumes of its outer coordinate simplices. The largest wide-digit atom is therefore at most $`p^{-1}\exp(2t\sqrt{2C_0e^w/2^j})`$. Choose the least power of two $`2^j\ge C_1e^w`$ with $`C_1`$ large, so this bound is at most $`p^{-3/4}`$. Here $`t\le2n`$ by the smallness of $`h`$. On the other hand every binary window of at most $`n`$ sites has largest atom at least $`u`$, by conditioning on the remaining bits. Two independent consecutive windows of length at most $`n`$ give a $`t`$-site atom at least $`e^{-2E}`$. Superimposing $`j`$ independent binary digit planes gives a wide-digit atom at least $`e^{-2jE}\ge p^{-1/2}`$, since $`j\le2w/\ln2`$ for sufficiently small $`h`$. The contradiction proves the claim, as $`M_t=\Lambda_t\cap V_t`$ by primitivity.

Padding at either end embeds $`V_t`$ in $`V_{t+1}`$. Otherwise the image under the padding and the next orthogonal projection would have positive rank $`j`$ and determinant greater than $`e^{wj}`$, contradicting the quotient bound for $`M_t`$ and contraction of volume. Each $`V_t`$ has positive dimension and positive codimension in this range. Full dimension would contradict the claim because the ambient evaluation has a nonzero image. The span of $`V_t`$ and $`T V_t`$ gains at least one dimension, by the highest degree. Thus the positive codimensions cannot increase and at some consecutive widths they agree. There $`V_t+TV_t`$ has dimension exactly $`\dim V_t+1`$. By the polynomial equality case in the slope filtration, the rational points of $`V_t`$ are $`D_1\mathbb Q[T]_{<\dim V_t}`$ for a primitive integral polynomial $`D_1`$ of degree at most $`b`$. In particular $`D_1(y)=0`$ by the claim.

Consider words supported on a mask of size $`s`$. Within one modular fiber their projections off $`V_t`$ lie in a translate of a sublattice of $`\Gamma_t`$ of rank at most $`s`$, inside a ball of radius $`\sqrt{s}/2`$ after translation. Indeed all differences lie in the span of the projected mask coordinates. Every rank-$`j`$ sublattice has determinant greater than $`e^{wj}`$. The translated Gaussian bound for such lattices gives at most $`\exp[C s(1+w)e^{-2w}]`$ points in the ball. It follows by bounding its indicator by a Gaussian of scale squared $`e^{2w}/[4\mathrm e(1+w)]`$ and using the stable-lattice Gaussian mass bound. Equal projections give equal residues modulo $`D_1`$. For the full mask the largest modular fiber contains at least $`2^n e^{-E}`$ words, exceeding this number of projections. Hence $`D_1`$ divides a nonzero signed difference. Remove a monomial and normalize the sign to get a monic $`D`$ with constant coefficient $`\pm1`$. Since $`y`$ is a unit, $`D(y)=0`$. Its degree is positive because $`1`$ does not vanish. [Translated Gaussian estimate](binary-growth-from-the-order-or-a-moving-rational-return.md#lifting-with-the-observed-atom)

A marked cyclotomic polynomial $`\Phi_m`$ would have $`\mathrm{ord}_p(x)\mid m`$ and $`\varphi(m)\ge\sqrt{m/2}\gg p^{1/4}`$, contradicting $`\deg D\le b<n`$. Factoring $`D`$ and applying the product rule now gives the three cases above. The native partition modulo any selected $`A`$ refines the modular partition since $`A(y)=0`$. In each modular fiber there are at most as many native values as projections. Cauchy–Schwarz on those masses first bounds the log ratio by $`C|J|(1+w)e^{-2w}`$. For the stronger (2), let $`Z`$ be the projected signed difference. A modular return gives $`Z\in\Gamma_t`$, while $`Z=0`$ implies a native return at $`A`$. The projected-atom estimate gives $`\Pr(Z=v)\le\Pr(Z=0)e^{-\|v\|^2/2}`$. It applies to differences of two independent words with the same arbitrary sitewise Bernoulli biases. Exponential tilting at $`v`$ gives a factor at most $`\exp(\sum_{i\in J}\langle v,\Pi e_i\rangle^2/2)\le e^{\|v\|^2/2}`$ before the inverse tilt, where $`\Pi`$ is the orthogonal projection. Sum the resulting Gaussian over the lattice in the projected mask span. Its rank is at most $`\min(b,|J|)`$ and its mass at scale squared $`2\pi`$ is at most $`(1-\exp[-e^{2w}/(4\pi\mathrm e)])^{-\min(b,|J|)}`$. Since $`b\ll E`$, this proves (2) even for biased words, with the source selected using the original fair law. Both comparisons also hold for $`A=D`$. [Projected-atom inequality and its Gaussian sum, (3)–(4)](when-a-modular-binary-collision-is-already-an-algebraic-collision.md#bounding-each-projected-atom-relative-to-the-zero-atom)

In particular the native peak exponent at $`D`$ is at most $`E+Cn(1+w)e^{-2w}`$. The reflected Gaussian bound at parameter $`1/2`$ gives a peak exponent at least $`n\ln(D_{1/2}/D_{e^{-H}/2})`$, where $`D_s=\sum_{j\in\mathbb Z} e^{-j^2/(2s^2)}`$ and $`H=\ln M(D)`$. Every integral relation is $`D`$ times an integral cofactor. Reflecting the inside roots and applying Parseval preserves the coefficient norm and gives the first cofactor pivot spacing $`M(D)`$ at every possible initial position, also for repeated factors. The theta ratio is strictly increasing in $`H`$, with positive derivative at zero, so $`H\ll h`$. Next split the window into $`k=\lfloor n/d\rfloor`$ disjoint consecutive power bases. Each is a basis of $`\mathbb Z[T]/D`$ since $`T`$ acts invertibly. Fourier inversion and Hölder bound the peak by $`(\int_0^1|\cos\pi v|^k\,dv)^d\le(C_2/\sqrt{k})^d`$. Since already $`d\le b\ll E`$, this gives the degree bound in (1). [Reflected Gaussian and power-basis estimates](what-one-slow-binary-endpoint-costs-on-every-subset-of-its-sites.md#a-finite-bound-retaining-the-rank-in-each-arithmetic-progression)

## A sharp height bound at the observed prime

In the square case of (2) put $`H_P=\ln M(P)`$, $`d_P=\deg P`$. The finite collision bound for $`P^2`$, with stride parameter nearest $`1/(4H_P)`$, gives

```math
 2H_P+c\min(d_P/n,H_P)\ln(1/H_P)
             \le h+Ch e^{-\pi^2/(2\mathrm e h)}.                                        \tag{3}
```

Indeed, its leading term per site is at least $`2H_P-O(H_Pe^{-\pi^2/(4\mathrm e H_P)})`$. Its remaining term is at least $`c\min(d_P/n,H_P)\ln(1/H_P)`$. The full-mask comparison (2) costs $`O(e^{-c\exp(c'/h)})`$ per site. Starting with $`H_P\ll h`$, these estimates first give $`2H_P\le h+O(e^{-c_3/h})`$. Substitution into the theta error bounds it by $`O(h e^{-\pi^2/(2\mathrm e h)})`$, proving (3). For each fixed sufficiently small $`H_P`$, every sufficiently large prime marking $`P(x)=0`$ preserves the native jet partition by the norm estimate below. The limiting native collision rate per site lies between $`2H_P-O(H_Pe^{-\pi^2/(4\mathrm e H_P)})`$ and $`2H_P`$. [Finite squared-factor estimate, (5)–(6)](when-one-uninterrupted-return-detects-a-double-root.md#the-leading-rate-at-small-measure)

The complete original partition is exact at **every** sufficiently large prime satisfying

```math
                      E\le c\,\frac{(\ln p)\ln\ln n}{\ln n}.            \tag{4}
```

Write $`S`$ for the monic squarefree part of $`D`$. The discriminant bound $`\ln|\mathrm{disc}(S)|\le d\ln d+2d H`$ follows from the Vandermonde determinant. Under (4), inequality (1) gives $`d\le Cc(\ln p)/\ln n`$. On choosing $`c`$ small, $`|\mathrm{disc}(S)|<p`$ and $`2d\ln n+nH<\ln p`$. Thus $`S`$ is separable modulo $`p`$, and a unique factor $`P`$ is marked at $`x`$, necessarily with multiplicity at least two in $`D`$. For any signed difference $`V`$ of length at most $`n`$, the absolute norms of its nonzero value and derivative at a root of $`P`$ are at most $`n^{2d_P}e^{nH_P}<p`$. Vanishing of either coordinate modulo the given mark therefore forces its native vanishing. Conversely $`P^2\mid V`$ implies both modular vanishings. This proves equality on every mask, for every pair of words. For a fixed $`P`$ the same norm proof only requires $`2d_P\ln n+nH_P<\ln p`$, independently of (4). [Norm comparisons for the original jet](when-one-uninterrupted-return-detects-a-double-root.md#what-a-reduction-preserves)

## Counting the failures of the square case

Set $`N=\lceil\log_2 X\rceil`$. For every $`1\le s\le cN`$, the number of pairs $`(p,x)`$ with $`X<p\le2X`$, $`x\in\mathbb F_p^\times`$ of order greater than $`\sqrt p`$, and $`E\le s`$ for which the square case is not supplied by the construction is at most

```math
             \exp\!\left[C\left(1+
                  \frac{s^2}{N\ln(2+N/s)}\right)\right].               \tag{5}
```

The exceptional tests are explicit. Form the list of all normalized monic unit polynomials admitted by (1), at the at most two widths of the dyad. For each $`D`$ with a nontorsion factor take its squarefree part $`S`$. Only roots of $`\gcd(\bar S,\bar S')`$ need be discarded. This also allows (3) to be used simultaneously for every remaining mark with $`E\le s`$.

To count the list put $`d_*=\lfloor C_3s/\ln(2+N/s)\rfloor`$ and $`H_*=C_3s/N`$, enlarging the absolute constant to cover (1). If any contributing polynomial occurs, the degree and measure bound for a nontorsion irreducible factor gives $`H_*\gg1/\sqrt{d_*}`$. This weak consequence follows from Dobrowolski's bound, with bounded degrees covered by finiteness. Dubickas and Konyagin count all normalized integral degree-$`j`$ polynomials of the stated measure by $`\exp[O(jH_*+\sqrt j)]`$, including reducible polynomials. Therefore the number of candidate polynomials is $`\exp[O(1+d_*H_*)]`$, after absorbing the sum over degrees. [Dobrowolski's lower bound](https://doi.org/10.4064/aa-34-4-391-401) · [Dubickas and Konyagin, inequality (5)](https://matwbn.icm.edu.pl/ksiazki/aa/aa86/aa8643.pdf#page=4)

For a fixed candidate, each distinct multiple root of $`\bar S`$ contributes at least one to $`v_p(\mathrm{disc}(S))`$. The Sylvester matrix for $`S,S'`$ loses rank modulo $`p`$ by the degree of their gcd. Summing over the dyad costs at most $`\ln|\mathrm{disc}(S)|/\ln X\le d_*[\ln(2d_*)+2H_*]/\ln X`$ pairs. Absorb this polynomial factor into the list bound, proving (5). It is a bound on prime-mark pairs for a height and degree catalogue, independent of the number of original words. [Counting repeated residue roots by the discriminant](what-a-double-root-in-the-original-prime-cycle-says-about-binary-growth.md#native-double-factors-and-accidental-double-roots)
