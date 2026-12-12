# The multiplicative energy of nearly lossless affine channels

Fix a nontorsion algebraic unit $`\alpha`$ with minimal polynomial $`P`$, degree $`d`$ and $`H=\ln M(\alpha)`$. Let $`s`$ count its conjugates on the unit circle, with both members of a complex pair counted. At a sufficiently large prime $`p`$ and any root $`P(x)=0\bmod p`$, consider the **unweighted** nonzero frequencies
```math
 A=\left\{h\in\mathbb F_p^\times:
       \prod_{j=0}^{m-1}\cos^2(\pi h x^j/p)\ge e^{-\epsilon}\right\},
 \quad N=|A|,\quad I(c)=|A\cap c^{-1}A|.
```
Take $`m\ge d`$ and $`0<\epsilon\le\epsilon_P`$ for a sufficiently small constant depending only on the fixed source. If $`N\ge1`$, uniformly in the prime, root, length and loss tolerance,
```math
       E_\times(A)=\sum_{c\ne0} I(c)^2
         \asymp_P \frac{N^4}{p}+N^2\ln\!\big(2+\min(N,p/N)\big).        \tag{1}
```
The left side counts ordered quadruples with equal products, or equivalently equal ratios. For each fixed integer $`k>2`$ the corresponding moment is
```math
                   \sum_{c\ne0}I(c)^k
                    \asymp_{P,k} N^{2k}p^{1-k}+N^k.                    \tag{2}
```
In particular the logarithm at the second moment is necessary even when $`N\asymp\sqrt p`$. In the sparse range $`N\to\infty`$, $`N\le\sqrt p`$, (1) gives $`E_\times(A)\asymp_P N^2\ln N`$. For the golden ratio at the ordinary width $`m=\lceil\log_2p\rceil`$ and fixed small loss, one has $`N\asymp_P p^{1-\log_2((1+\sqrt5)/2)}`$, which lies in this range at every sufficiently large reducing prime. The earlier hard-arc dilation estimate treats a denser regime under a two-word norm condition. [Fixed-source transmission count](the-duration-of-nearly-lossless-transmission-in-the-affine-walk.md#energy-and-the-trace-lattice) · [Multiplicative correlations of hard-arc runs](multiplicative-correlations-of-long-runs-in-a-prime-cycle.md)

## Turning transmitted frequencies into points in a balanced box

Write $`K=\mathbb Q(\alpha)`$, $`O=\mathbb Z[\alpha]`$ and $`\mathcal O=\mathcal O_K`$. Work off the fixed index and discriminant, so the marked prime ideal $`\mathfrak p`$ of $`\mathcal O`$ has norm $`p`$, and $`I=O\cap\mathfrak p`$ extends to $`\mathfrak p`$. Use each complex embedding twice in products, and use one complex disk for a conjugate pair in an archimedean box. For an embedding $`\sigma`$ put
```math
 r_\sigma=
 \begin{cases}
  \sqrt\epsilon,&|\sigma\alpha|\lt1,
  \\ \sqrt{\epsilon/m},&|\sigma\alpha|=1,
  \\ \sqrt\epsilon\,|\sigma\alpha|^{-(m-1)},&|\sigma\alpha|>1 .
 \end{cases}
 \qquad
 T^d=p\prod_\sigma r_\sigma
      =p\,\epsilon^{d/2}m^{-s/2}e^{-(m-1)H}.
```
The trace description of transmission identifies every $`h\in A\cup\{0\}`$ with a unique $`\xi_h\in I^\vee`$ whose first $`m`$ traces give its centered phases. These points satisfy $`|\sigma\xi_h|\le C_P r_\sigma`$. Conversely all points of $`I^\vee`$ with $`|\sigma\xi|\le c_P r_\sigma`$ give counted frequencies, injectively. Here $`I^\vee`$ is the trace dual. Indeed, at this tolerance the recurrence on the centered phases has zero integral carries. The squared trace norm on the resulting solution space is comparable to the sum of the squared embedding coordinates with weights $`\epsilon/r_\sigma^2`$. The fixed-source count gives $`N+1\asymp_P 1+T^d`$. Existence of a nonzero channel also implies $`T^d\gg_P1`$, hence $`T^d\asymp_P N`$ when $`N\ge1`$. [Trace norm, packing and the empty case](the-duration-of-nearly-lossless-transmission-in-the-affine-walk.md#energy-and-the-trace-lattice)

There is $`a\in\mathfrak p\setminus\{0\}`$ such that $`|\sigma a|\asymp_P T/r_\sigma`$ simultaneously. The symmetric box with radii $`C_P T/r_\sigma`$ has volume a large constant times $`p`$, so Minkowski's theorem on the ideal lattice gives the upper bounds. The nonzero integer norm of $`a`$ is divisible by $`p`$. Multiplying all the upper bounds therefore gives each matching lower bound. The integral ideal $`J=(a)/\mathfrak p`$ belongs to a fixed finite list because its norm is bounded. Take a fixed integer $`D_0`$ with $`D_0\mathcal O\subset O`$. Since $`O^\vee=P'(\alpha)^{-1}O`$,
```math
           D_0 J\ \subseteq\ aP'(\alpha)I^\vee\ \subseteq\ J .
```
Indeed $`P'(\alpha)I^\vee=(O:I)`$, by testing the traces against the ideal $`I`$, and $`D_0\mathfrak p^{-1}\subseteq(O:I)\subseteq\mathfrak p^{-1}`$. Multiplication by $`aP'(\alpha)`$ followed by reduction modulo $`\mathfrak p`$ annihilates $`O^\vee`$. It gives a nonzero homomorphism from $`I^\vee/O^\vee`$ onto $`\mathbb F_p`$, since $`D_0J`$ is prime to $`\mathfrak p`$ at all sufficiently large primes. The residue of $`aP'(\alpha)\xi_h`$ is consequently a common nonzero scalar times $`h`$.

Put $`B(t)=\{u\in K_\mathbb R:\max_\sigma|\sigma u|\le t\}`$. After this common scaling the channel lifts lie in $`J\cap B(C_P T)`$ and contain $`D_0J\cap B(c_P T)`$. The smaller box reduces injectively, including at zero. Multiplication of all frequencies by one scalar preserves every $`I(c)`$.

## Two lattice scales at each dilation

For $`c\in\mathbb F_p^\times`$ form the $`\mathcal O`$-module
```math
              L_c=\{(u,v)\in J^2:v\equiv cu\bmod\mathfrak p\}.
```
Its real covolume is comparable to $`p`$ since $`[J^2:L_c]=p`$ and the possible $`J`$ form a fixed finite list. In the norm $`\max(\|u\|_\infty,\|v\|_\infty)`$ let $`\lambda_1,\lambda_2`$ be the least radii containing respectively one and two vectors independent **over $`K`$**. Write $`D(c)=\lambda_1^d`$. The first $`d`$ real successive minima are comparable to $`\lambda_1`$ and the last $`d`$ to $`\lambda_2`$, with constants depending only on $`K`$. In fact multiplying each field-independent vector by an integral basis gives $`d`$ real-independent vectors per generator with bounded norm inflation. Any $`d+1`$ real-independent vectors span at least two field directions. Minkowski's second theorem now gives $`\lambda_1^d\lambda_2^d\asymp_P p`$ and $`1\ll_P D(c)\ll_P\sqrt p`$.

In fixed dimension the centered count in a norm ball of radius $`t`$ is comparable to $`\prod_i(1+t/\mu_i)`$ for the real successive minima $`\mu_i`$. For the lower bound use bounded integral combinations of independent vectors attaining those minima. For the upper bound choose a lattice basis adapted to the flag of successive minima and reduce its coordinates modulo the least powers of two strictly larger than $`2t/\mu_i`$ (use one if this ratio is below one). Two points in a common class would have a nonzero difference of norm at most $`2t`$. At its last nonzero coordinate, dividing by the modulus at that coordinate gives a lattice vector outside the preceding subspace and shorter than its minimum. This proves the count.

Applying it at $`C_P T`$ to $`L_c`$, and at $`c_P T`$ to $`D_0L_c`$, gives the individual overlap formula
```math
               1+I(c)\asymp_P 1+\frac{N}{D(c)}+\frac{N^2}{p}.            \tag{3}
```
The small-box pairs reduce injectively to joint starts; in the larger box each actual joint start has a pair of lifts. Also, whenever $`I(c)>0`$, one such nonzero pair gives $`D(c)\ll_P N`$. This restriction matters when $`N`$ is below the square root of the field size.

## Counting the short slopes

For constants $`R_0,c_0>0`$ depending only on the source one has
```math
    \#\{c:D(c)\le R\}\asymp_P R^2
                 \qquad (R_0\le R\le c_0\sqrt p).                      \tag{4}
```
The upper bound holds throughout $`R\ge1`$: there are $`O_P(R^2)`$ pairs in $`J^2\cap B(R^{1/d})^2`$ by lattice counting. For $`R\le c_0\sqrt p`$ a nonzero such pair on $`L_c`$ has nonzero first residue, since both entries would otherwise belong to $`\mathfrak p`$ and a nonzero entry would have absolute norm at least $`p`$. Above $`c_0\sqrt p`$ the trivial bound $`p`$ suffices.

For the lower bound take primitive ordered pairs $`u,v\in\mathcal O`$, meaning $`(u,v)=\mathcal O`$, with both coordinates satisfying $`t/2\le|\sigma u|,|\sigma v|\le t`$ at every embedding. There are $`\gg_P t^{2d}`$ such pairs for large $`t`$. Indeed the archimedean region has positive volume. Excluding pairs lying simultaneously in each of finitely many prime ideals gives the local density $`\prod_\mathfrak l(1-(N\mathfrak l)^{-2})`$ over that finite list by ordinary lattice counting and the Chinese remainder theorem. This product has a uniform positive lower bound. For each remaining prime ideal dividing both entries one has $`N\mathfrak l\le t^d`$. The number of such pairs is $`O_P(t^{2d}/(N\mathfrak l)^2)`$, since distinct elements of $`\mathfrak l`$ have sup distance at least $`(N\mathfrak l)^{1/d}`$. The tail of $`\sum_\mathfrak l (N\mathfrak l)^{-2}`$ tends to zero. A sufficiently large fixed finite list therefore proves the claim. Pairs with the same native slope differ by a common unit by primitivity. The annular restrictions bound all its embeddings by two, leaving only $`O_P(1)`$ choices.

Multiply both entries by one fixed nonzero member of $`J`$ chosen from the finite list of ideals. Distinct native slopes remain distinct modulo $`\mathfrak p`$ if $`2^d t^{2d}<p`$: a nonzero cross determinant divisible by $`\mathfrak p`$ would have norm at least $`p`$. Denominators are invertible there. Choosing $`t`$ a sufficiently small constant times $`R^{1/d}`$ proves (4).

## The logarithm at the critical moment

Write $`U=\min(N,p/N)`$. For $`D(c)\gg_P U`$, (3) and the support restriction give either zero intersection (when $`U=N`$) or $`I(c)\ll_P N^2/p`$ (when $`U=p/N`$). In the remaining dyadic ranges $`D(c)\asymp R\ll_P U`$, (3) gives $`I(c)\ll_P N/R`$ up to constants, and there are $`O_P(R^2)`$ such dilations by (4) and its upper bound. Thus each range contributes $`O_P(N^2)`$ to the second moment. For $`k>2`$ the corresponding upper bounds $`O_{P,k}(N^k R^{2-k})`$ form a summable geometric series. These bounds give the upper sides of (1) and (2).

Cauchy–Schwarz, or the power-mean inequality, applied to $`\sum_{c\ne0}I(c)=N^2`$ supplies the uniform-density contribution $`N^{2k}/(p-1)^{k-1}`$. The identity dilation supplies $`N^k`$. To get the extra logarithm in (1), divide the range $`R_0\ll_P R\le c'_P U`$ into geometric bands $`(R/L,R]`$, taking a sufficiently large fixed $`L`$. The lower and upper bounds in (4) give $`\gg_P R^2`$ distinct scalars in each band. By (3) their nonzero intersections have size at least $`c_P N/R`$ after choosing $`c'_P`$ small enough to absorb the zero point. Each band contributes $`\gg_P N^2`$, so their sum gives the required logarithm whenever $`U`$ grows. The identity dilation covers bounded $`U`$. This proves both moment estimates.

For fixed small $`\epsilon`$, the two terms of (1) have comparable size at $`2mH=\ln p+d\ln\epsilon-(s+1)\ln\ln p+O_P(1)`$, as follows by substituting the trace volume into $`N^2/p\asymp\ln p`$. The extra inverse power of $`\ln p`$ in this crossover comes from counting the native slopes in (4).

## When two independent draws give a uniform product

For $`N\ge\sqrt p`$ the discrepancy after two draws satisfies
```math
 \sum_{c\ne0}\left(I(c)-\frac{N^2}{p-1}\right)^2
 \ll_P N^2\ln(2+p/N)
       +\frac{N^4}{p}\left(\frac{\sqrt p}{N}\right)^{2/d}.             \tag{5}
```
When $`p/N\to\infty`$, the short slopes give a matching lower bound of order $`N^2\ln(2+p/N)`$ for the first term. Consequently, along any sequence of the specified reductions with $`p\to\infty`$ and $`N\ge1`$, the ratio of two independent uniform draws from $`A`$ converges to uniform in relative squared $`L^2`$ distance if and only if
```math
                         \frac{N^2}{p\ln p}\longrightarrow\infty.       \tag{6}
```
The same statement holds for their product. Indeed the products and ratios have the same collision probability, namely $`E_\times(A)/N^4`$. Their squared distances from uniform, measured relative to uniform probability on the multiplicative group, both equal $`(p-1)E_\times(A)/N^4-1`$.

To prove (5), retain the exact lattice $`J'=aP'(\alpha)I^\vee`$ of lifts. It belongs to a fixed finite list since $`D_0J\subseteq J'\subseteq J`$. The actual central sublevel set in the balanced coordinates is a symmetric convex body $`C`$ between $`B(c_PT)`$ and $`B(C_PT)`$. Indeed the real function $`-\ln\cos^2(\pi y)`$ is convex on the centered interval $`|y|<1/2`$, the observed phases are linear functions there, and the trace norm bounds give the two radii. Its lattice points correspond bijectively to $`A\cup\{0\}`$ after common scaling. A lattice with a fundamental cell of radius $`b`$ counts this body to relative error $`O_P(b/T)`$ when $`b/T`$ is bounded: union the cells around its points and compare to the dilates of $`C`$ by factors $`1\pm O_P(b/T)`$, using the inner ball. In particular
```math
       \frac{\mathop{\mathrm{vol}}(C)}{\det J'}
                         =(N+1)(1+O_P(1/T))
```
for large $`T`$. Here and below the cell can be taken to be a Voronoi cell.

The exact sublattice of pairs in $`(J')^2`$ reducing to slope $`c`$ has covolume $`p(\det J')^2`$. It contains $`D_0 L_c`$, so its covering radius is $`O_P(\lambda_2)`$, by using the parallelepiped of independent lattice vectors at that scale. In $`C\times C`$ its lattice count is exactly $`I(c)+1`$. Hence for $`D(c)\gg_P p/N`$ its difference from $`N^2/(p-1)`$ after removing zero is
```math
       \left|I(c)-\frac{N^2}{p-1}\right|
       \ll_P \frac{N^2}{p}\left(\frac{p}{ND(c)}\right)^{1/d}.
```
This absorbs both the one-point adjustment and the relative $`O_P(1/T)`$ error, since $`N\ge\sqrt p`$ and $`D(c)\ll_P\sqrt p`$. Squaring and summing over $`D(c)\asymp R`$ uses at most $`O_P(R^2)`$ scalars. The dyadic sum of $`R^{2-2/d}`$ is bounded by a constant times $`p^{1-1/d}`$, since a nontorsion algebraic unit has $`d\ge2`$. For $`D(c)\ll_P p/N`$ the earlier small-slope upper estimate, now also bounding the mean by $`O_P(N/D(c))`$, gives the first term in (5). Conversely each short-slope band below a small constant times $`p/N`$ with $`p/N\to\infty`$ contains $`\gg_P R^2`$ intersections of size $`\gg_P N/R`$ exceeding twice the mean. This proves the asserted lower bound. If the ratio in (6) stays bounded on a subsequence with $`N\ge\sqrt p`$, then $`\ln(p/N)\gg\ln p`$ there. In the remaining range $`N<\sqrt p`$, (1) when $`N`$ grows, and the identity dilation when $`N`$ stays bounded, rule out convergence. This proves (6).

## Character sums on every translate

Fix $`0<\theta<3/4`$. There is $`\eta=\eta(P,\theta)>0`$ such that whenever $`N\ge p^{1/4+\theta}`$,
```math
      \max_{t\in\mathbb F_p}
      \max_{\chi\ \mathrm{nonprincipal}}
           \left|\sum_{h\in A}\chi(t+h)\right|
                            \ll_{P,\theta} Np^{-\eta}.                  \tag{7}
```
Here $`\chi`$ ranges over multiplicative characters extended by zero at the origin. In particular (7) applies at the original logarithmic width to every sufficiently large golden-ratio reduction.

Write $`A_t=(A+t)\setminus\{0\}`$. For each dilation the lifted overlap is bounded by the points of one translate of $`L_c`$ in a product box of radii $`C_PT`$. Subtracting a single representative bounds this by the centered count in a box of double radius, hence by the right side of (3). If $`N\le\sqrt p`$ and $`D(c)\gg_P N`$, the overlap is $`O_P(1)`$. The second moment of this part costs $`O_P(N^2)`$ since the first moment is at most $`N^2`$. The earlier dyadic estimates therefore give, uniformly in $`t`$,
```math
                E_\times(A_t)\ll_P N^4/p+N^2\ln p .
```

Choose an integer $`r>4d/\theta`$, put $`u=\theta/(8d)`$ and $`K_0=\lfloor p^{1/(2r)}\rfloor`$. Let $`B_0`$ be the nonzero transmission set at the same mark and width with loss tolerance $`\epsilon p^{-2u}/K_0^2`$. Then $`M=|B_0|\asymp_P Np^{-du}K_0^{-d}\gg_{P,\theta}p^{1/4+\theta/2}`$ by the trace-volume bound. The smaller set uses the same balancing element $`a`$, since $`T/r_\sigma`$ is unchanged. Each of the translates $`jv`$, $`1\le j\le K_0`$, $`v\in B_0`$, thus has a balanced lift of norm $`O_P(Tp^{-u})`$. Translating the true convex body by that lift changes only the lattice points in a boundary strip of relative thickness $`O_P(p^{-u})`$. The unit-sized fundamental cells of $`J'`$ give
```math
                |(A+jv)\mathbin{\triangle}A|
                         \ll_P N(p^{-u}+1/T)+2 .
```
This bound also holds around any translate of $`A`$; removing zero before summation costs at most two additional points.

Average the translated character sum over $`j`$ and $`v`$. For the resulting ratios of nonzero numerators $`t+h`$ to $`v`$, Cauchy–Schwarz bounds their second counting moment by $`\sqrt{E_\times(A_t)E_\times(B_0)}`$. Hölder and the complete $`2r`$-th moment estimate for $`\sum_{j=1}^{K_0}\chi(z+j)`$ bound the normalized averaged sum by
```math
     O_r\!\left(
       \frac{\sqrt p\,\sqrt{E_\times(A_t)E_\times(B_0)}}{(NM)^2}
          \right)^{1/(2r)} .
```
Indeed the complete moment is $`O_r(\sqrt p\,K_0^{2r}+pK_0^r)`$ by the character sum bound of Weil, and the second term is comparable to the first at the chosen length. The omitted zero numerator contributes at most $`1/N`$. [Alsetri and Shao, Lemma 2.4](https://arxiv.org/pdf/2509.07765#page=4)

The quantity inside the power is
```math
    \ll_P\sqrt p
         \left(p^{-1/2}+\frac{\sqrt{\ln p}}{N}\right)
         \left(p^{-1/2}+\frac{\sqrt{\ln p}}{M}\right).
```
Both cardinalities exceed $`p^{1/4+\theta/2}`$ up to a fixed factor, so this expression saves a fixed power of $`p`$. The translation error also saves a fixed power because $`T^d\asymp_P N`$. This proves (7).
