# Why signed trinomials attain the Mahler rate for binary sums

Let $`F(T)=c_0+c_aT^a+c_LT^L`$, where $`0<a<L`$ and the three coefficients are signs. For a monic polynomial $`P`$ write $`Y_m(P)`$ for the number of distinct residues of $`\sum_{i=0}^{m-1}b_iT^i`$ modulo $`P`$ with $`b_i\in\{0,1\}`$. Concatenation gives $`s(P)=\lim_m m^{-1}\ln Y_m(P)=\inf_m m^{-1}\ln Y_m(P)`$. For **every monic irreducible nontorsion factor** of $`F`$,
```math
                  s(P)=\ln M(P),\qquad Y_m(P)\ge M(P)^m
                  \quad(m\ge1).                                         \tag{1}
```
Here $`M(P)`$ is the Mahler measure. The earlier bound for a signed relation of weight $`w`$ already gives $`|(w-2)S_m(\alpha)|\ge M(P)^m`$ by rounding in a negacyclic quotient, up to a bounded number of translates. For $`w=3`$ this proves the lower bound in (1). The cyclic construction below gives a single binary representative of every coset at each dyadic period. [Earlier signed-relation bound](compressing-the-shortest-binary-return-in-a-prime-cycle.md#the-shortest-return-provides-the-full-polynomial-test)

The bound holds at the original degree, at every fixed multiple of the degree, and for all conjugate ranks. In particular no such factor passes the strict support cutoff $`s(P)<\ln\theta`$, where $`\theta=1.324717957\ldots`$ is the real root of $`T^3-T-1`$. That polynomial attains equality. A nontorsion factor is nonreciprocal: simultaneous vanishing at $`z,z^{-1}`$ makes the three signed powers and their inverses each sum to zero, forcing their pairwise ratios to be cube roots of unity. Smyth's lower bound now applies. [Smyth's theorem](https://doi.org/10.1112/blms/3.2.169)

## A binary representative of every periodic residue

For every power of two $`N>L`$ the binary words of length $`N`$ surject onto the finite additive group
```math
                    \mathbb Z[T]/(T^N-1,F).                             \tag{2}
```
In coefficient coordinates modulo $`T^N-1`$ let $`S`$ denote the cyclic shift, and put $`C=F(S)`$. The matrix is invertible over the reals. In fact the three signed powers of a unit-circle root of $`F`$ form a rotated equilateral triangle, so the ratio of two of them is a primitive cube root of unity. This cannot occur at an $`N`$th root for this $`N`$.

Given any integral column $`y`$ solve $`Cw=y-\tfrac12\mathbf1`$ over the reals. Round $`w`$ coordinatewise to a nearest integer column $`v`$. Each entry of $`C(w-v)`$ is a sum of three numbers of absolute value at most $`1/2`$. Attaining either extreme $`\pm3/2`$ requires three ties and three errors of the same sign after the coefficient signs are applied. When the coefficients have mixed signs, round every tie in the same direction. When the signs are all equal, choose opposite tie directions at sites $`i,i+a`$ around the cycle. This is consistent since $`a`$ has even additive order modulo $`N`$. Either convention rules out both extremes in every row. Thus $`y-Cv`$ is an integer vector with every coordinate strictly between $`-1`$ and $`2`$, giving (2).

For a root $`\alpha`$ of $`P`$, (2) surjects onto $`\mathbb Z[\alpha]/(\alpha^N-1)`$. The latter has order $`\prod_{P(z)=0}|z^N-1|`$ by the determinant of multiplication. All unit-circle roots of $`F`$ are roots of unity by the triangle argument, so none is a root of $`P`$. The logarithm of this product divided by $`N`$ tends to $`\ln M(P)`$. For the upper bound, in each embedding the first $`m`$ binary sums have magnitude $`O_P(\max(1,|z|)^m)`$. Counting points of the fixed power-basis lattice in this box gives $`Y_m(P)\ll_P M(P)^m`$. This proves (1). For a monic irreducible unit polynomial with unit-circle conjugates the same argument has an additional polynomial factor in $`m`$, and still gives $`s(P)\le\ln M(P)`$.

## The original width in a prime field

Let $`p`$ be an odd prime, $`x\in\mathbb F_p^\times`$ a root of $`F`$, and $`S_n(x)`$ the binary sums of $`1,x,\ldots,x^{n-1}`$. Write $`g=\gcd(a,L)`$. Then
```math
 \mathop{\mathrm{ord}}_p(x)>6g,\qquad 3^{(n-1)/2}n^{L/2}\lt p
 \quad\Longrightarrow\quad |S_n(x)|=Y_n(P)\ge M(P)^n\ge\theta^n.        \tag{3}
```
Here $`P`$ is the unique noncyclotomic factor of $`F`$, taken monic. Ljunggren's trinomial factorization theorem gives uniqueness. Every cyclotomic factor divides $`T^{6g}-1`$ since the two nonconstant powers at a unit-circle zero are sixth roots of unity. Thus the order condition gives $`P(x)=0`$. For a nonzero difference $`W`$ of binary words, write $`G=\gcd(F,W)`$ monic. A full-rank minor of the Sylvester matrix has magnitude at most $`3^{\deg W/2}n^{L/2}`$ by Hadamard, using the norms of its two types of rows. Its survival modulo $`p`$ fixes the gcd degree there. Consequently a common modular root of $`F,W`$ satisfies $`G(x)=0`$, forcing $`P\mid W`$. All binary equalities thus coincide with their native equalities. For $`n=\lceil\log_2p\rceil`$ the sufficient span in (3) includes $`L\le(2-\log_2 3-\epsilon)\ln p/\ln\ln p`$ for fixed $`\epsilon>0`$ and large $`p`$. [Ljunggren, Theorem 3](https://tidsskrift.dk/math/article/view/10593) · [The modular rank argument for signed trinomials](endpoint-repairs-at-roots-of-signed-trinomials.md#transfer-to-modular-repairs)

There is also a simultaneous bound for larger spans. Fix $`\kappa>0`$, put $`n=\lceil\log_2p\rceil`$ and range over all $`X<p\le2X`$. Outside $`X^{3\kappa+\log_2\theta+o(1)}`$ primes on this interval, **every** such trinomial and mark with $`L\le p^\kappa`$ and order greater than $`6g`$ satisfies
```math
                        |S_n(x)|\ge(1-1/n)\theta^n.                      \tag{4}
```
In particular the exceptions have prime density zero if $`3\kappa+\log_2\theta<1`$. For each of the $`O_\kappa(X^{2\kappa})`$ trinomials admitting a nontorsion factor and each of the at most two widths, choose $`K=\lceil\theta^n\rceil`$ words with different native residues at $`P`$ by (1). Every pair gives a nonzero integer resultant with absolute logarithm at most $`L\ln n+(n-1)\ln\sqrt3`$, since $`M(P)\le M(F)\le\sqrt3`$. If (4) fails at a mark, grouping the chosen words by their value gives at least $`K/n`$ colliding unordered pairs. The prime divides each corresponding resultant. Sum over pairs and charge $`(K/n)\ln X`$ per failing prime for this trinomial and width. Summing over the choices proves (4).

## Each factor of a reciprocal pair

Fix one nontorsion factor $`P`$ from (1), put $`d=\deg P`$, $`P^*(T)=T^dP(1/T)`$, and consider $`B_j(T)=T^jP(T)\pm P^*(T)`$. For either sign, as $`j\to\infty`$,
```math
 0\le\sum_{Q\mid B_j}\big(\ln M(Q)-s(Q)\big)\le C_P/j,                 \tag{5}
```
where the sum is over the distinct monic irreducible factors. In particular $`s(Q)/\ln M(Q)=1-O_P(1/j)`$ uniformly over its nontorsion factors. For a fixed trinomial with additional cyclotomic factors the same result follows by stripping its common reciprocal cyclotomic part, which has zero rate and may change the sign. The factorwise Mahler-mass law for these pairs then gives $`js(Q)/\deg Q\to\ln M(P)`$ uniformly over the nontorsion factors. [Factorwise Mahler mass](the-mahler-mass-of-each-factor-in-reciprocal-trinomial-pairs.md)

Write $`z_1,\ldots,z_h`$ for the expanding roots of $`P`$. For large $`j`$ each has one simple root $`z_i'`$ of $`B_j`$ within $`O_P(e^{-c_Pj})`$, by Rouché applied to $`P\pm T^{-j}P^*`$ near each simple root. On the unit circle $`T^jP/P^*`$ has absolute value one and argument derivative $`j+O_P(1)>0`$ with respect to angle. If $`P`$ has $`d-h`$ interior roots, its winding number is $`j+d-2h`$. Hence $`B_j`$ has exactly that many distinct simple roots there. Its reciprocal symmetry supplies the $`h`$ remaining roots inside. This proves squarefreeness and $`\ln M(B_j)=\ln M(P)+O_P(e^{-c_Pj})`$.

Map each length-$`m`$ binary sum to its vector of evaluations at the $`z_i`$. Distinct residues are uniformly separated in the supremum norm on these vectors: a nonzero difference has absolute integer norm at least one, and its contracting conjugate coordinates are uniformly bounded by geometric series. Fix $`R>3+2\max_i(|z_i|-1)^{-1}`$. By packing in this fixed-dimensional space one can select at least $`Y_m(P)/C_P`$ vectors with all pairwise distances greater than $`R`$. Fix one binary word per selected vector. Evaluation at the $`z_i'`$ moves each vector by at most $`O_P(m^2 C^m e^{-c_Pj})`$ for some fixed $`C>1`$. Take $`m=\lfloor c'_Pj\rfloor`$ with $`c'_P>0`$ small enough, making the error less than one for large $`j`$.

Concatenations of these blocks are distinct modulo $`B_j`$. In the highest block at which two concatenations differ, some expanding coordinate separates its two words by more than $`R-2`$ at the perturbed roots. After dividing by the power at the beginning of that block, all earlier differences contribute at most $`1/(|z_i'|-1)<R-2`$ in that same coordinate. Arbitrarily many independent blocks therefore give $`s(B_j)\ge\ln M(P)-O_P(1/j)`$ by (1). Reduction modulo the distinct irreducible factors distinguishes residues modulo the squarefree $`B_j`$, hence $`s(B_j)\le\sum_{Q\mid B_j}s(Q)`$. Subtract from the Mahler measure identity to obtain (5). Every nontorsion factor has an expanding root by Kronecker, whose modulus in this family is bounded below by $`1+c_P`$, yielding the relative estimate.

## The transition in the degree count

Let $`a_d^{(3)}(\gamma)`$ count the degree-$`d`$ monic irreducible nontorsion factors of signed trinomials for which $`s(P)<\gamma\ln2`$. Count each factor once, irrespective of the span or multiplicity of its trinomial witnesses. Put $`\gamma_*=m(1+X+Y)/\ln2=0.4660856399\ldots`$, where $`m`$ denotes logarithmic Mahler measure. There are absolute effective constants $`c,C>0`$ such that
```math
 \sup_d a_d^{(3)}(\gamma)\le C\big(1+(\gamma_*-\gamma)^{-1}\big)
                    \quad(0\lt\gamma\lt\gamma_*),\qquad
 a_d^{(3)}(\gamma_*-c/d^2)\ge c d\quad(d\text{ sufficiently large}).    \tag{6}
```
In the second estimate at least $`c\varphi(d)`$ labels are primitive in their exponents, meaning the nonzero exponents have greatest common divisor one. Every such primitive degree-$`d`$ label satisfies $`s(P)/\ln2\ge\gamma_*-C/d^2`$. Thus the order $`d^{-2}`$ of the transition is attained on primitive labels. Equation (6) gives a linear lower bound at the strict critical cutoff itself for the unrestricted degree count. [Degree count above the critical cutoff](which-degrees-support-at-least-one-slow-binary-multiplier.md)

To see the upper estimate, divide both exponents by their gcd $`g`$ and write $`N=L/g`$. Invariance of measure under sign, $`T\mapsto-T`$, and reversal reduces the coprime trinomial to one of the three forms in Flammang's classification with middle exponent $`k\le N/2`$. For $`N>2`$ these are $`T^N+T^k+1`$, $`T^N-T^k+1`$ with $`N`$ odd, and $`T^N-T^k-1`$ with $`N`$ even. The Duke and Flammang expansions express the difference from $`m(1+X+Y)`$ as a bounded coefficient divided by $`N^2`$ plus an effective $`O(k/N^3)`$, uniformly in the exponents. The finitely many smaller $`N`$ fit by increasing the constant. By Ljunggren the reduced trinomial's nontorsion part, when present, is one irreducible $`P_0`$, and the unreduced trinomial's nontorsion part is exactly $`P_0(T^g)`$. Indeed all its factors outside the substituted cyclotomic part are nontorsion and the unreduced trinomial has just one such factor with multiplicity one. Thus (1) gives $`|s(P)-\gamma_*\ln2|\le C/N^2`$. In the subcritical count $`N\ll(\gamma_*-\gamma)^{-1/2}`$. There are $`O(1+(\gamma_*-\gamma)^{-1})`$ reduced trinomials, each with at most one dilation in a prescribed degree. For a primitive label $`g=1`$ and $`N\ge d`$, proving its stated lower bound. [Duke's uniform expansion, Theorem 6](https://www.math.ucla.edu/~wdduke/preprints/comb.pdf#page=7) · [Flammang, Theorem 2.1 and Corollary 2.2](https://doi.org/10.1017/S1446788713000633)

For the lower estimate choose a sufficiently large absolute $`A`$ and all $`1\le j<d/A`$ with $`\gcd(j,6)=1`$ and $`3\nmid d+j`$. There is at least one admissible class modulo six, so there are at least $`d/(6A)-O(1)`$ choices. Use $`T^d-T^j+1`$ for odd $`d`$ and $`T^d-T^j-1`$ for even $`d`$. For $`g=\gcd(d,j)`$, the reduced degree $`N=d/g`$ retains its parity and $`3\nmid (d+j)/g`$. Ljunggren's criterion makes each original trinomial irreducible. In these respective Flammang families the leading coefficients in the expansion are $`-\pi\sqrt3/36`$ and $`-\pi\sqrt3/18`$. Taking $`A`$ large makes the remainder smaller than half the leading term since $`k/N=j/d<1/A`$. The resulting rate is at most $`\gamma_*\ln2-c'/N^2\le\gamma_*\ln2-c'/d^2`$ for an absolute $`c'>0`$. Reducing $`c`$ gives the strict inequality in (6).

Finally impose $`\gcd(j,d)=1`$ within any admissible class modulo six. Möbius inversion leaves a main term at least $`\varphi(d)/(6A)`$ and error $`O(2^{\omega(d)})`$, where $`\omega(d)`$ counts distinct prime factors. Indeed the primes two and three are already avoided and every remaining divisor imposes one residue modulo six times that divisor. The error is $`o(\varphi(d))`$ since $`2^{\omega(d)}=d^{o(1)}`$ and $`\varphi(d)\ge\sqrt{d/2}`$. These choices have primitive exponents.
