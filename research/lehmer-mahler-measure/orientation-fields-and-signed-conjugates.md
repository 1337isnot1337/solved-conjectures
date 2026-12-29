# Quadratic orientation fields and even sign changes of reciprocal conjugates

Let $`P`$ be a monic irreducible reciprocal integer polynomial of degree $`2b`$, with nontorsion roots. Assume $`b\ge5`$ and that the Galois group induces the natural $`A_b`$ or $`S_b`$ on **all** its inverse pairs. In the [reduction to natural alternating blocks](reduction-to-natural-alternating-blocks.md), this means that the block under consideration is the whole label set. Write $`h_W`$ for logarithmic Weil height and $`M`$ for multiplicative Mahler measure.

## Two possibilities for the sign changes

Choose one root $`u_i`$ on each pair. The splitting group $`G`$ acts through the signed permutation group $`\{\pm1\}^b\rtimes S_b`$. Exactly one of the following holds.

1. The kernel of the permutation action contains every even sign change.
2. The $`u_i`$ can be chosen so that each element of $`G`$ either preserves the whole chosen half or takes the whole half to its inverses. The two halves define a quadratic field $`E`$, called the orientation field here.

This distinction is part of the classification of large subgroups of the signed permutation group. We give the reorientation argument explicitly. [Hokken and Koukoulopoulos, Section 14](https://dms.umontreal.ca/~koukoulo/documents/publications/reciprocal.pdf).

Represent the kernel as a binary vector subspace. If a kernel vector has unequal entries, a three-cycle on a triple with two equal entries produces, by adding the vector to its translate, a vector supported on two letters. The $`A_b`$-orbit of that vector spans the even subspace. In the other case the kernel is trivial or consists of the identity and simultaneous inversion.

Over $`A_b`$, lift each three-cycle $`x_i=(1\,2\,i)`$ to its unique lift of order three. Indeed, the cube of any lift is in the central kernel, and multiplying by simultaneous inversion changes the cube if that kernel is nontrivial. The lift fixes both roots at every letter outside its support. For distinct $`i,j`$, the square of the product of their lifts belongs to the central kernel and fixes the signed roots on a fifth letter. It must therefore be the identity. The relations $`x_i^3=(x_ix_j)^2=1`$ present $`A_b`$, so these lifts give a complement $`A`$ to the central kernel over $`A_b`$. [Carmichael's presentation, equation (3.1) in Guralnick, Kantor, Kassabov and Lubotzky](https://www.ma.huji.ac.il/~alexlub/PAPERS/presentation%20of%20finite%20simple%20groups%20a%20computational%20approach/presentation%20of%20finite%20simple%20groups%20a%20computational%20approach.pdf).

The stabilizer $`A_{b-1}`$ of a label has no quotient of order two, hence fixes both roots on that label. The orbit under $`A`$ of one such root selects one root per label. In this orientation $`A`$ is the ordinary alternating permutation group. It is normal in $`G`$, since it is the commutator subgroup of the inverse image of $`A_b`$. A signed permutation normalizing this ordinary $`A_b`$ has sign vector invariant under $`A_b`$, hence constant. Transitivity on all $`2b`$ roots forces the global sign character to take both values, giving the quadratic field in the second alternative.

## The orientation field and its real quadratic gap

Let $`\sigma`$ denote the nonidentity automorphism of the quadratic orientation field. Set $`F(X)=\prod_{i=1}^b(X-u_i)`$ and $`a=F(0)`$. The coefficients of $`F`$ are integers of $`E`$, its constant term is a unit, and
```math
 F^\sigma(X)=a^{-1} X^b F(1/X),\qquad
 P=F F^\sigma,\qquad a^\sigma=a^{-1}.                 \tag{OF1}
```
For $`t_i=u_i+u_i^{-1}`$ put $`L_i=\mathbb Q(t_i)`$. The root stabilizer preserves the chosen half, so $`E\subset\mathbb Q(u_i)`$. The pair stabilizer contains an element exchanging the two roots by transitivity on signed roots. It therefore acts nontrivially on $`E`$ and $`E\not\subset L_i`$. As $`[L_i:\mathbb Q]=b`$, it follows that $`\mathbb Q(u_i)=E L_i`$. If a root is real, complex conjugation preserves its orientation and $`E`$ is real. A root on the unit circle forces conjugation to reverse the orientation and $`E`$ to be imaginary. In particular, a reciprocal polynomial having both kinds of root belongs to the even-sign alternative. This recovers the indicated alternative for Salem polynomials. [Christopoulos and McKee, Proposition 2.3](https://pure.royalholloway.ac.uk/ws/files/4543610/SalemGaloispsp.pdf).

If $`E`$ is real quadratic then
```math
 M(P)\ \ge\ \frac{3+\sqrt5}{2}.                         \tag{OF2}
```
Here $`E`$ may vary and no particular signature of the trace field is required. Lower bounds for non-self-inversive polynomials over Kroneckerian fields are classical. We use the integral coefficient difference in this quadratic factorization to obtain (OF2). [Schinzel, *Polynomials with Special Regard to Reducibility*, Section 6.1](https://doi.org/10.1017/CBO9780511542916).

Write $`D=\mathop{\mathrm{disc}}(E)\ge5`$. If $`a\ne\pm1`$, then $`a-a^{-1}`$ is a nonzero integral multiple of $`\sqrt D`$ by the integral basis of a quadratic field. Now $`M(F)\ge\max(1,|a|)`$ and $`M(F^\sigma)\ge\max(1,|a|^{-1})`$. Their product is at least $`(\sqrt D+\sqrt{D+4})/2`$, proving (OF2) in this case.

If $`a=\pm1`$, the power series $`F^\sigma/F`$ has constant coefficient one. Write $`j`$ for the first nonconstant degree with nonzero coefficient $`\delta`$, which exists since the two root sets are disjoint. The preceding coefficients of $`F`$ and $`F^\sigma`$ agree. Thus $`\delta=(F_j^\sigma-F_j)/a`$, where $`F_j`$ is the coefficient of $`X^j`$ in $`F`$, and $`|\delta|\ge\sqrt D`$.

For real coefficients the ratio in (OF1) has modulus one on the circle. Write it as $`A/B`$ with $`A,B`$ finite Blaschke products up to constant phases. Take the zeros of $`A`$ to be the inverses of the exterior roots of $`F`$ and those of $`B`$ to be the interior roots of $`F`$. Real coefficients ensure that these are the zeros and poles of the ratio in the unit disk. The equality of boundary moduli gives the factorization, and
```math
 A(0)=B(0),\qquad |B(0)|=M(F)^{-1}.
```
For any disk map $`U(z)=\sum c_jz^j`$ one has $`|c_j|\le1-|c_0|^2`$ for $`j\ge1`$. Average over rotations by the $`j`$th roots of unity and apply Schwarz–Pick to the resulting series as a function of $`z^j`$. Comparing degree $`j`$ in $`A=(F^\sigma/F)B`$ gives $`|\delta B(0)|\le2(1-|B(0)|^2)`$. Because $`|a|=1`$, the reciprocal relation gives $`M(F^\sigma)=M(F)`$. Consequently
```math
 M(P)\ge \left(\frac{\sqrt D+\sqrt{D+16}}4\right)^2
 \ge \frac{13+\sqrt{105}}8>\frac{3+\sqrt5}2.
```

For imaginary $`E`$, (OF1) instead makes $`F`$ self-inversive with coefficientwise complex conjugation, and the preceding disk-map proof does not apply. There is still a finite-place restriction. If $`D=\mathop{\mathrm{disc}}(E)`$ of either sign, then $`t_i^2-4=Dv_i^2`$ for some $`v_i\in L_i`$, since $`u_i-u_i^{-1}`$ generates the quadratic extension and changes sign under its involution. The order $`\mathcal O_{L_i}[u_i]`$ has relative discriminant $`(t_i^2-4)`$. Thus, with $`R_2(P)=|\mathop{\mathrm{Res}}(P,X^2-1)|`$,
```math
 N_{L_i/\mathbb Q}\mathfrak d_{E L_i/L_i}
 \ \le\ |N_{L_i/\mathbb Q}(t_i^2-4)|=R_2(P).          \tag{OF3}
```
At an odd prime $`p\mid D`$, let $`e_v,f_v`$ be the ramification and residue degrees for $`v\mid p`$ in $`L_i`$. If $`e_v`$ is odd, the valuation of $`t_i^2-4`$ is odd and nonnegative. Hence the sum over such $`p,v`$ of $`f_v\log p`$ is bounded above by $`\log R_2(P)`$. The [cyclic resultant upper bound](degree-uniform-average-of-cyclic-resultants.md#the-period-of-the-first-exponential-count) gives $`\log R_2(P)=o(b)`$ uniformly at bounded Mahler measure as $`b\to\infty`$. Conversely, if this sum is at least $`\eta b`$ for fixed $`\eta>0`$, the same bound with a sufficiently large fixed Vandermonde size gives $`\log M(P)\gg_\eta b`$. For example this holds if an odd prime ramified in $`E`$ is unramified throughout $`L_i`$. The relative discriminant, rather than this odd-prime test, also detects dyadic ramification in (OF3).

## Laurent monomials with even sign changes

In the even-sign alternative the $`b`$ chosen roots are multiplicatively independent modulo roots of unity. Indeed, in the rational multiplicative space each root vector is nonzero and affords its own coordinate character of the even sign subgroup. These characters are distinct for $`b\ge3`$. Character projection isolates each term in any rational linear relation.

For $`v\in\mathbb Z^b`$ write $`u^v=\prod_i u_i^{v_i}`$. We have the signature-independent inequality
```math
 h_W(u^v)\ \ge\ \|v\|_\infty h_W(u_1).                \tag{OF4}
```
In computing the height average over the splitting group, condition first on its permutation $`\pi`$ of the labels. The signs $`\epsilon_i`$ are uniform on the kernel or on a translate of it. They are pairwise independent and individually uniform, including for a translate of the even subgroup. With $`l_i=\log|u_{\pi(i)}|`$ and $`X=\sum_i v_i\epsilon_i l_i`$, this gives $`\mathbb E[X\mid\epsilon_j]=v_j\epsilon_j l_j`$. Therefore $`\mathbb E|X|\ge|v_jl_j|`$. For an algebraic unit the logarithmic height equals half the average absolute archimedean logarithm. Averaging over $`\pi`$ and taking a largest coordinate proves (OF4).

Fix $`k`$. For all sufficiently large $`b`$ the minimum joint degree of an ordered multiplicatively independent $`k`$-tuple of such Laurent monomials is exactly $`2^k(b)_k`$, where $`(b)_k=b(b-1)\cdots(b-k+1)`$. Indeed multiplicative independence of the chosen roots identifies tuple stabilizers with stabilizers of their full exponent matrices. The signed support and matrix-rank count for the [corresponding Salem tuples](mahler-gap-for-solvable-splitting-fields.md#exact-degrees-and-heights-of-salem-monomials-in-the-natural-alternating-action) now applies verbatim. It uses just the even sign changes and alternating permutations on labels. In particular, for support of size $`t<b`$ one has at least $`2^t\binom bt`$ orbit elements, and at full support one has at least $`2^{b-1}`$. At $`t=k`$ the columns are linearly independent and give exactly $`2^k(b)_k`$ images. For $`k<t<b`$ the lower bound is smallest at one of the endpoints $`t=k+1,b-1`$ by log concavity, and both exceed $`2^k(b)_k`$ for sufficiently large $`b`$.

Taking the individual roots attains both this least joint degree and, by (OF4), the least possible product of individual heights. For these tuples the [Amoroso–David product-of-heights estimate](https://doi.org/10.1515/crll.1999.058) leaves a logarithmic loss. The remaining real-root-free imaginary orientation fields and the even-sign branch still admit no general gap from the arguments above.
