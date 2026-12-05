# An unbounded exact exponent for measures with one expanding place

For every prime $`n\ge7`$ there is a positive algebraic unit $`C>1`$, itself the Mahler measure of a monic reciprocal irreducible polynomial, with the following property. For a positive integer $`k`$, the value $`C^k`$ is the Mahler measure of an irreducible integer polynomial having exactly one expanding archimedean place **if and only if** $`n\mid k`$. Here one expanding place means one real exterior root or one conjugate pair of nonreal exterior roots. The value $`C`$ is strictly larger than the modulus of every other conjugate, and the logarithms of all its conjugate moduli span a rational line. More generally, whenever a one-place irreducible has measure $`C^{k/e}`$ for coprime positive integers $`k,e`$, its numerator satisfies $`n\mid k`$. This gives an obstruction to a uniform integer exponent in the type $`A`$ case of the [rank-one period construction](reflection-groups-and-the-sharp-rank-one-unit-generator-bound.md).

## The matching upper bound in type A

Let $`T>1`$ be any unit strictly dominating the moduli of its other conjugates, whose conjugate logarithmic moduli span a rational line. Suppose the components of its reflection system have type $`A_{n-1}`$ with $`n\ge4`$. There is a reciprocal irreducible with just one nonreal exterior pair and measure $`T^n`$. For these hypotheses the example below makes the integer exponent $`n`$ sharp, even when $`T`$ is itself a polynomial measure.

In the normal closure of $`\mathbb Q(T)`$ the signed roots index the distinct actual conjugates. Indeed, the [reflection construction](reflection-groups-and-the-sharp-rank-one-unit-generator-bound.md#bounded-perron-values) gives a vector orbit whose union with its negative is the root system, and the negative of a reflection in a perpendicular root takes the active root to its negative. Strict dominance gives a unique value above every vector. Label a component's roots $`e_j-e_h`$ and the corresponding conjugates $`u_{jh}`$. An orthogonal root gives a conjugate on the unit circle and therefore reciprocity, with $`u_{hj}=u_{jh}^{-1}`$. Every identification of two components by a Galois automorphism is a permutation of the indices followed, if necessary, by global negation on the component. The group contains the alternating permutations supported on any one component, since each even permutation is a product of an even number of transpositions, and their negative reflections cancel the signs.

Form the actual unit
```math
 A_j=\prod_{h\ne j}u_{jh}.
```
Its vector is $`n\omega_j`$ in root coordinates, where $`\omega_j=e_j-\frac1n\sum_h e_h`$. Its conjugates are indexed by the corresponding signed standard weights in all components. A positive identification permutes the factors, and a negative one gives the inverse product, so there is no multiplicity from torsion. Both signs of every weight occur in the active component, because complex conjugation acts there as minus a transposition. Choose the active root $`e_1-e_2`$. The logarithmic absolute value of the root vector $`e_j-e_h`$ is its pairing with this root times $`(\log T)/2`$. It vanishes on all other components. Thus just $`n\omega_1`$ and $`-n\omega_2`$ give exterior values, both of modulus $`T^{n/2}`$, exchanged by complex conjugation. This proves $`M(A_j)=T^n`$.

For $`n\ge5`$ there is also a common correction giving exact triangle identities on all components. The product $`u_{jh}u_{hk}u_{kj}`$ is a root of unity by the additive relation between the three root vectors. The alternating subgroup supported on this component fixes every root of unity because it is perfect. It acts transitively on ordered triples of distinct indices, so all triangle products agree, including that of the reversed triangle. By reciprocity their common value is $`\epsilon=\pm1`$. Transitivity on components makes this sign global since its inverse equals itself. The units $`v_{jh}=\epsilon u_{jh}`$ now satisfy $`v_{jh}v_{hk}=v_{jk}`$ and $`v_{hj}=1/v_{jh}`$. In the example the ratios already satisfy these exact identities. The remaining obstruction comes from integrality at a ramified prime.

## A degree-$`n`$ field with prescribed ramification and signature

Put $`L=\mathbb Q(i)`$ and $`\pi=i-2`$, of norm five. In $`\mathbb F_5[X]`$, $`X^2+1`$ divides $`(X-2)^n-(X-2)`$ since $`X-2`$ takes the values zero and one at its two roots. Choose a monic integer lift $`Q`$ of the quotient of degree $`n-2`$. For a large positive integer $`N`$ put
```math
 H_N(X)=\prod_{j=1}^{n-2}(X-5Nj)+Q(X)-X^{n-2},
 \qquad
 P_N(X)=(X^2+1)H_N(X)+X-2 .
```
Thus $`P_N\equiv(X-2)^n\bmod 5`$ and $`P_N(i)=\pi`$. Differentiating the quotient identity at $`2`$ over $`\mathbb F_5`$ gives $`4Q(2)=-1`$. It follows that $`P_N(2)=5H_N(2)`$ has valuation one at five. The polynomial $`P_N(X+2)`$ is Eisenstein.

For fixed $`n`$ and sufficiently large $`N`$, exactly $`n-2`$ roots of $`P_N`$ are real. After scaling $`X=NY`$ and dividing by $`N^n`$, the limiting polynomial is $`Y^2\prod_j(Y-5j)`$. Each simple nonzero real root gives one real root of the scaled polynomial nearby. On bounded $`X`$-sets, division by $`N^{n-2}\prod_j(-5j)`$ gives the limit $`X^2+1`$, so the remaining roots approach $`i`$ and $`-i`$. Fix such an $`N`$.

Write $`b_1,b_2`$ for the nonreal roots, with $`b_1`$ in the lower half-plane, and label the others arbitrarily. The splitting field of $`P_N`$ has group $`S_n`$. Indeed irreducibility gives transitivity, which implies primitivity in prime degree, and complex conjugation is a transposition. The graph of all conjugates of this transposition is connected by primitivity, and its edge transpositions generate $`S_n`$. For $`D=L(b_1,\ldots,b_n)`$, the subgroup over $`L`$ consequently induces $`S_n`$ or $`A_n`$ on the indices.

## Root ratios that are units

Set $`B_j=\mathbb Q(b_j)`$, $`E_j=L(b_j)`$ and
```math
 z_j=\frac{b_j-i}{b_j+i}.
```
The two primes of $`L`$ above five each have a unique prime in $`E_j`$, of ramification index $`n`$, by the Eisenstein polynomial over $`\mathbb Q_5`$ and the splitting of five in $`L`$. The relative norm of $`b_j-i`$ is $`(-1)^n\pi`$, and that of $`b_j+i`$ is $`(-1)^n\bar\pi`$. Consequently
```math
 (z_j)^n=(\pi/\bar\pi)\mathcal O_{E_j},
 \qquad
 w_j=z_j^n\,\bar\pi/\pi\ \in\mathcal O_{E_j}^{\times}.
```
The valuation of $`z_j`$ at the prime over $`\pi`$ is one. Its ratios $`z_j/z_h`$ are units in $`D`$, since their $`n`$-th powers are ratios of the $`w_j`$.

Write $`R=|z_1|>1`$. Complex conjugation gives $`z_2=1/\overline{z_1}`$, and all the other $`z_j`$ have modulus one. Put $`U=z_1/z_2=R^2`$. Its orbit consists of the $`n(n-1)`$ directed ratios with distinct indices. The subgroup $`A_n`$ acts doubly transitively. Any automorphism that conjugates $`i`$ also inverts all $`z_j`$ after permuting their indices. Two differently labeled ratios cannot differ by a root of unity. Indeed, transporting one to $`z_1/z_2`$ makes it the unique ratio of largest modulus. In particular all these are distinct conjugates, the minimal polynomial is reciprocal, and
```math
 M(U)=U\,R^{2(n-2)}=U^{n-1}=:C .
```
The value $`C^k`$ has degree $`n(n-1)`$ for every positive integer $`k`$ and is again reciprocal and strictly dominant.

In the rational multiplicative group modulo torsion, the map $`e_j-e_h\mapsto[z_j/z_h]`$ identifies the sum-zero subspace $`V`$ of $`\mathbb Q^n`$ with the module generated by the conjugates of $`U`$. Indeed the map is nonzero and the standard $`A_n`$-representation is irreducible, by double transitivity. An automorphism of $`D`$ acts on $`V`$ by the underlying permutation multiplied by its sign on $`i`$, with this latter sign equal to $`+1`$ when it fixes $`i`$. This action is faithful. The negative identity on $`V`$ cannot be induced by an index permutation for $`n\ge3`$, as is seen from its action on two directed differences with a common endpoint.

## Restricting every possible realization

Suppose an irreducible primitive integer polynomial of degree $`d`$, with positive leading coefficient $`a`$ and nonzero constant term $`a_0`$, has measure $`C^{k/e}`$ with coprime positive integers $`k,e`$. Its outside roots form a set of size $`s`$. If $`s=0`$ or $`s=d`$, its measure and its $`e`$-th power are rational integers, whereas $`C^k`$ has degree $`n(n-1)`$. In a normal field of degree $`m`$ containing the roots the absolute norm of the measure is $`a^{m(1-s/d)}|a_0|^{ms/d}`$ by transitivity. Its $`e`$-th power is a unit, so the measure is a unit and $`a=|a_0|=1`$. Let $`v`$ denote a root.

If $`v`$ has a conjugate on the unit circle, its irreducible polynomial is reciprocal by complex conjugation. In the absence of such a conjugate there is another restriction. An automorphism taking $`C^k`$ to $`C^{-k}`$ gives a conjugate of $`M(v)`$ of modulus $`1/M(v)`$. The corresponding selection of $`s`$ roots has modulus $`1/M(v)`$, the product of all contracting moduli by the unit norm. Every omission of a contracting root or inclusion of an expanding root strictly increases this product. Thus the selected roots are exactly the contracting ones, and $`d=2s`$. If there is only one expanding place then $`s\le2`$, giving $`d\le4`$ and at most $`\binom{d}{s}\le6`$ conjugates of the measure. This contradicts the degree $`n(n-1)\ge42`$ of its $`e`$-th power. Therefore $`v`$ is reciprocal. A single real exterior root would give $`M(v)=\pm v`$ up to conjugacy, which would also give a single exterior conjugate for its $`e`$-th power. But $`C^k`$ has further conjugates of modulus $`R^{k(n-1)}>1`$. Hence $`v`$ has exactly one complex exterior pair, its reciprocal pair inside, and all remaining roots on the circle.

Take a common finite Galois field $`D'`$ containing $`D`$ and the conjugates of $`v`$, with complex conjugation $`c`$. The span $`W(v)`$ of the conjugates of $`[v]`$ in its rational unit module is irreducible. Indeed the absolute logarithm has image of rational dimension one on $`W(v)`$ by the preceding modulus profile. This dimension equals $`\dim W(v)^c`$, since multiplication by the complex conjugate realizes $`1+c`$ and the real logarithm is injective on positive real units. Every simple constituent of the rational unit module has a complex-conjugation fixed vector by the equivariant unit theorem, so $`W(v)`$ has just one constituent. The product of the two exterior conjugates, raised to the $`e`$-th power, is $`C^k`$, which generates $`V`$ under conjugation. Thus $`W(v)=V`$. [Unit module and logarithmic rank](reflection-groups-and-the-sharp-rank-one-unit-generator-bound.md).

In these coordinates the logarithmic absolute value on $`V`$ is $`(x_1-x_2)\log R`$. We count the orbit vectors for which this is positive. Unless a nonconstant vector has coordinate multiplicities $`(n-1,1)`$, its $`A_n`$-orbit has at least $`\binom n2`$ elements. If a coordinate repeats, its $`A_n`$-orbit is the full permutation orbit and this bound follows from the multinomial coefficient. If all are distinct the orbit has size $`n!/2`$. In either case there are at least $`2(n-2)`$ ordered coordinate pairs where the first entry exceeds the second. Among multiplicities other than $`(n-1,1)`$, the sum of squares is maximized at $`(n-2,2)`$. Double transitivity now gives at least
```math
 \binom n2\frac{2(n-2)}{n(n-1)}=n-2
```
positive orbit vectors. Each requires an exterior conjugate of $`v`$, and only two are available. Its vector is therefore a rational multiple of a standard weight $`\omega_j=e_j-\frac1n\sum_h e_h`$.

The whole orbit of this vector consists of both signs of these $`n`$ weights, with its common nonzero scalar. The positive orientation group contains $`A_n`$, and ordinary complex conjugation acts as minus the transposition of 1 and 2. Exactly two of the signed weights give a positive logarithm. The map from actual conjugates to their vectors has constant fiber size by transitivity. Since there are exactly two exterior conjugates, that size is one. Thus the kernel of restriction to $`D`$ fixes $`v`$ and $`v\in D`$. The stabilizer of its vector in $`\mathrm{Gal}(D/\mathbb Q)`$ fixes $`i`$ and the corresponding index $`j`$, hence its fixed field is $`E_j`$. By replacing $`v`$ by a conjugate we can take $`j=1`$ and $`|v|>1`$. The nonidentity automorphism of $`E_1/B_1`$ takes $`v`$ to $`v^{-1}`$. It sends its vector to its negative, and reciprocity together with the singleton fibers gives equality of actual values.

## The valuation gives the exact exponent

Write $`t=k(n-1)`$. The exterior pair of $`v`$ gives $`|v|^e=R^t`$. The unit $`w_1`$ also has relative norm one over $`B_1`$ and $`|w_1|=R^n`$. Therefore $`v^{en}/w_1^t`$ is a root of unity. At embeddings above real places of $`B_1`$ its modulus is one by the relative norm, and at all four embeddings above the single complex place its logarithmic absolute value vanishes by the displayed moduli, conjugation and inversion. Apply Kronecker's theorem.

All roots of unity of $`E_1`$ belong to $`L`$. In fact $`[E_1:L]=n`$ is prime and the normal closure over $`L`$ has group $`A_n`$ or $`S_n`$, so a cyclotomic extension cannot generate $`E_1`$ over $`L`$. It follows that $`h=v^e/z_1^t`$ satisfies $`h^n\in L`$. This also forces $`h\in L`$. Otherwise it generates $`E_1/L`$, while an extension generated by one radical has solvable normal closure after adjoining the corresponding roots of unity, and hence solvable normal closure over $`L`$. At the prime of $`E_1`$ over $`\pi`$, the valuation of $`h\in L`$ is a multiple of $`n`$, the valuation of $`z_1`$ is one and that of $`v^e`$ is zero. Consequently $`n\mid t`$, equivalently $`n\mid k`$.

Conversely, the conjugates of $`w_1`$ are the $`w_j`$ and their inverses. Their classes are distinct signed standard weights. Their differences are $`n[e_j-e_h]`$ in the root-ratio coordinates and $`\prod_j w_j=1`$ by the relative norms of $`b_j\pm i`$. Exactly two are exterior, both of modulus $`R^n`$, and complex conjugation exchanges them. Any positive power has the same distinct labels, so $`M(w_1^{n-1})=U^{n(n-1)}=C^n`$. Taking further powers gives every positive multiple of the exponent $`n`$.

For each fixed $`n`$ the construction with $`N\to\infty`$ has $`b_1\to-i`$, so $`C\to\infty`$. The construction gives no height bound for a sequence of measures tending to one. The rational restriction on the numerator leaves the size of its denominator open.
