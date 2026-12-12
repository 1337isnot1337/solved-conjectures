# Independent alternating actions on all minimal blocks

Let a reduced nontorsion unit have degree $`n`$ and bounded Mahler measure. Take the $`r`$ rational lines of its conjugate vectors in the multiplicative group modulo torsion, with $`n/2\le r\le n`$. Its splitting group induces $`H`$ on these lines. For all sufficiently large $`n`$, there is a **unique partition into minimal nonsingleton blocks**. If the blocks have size $`b`$ and count $`t=r/b`$, then
```math
 A_b^{\,t}\ \le\ H\ \le\ S_b\wr S_t,\qquad t\ll_B(\log(3n))^{212},
```
where $`M\le B`$. Each factor on the left acts on its own block and fixes all other labels individually. In particular, for the splitting field $`L`$,
```math
 r\log r-O_B(r\log\log(3n))\ \le\ \log[L:\mathbb Q]\ \le\ r\log r+O(r).
```
This applies to all signatures. For reciprocal units $`r=n/2`$ and the labels are their reciprocal pairs. In that setting we also determine the two possible forms of the remaining sign action. For totally real trace fields only the case with independent even sign changes can survive at bounded measure and large degree. The height gap for that case is still open.

## Ruling out linked alternating factors

Choose any minimum nonsingleton block. For bounded $`M`$ and sufficiently large $`n`$, every translate carries the natural alternating or symmetric action of its setwise stabilizer, and $`t\ll_B(\log(3n))^{212}`$. In particular $`b\ge8`$, $`b\gg_B n/(\log(3n))^{212}`$ and $`t!/|A_b|\to0`$. [Reduction and local block-size estimate](reduction-to-natural-alternating-blocks.md).

Let $`K`$ be the kernel of the action of $`H`$ on the translated blocks. Its image in each factor of $`S_b^t`$ is normal in the corresponding local group. The quotient of the local group by this image has order at most $`t!`$, since it comes from a subgroup of the block permutation group. The normal subgroups of $`A_b,S_b`$ and $`t!<|A_b|`$ show that the image contains $`A_b`$ in each factor. Take $`D`$ to be the terminal subgroup in the derived series of $`K`$. This subgroup is normal in $`H`$, lies in $`A_b^t`$ and projects onto all $`t`$ factors.

A subdirect subgroup of a product of nonabelian simple groups is a product of diagonal copies on disjoint subsets of the factors. To see this, forget the last coordinate and use induction. The kernel in the last simple factor is normal and is either the entire factor or trivial. In the second case the subgroup is the graph of a surjection from the preceding product of simple diagonal factors onto the last factor. Distinct factor images are commuting normal subgroups, so precisely one maps isomorphically. [Scott's lemma as stated by Baddeley, Praeger and Schneider](https://api.research-repository.uwa.edu.au/ws/files/1469669/11339_PID11339.pdf).

If two distinct blocks belong to the same diagonal copy, they have a unique $`D`$-equivariant bijection. Indeed its two natural actions of $`A_b`$ differ by an automorphism, every automorphism for $`b\ge7`$ is induced by a permutation of the $`b`$ letters, and the centralizer of $`A_b`$ on those letters is trivial. Since $`D`$ is normal in $`H`$, the image of a matched pair under an element of $`H`$ is again a matched pair for its ordered pair of target blocks. The orbit therefore has size at most $`bt(t-1)`$. The two different lines are multiplicatively independent, and an ordered pair of actual conjugates over them generates a field of degree $`N\le4bt(t-1)\le4nt`$. By the two-height theorem,
```math
 (\log M)^2 \gg \frac{n}{t(\log(3n))^{212}} .
```
The right side tends to infinity by the polylogarithmic bound on $`t`$. This contradicts the measure ceiling. Consequently each diagonal copy is supported on just one factor and $`D=A_b^t`$. [Height inequality and the factor four for oriented lifts](mahler-gap-for-solvable-splitting-fields.md).

If an $`H`$-block meets two of the partition blocks, the alternating subgroup on either fixes a point inside the other. Its translates of the $`H`$-block must coincide with it, so the $`H`$-block contains each partition block it meets. A block inside one partition block is either a singleton or the whole block by primitivity of $`A_b`$. This proves uniqueness. The splitting group has order at least $`(b!/2)^t`$ and at most $`2^r r!`$, since the action on the conjugates is faithful and each line carries at most two conjugates. Stirling's estimate and $`\log t=O_B(\log\log(3n))`$ give the asserted order bounds.

## The signs on reciprocal pairs

Assume the minimal polynomial is reciprocal. With one orientation chosen for each reciprocal pair, the splitting group $`G`$ lies in $`V\rtimes H`$, where $`V=\mathbb F_2^r`$ acts by reversing pairs. Write $`W=G\cap V`$. Let $`U_i\le V`$ be the even-weight vectors supported on block $`B_i`$, put $`U=\bigoplus_i U_i`$, and let $`C`$ consist of vectors constant on each block.

Either $`U\le W`$, or $`W\le C`$. Indeed if a vector of $`W`$ is nonconstant on $`B_i`$, conjugate it by a three-cycle in the individual $`A_b`$ factor on $`B_i`$ and add the original vector. Choose a triple on which its entries are not all equal. The result has two ones inside $`B_i`$ and is zero elsewhere. Its translates generate $`U_i`$, and block transitivity gives $`U\le W`$.

When $`U\le W`$, the signed group contains the entire subgroup
```math
\prod_{i=1}^t (U_i\rtimes A(B_i)).
```
Lift $`A_b^t`$ to $`G`$. The parity of a lift on each block gives a map from $`A_b^t`$ to $`(V/U)/(W/U)`$. This is a homomorphism since within-block permutations leave parity unchanged. It is trivial because $`A_b^t`$ is perfect. Adjusting the lift by an element of $`W`$, and then by an element of $`U`$, gives each pure permutation. Also, one root from each reciprocal pair gives $`r`$ multiplicatively independent units modulo torsion. The coordinate characters on $`U`$ are pairwise distinct since $`b\ge3`$. Averaging a relation over $`U`$ with the character for coordinate $`i`$ isolates that coefficient times its nonzero root vector.

Suppose $`W\le C`$. Let $`G_0`$ be the preimage in $`G`$ of the unsigned permutations fixing every label of $`B_i`$ individually. The restriction of its signs to $`B_i`$ is a homomorphism with image $`W_i^{\rm loc}`$. The unsigned image of $`G_0`$ contains $`A_b^{t-1}`$ on the other blocks, a perfect normal subgroup. The quotient by that product has order at most $`2^{t-1}(t-1)!`$ by the wreath-product inclusion. The abelian group $`W_i^{\rm loc}/W|_{B_i}`$ is a quotient of the unsigned image and has order at most $`2^{t-1}(t-1)!`$. If $`W_i^{\rm loc}`$ contained a nonconstant vector, conjugating by the local alternating group would give the full even-weight subspace on $`B_i`$. The quotient would have order at least $`2^{b-2}`$, impossible since $`t\log(2t)=o(b)`$. Thus $`W_i^{\rm loc}`$ has only constant signs.

The classification of signed lifts of $`A_b,S_b`$ now gives an orientation of $`B_i`$ for which the local group contains ordinary $`A_b`$, and every element changes all signs together or none. The two halves are the two orbits of the derived subgroup of the local signed action, so they are intrinsic and are carried by $`G`$ to the two halves of other blocks. After choosing a half on each block, the entire signed action therefore has only blockwise constant sign changes. The polynomial on one half has coefficient field of degree $`2t`$: its stabilizer fixes exactly its root set, and transitivity on the individual roots implies transitivity on the halves. [Signed lift classification and orientation fields](orientation-fields-and-signed-conjugates.md). [Hokken and Koukoulopoulos, Section 14](https://dms.umontreal.ca/~koukoulo/documents/publications/reciprocal.pdf).

If complex conjugation fixes two reciprocal pairs in a block, fixing the individual roots of one pair and interchanging those of the other, the constant-sign alternative is impossible. Its effect on fixed pairs is independent of how the pairs are oriented. Thus a block containing both a real pair and a unit-circle pair forces the independent even sign changes, even if other trace embeddings are nonreal.

## Totally real trace and the number of real roots

Let $`r_{\mathbb R}`$ be the number of real roots of a nontorsion unit minimal polynomial of degree $`n`$ and write $`h=\log M`$. Under $`M\le B`$,
```math
 r_{\mathbb R}\ll_B \sqrt{n\log(3n)} .
```
For clarity, this uses the integral Vandermonde inequality at power two. Reflect each root into the closed unit disk by $`w=z`$ for $`|z|\le1`$ and $`w=1/\bar z`$ otherwise. With $`\log^-v=\max(0,-\log v)`$ it gives, for $`J\ge2`$,
```math
\sum_w\log^-(J|1-w^2|)
 \le \frac{n\log J}{J-1}+\frac{2(J+1)}3 h .
```
For a real root put $`a=|\log|z||`$. If $`a\le1/(2eJ)`$ then $`|1-w^2|=1-e^{-2a}\le2a`$ and the root contributes at least one on the left. The number of other real roots is at most $`2eJ\sum_z|\log|z||=4eJh`$ by the unit norm. Taking $`J=\lceil\sqrt{n\log(3n)}\rceil`$ proves the bound. [Integral Vandermonde estimate, equation DA3](degree-uniform-average-of-cyclic-resultants.md).

If all traces $`z+z^{-1}`$ are real, every pair is either real or on the unit circle. At least one pair is real, since otherwise Kronecker's theorem would make the unit torsion. The number of real pairs is at most $`r_{\mathbb R}/2=o(b)`$. A block containing one real pair must therefore contain a unit-circle pair as well, proving the independent-sign alternative. More generally this conclusion still holds provided there is a real pair and the number of nonreal trace conjugates plus $`r_{\mathbb R}/2`$ is less than $`b`$.

With $`E`$ the splitting field of the trace polynomial, we thus have $`[L:E]\ge 2^{r-t}`$ for these reciprocal units. For Salem numbers the familiar kernel bound is stronger: complex conjugation reverses every pair except the real pair, and conjugating its omitted position gives all even sign changes across the whole set of pairs. The independent alternating subgroups on the blocks are an additional restriction in this case. [Christopoulos and McKee, Galois theory of Salem polynomials](https://pure.royalholloway.ac.uk/ws/files/4543610/SalemGaloispsp.pdf).

## A height bound in terms of the splitting degree

For any reduced nontorsion unit, let $`D=[L:\mathbb Q]`$. For every fixed $`0<\varepsilon<1`$, positive constants $`c_\varepsilon,C_\varepsilon`$ give
```math
\log M\ \ge
\ \frac{c_\varepsilon}{(\log(3n))^{C_\varepsilon}}
\min\left\{n^{1/4},\left(\frac r{D^{1/r}}\right)^{1-\varepsilon}\right\}.        \tag{2}
```
In particular if $`D\le r^{(1-\eta)r}`$ for fixed $`\eta>0`$, the numerator grows at least as a positive constant times $`n^{\min(1/4,(1-\varepsilon)\eta)}`$. This power bound applies to reduced units, including Salem numbers. Taking radicals can enlarge the degree while preserving Mahler measure, so reducedness matters here.

If a minimal block has an excluded action, the earlier proof gives exponent $`1/4`$. In a product action $`b=h^\ell`$, the one-coordinate subdegree $`\ell(h-1)`$ is $`O(\sqrt b)`$ since $`\ell\,2^{1-\ell/2}`$ is bounded. In simple diagonal type with $`j\ge3`$ the subdegree is at most $`j|T|=O(\sqrt b)`$ since $`b=|T|^{j-1}`$. The torsor cases already give at least $`1/4`$, the seven-cycle case gives $`1/4`$, and polynomial order or large classical rank gives at least $`1/2`$ up to logarithms. Hence in these cases $`\log M\gg n^{1/4}/(\log(3n))^C`$. [Primitive actions and estimates](reduction-to-natural-alternating-blocks.md).

In the natural cases a pair in a block yields $`\log M\gg\sqrt t/(\log(3n))^{106}`$. If $`t\ge b`$ this gives the quarter power. If $`t<b`$ and $`b\ge8`$, then $`t!<|A_b|`$ and the subdirect argument applies without a measure ceiling. A linked pair of blocks gives $`\log M\gg\sqrt{n/t}/(\log(3n))^{106}`$, again reaching the quarter power because $`t^2<r\le n`$. In the independent case $`D\ge(b!/2)^t`$ gives $`b\le C D^{1/r}`$.

Fix an integer $`k\ge\max(2,1/\varepsilon)`$. If the block rank is below $`k`$, its size is bounded in terms of $`k`$ by the integral lattice argument. A pair then gives $`\log M\gg_k\sqrt n/(\log(3n))^{106}`$, which also handles bounded $`b`$ directly. Otherwise choose $`k`$ independent labels in the block. The field degree of a lift is at most $`2^k t b^k`$. The height theorem gives $`\log M\gg_k t^{1-1/k}/(\log(3n))^{C_k}`$. Using $`t=r/b\ge c r/D^{1/r}`$ proves (2), with constants adjusted if $`r/D^{1/r}<1`$. Bounded degrees, including the case of just one conjugate line, are absorbed by the positive fixed-degree gap.

## A subfield restriction for both sign cases

Schinzel's geometric-mean bound for polynomials over totally real and CM fields gives the following field-theoretic consequence in every degree. [Schinzel, Theorem 72, Section 6.1](https://doi.org/10.1017/CBO9780511542916). Let $`E_1=\mathbb Q(\alpha)`$ for a nontorsion reciprocal unit and let $`\iota`$ be the automorphism sending $`\alpha`$ to $`\alpha^{-1}`$. For any totally real or CM subfield $`K\subseteq E_1`$, write $`j`$ for its canonical conjugation (the identity in the totally real case) and $`\varphi=(1+\sqrt5)/2`$. Then
```math
 \iota|_K\ne j\quad\Longrightarrow\quad M(\alpha)\ge\varphi^{[K:\mathbb Q]/2}.
```
The hypothesis includes $`\iota(K)\ne K`$. Thus below $`\varphi`$ the reciprocal involution preserves every such subfield and restricts to its canonical conjugation. In particular, the coherent half field of degree $`2t`$ cannot be totally real below $`\varphi^t`$. If it is CM at such measures, its involution exchanging the halves must be CM conjugation. If any conjugate of $`\alpha`$ already lies on the unit circle, the subfield compatibility holds at all measures: at that embedding $`\iota`$ is ordinary complex conjugation on the embedded root field.

Take the minimal polynomial $`f`$ over $`K`$. It is monic, integral, and has unit constant term $`a`$. The product of its conjugate Mahler measures equals $`M(\alpha)`$ because $`K(\alpha)=E_1`$. If $`a`$ is nontorsion, $`a j(a)`$ is a totally positive nontorsion unit and its square root is totally real with absolute logarithmic height $`h_W(a)`$, since $`|\sigma(aj(a))|=|\sigma(a)|^2`$. Schinzel's totally real bound gives $`h_W(a)\ge(\log\varphi)/2`$. Multiplying $`\max(1,|\sigma(a)|)\le M(f^\sigma)`$ proves the estimate. [Schinzel, *On the product of the conjugates outside the unit circle of an algebraic number*](https://doi.org/10.4064/aa-24-4-385-399).

If $`a`$ is torsion, put $`g(X)=aX^{\deg f} f^j(1/X)`$. It is monic and has the same constant term as $`f`$. If $`g=f`$, sending the coefficients of $`K[X]/(f)`$ by $`j`$ and the residue of $`X`$ to its inverse defines a field automorphism: $`f^j(\alpha^{-1})=0`$ and the map is its own inverse. This automorphism is $`\iota`$ because $`\alpha`$ generates $`E_1`$ over $`\mathbb Q`$.

Otherwise the first nonconstant term of $`g/f`$ is $`\delta X^l`$ for a nonzero algebraic integer $`\delta`$, since $`a`$ is a unit. Canonical conjugation commutes with every embedding of $`K`$. The two-Blaschke-product estimate gives $`|\sigma(\delta)|\le2(M_\sigma-M_\sigma^{-1})`$ for $`M_\sigma=M(f^\sigma)`$: it uses unit modulus of the constant term and the normalized conjugate reversal at each embedding. [Coefficient estimate](orientation-fields-and-signed-conjugates.md#the-orientation-field-and-its-real-quadratic-gap). Multiplication and concavity of $`\log\sinh u`$ yield
```math
1\le |N_{K/\mathbb Q}\delta|\le
 \left(4\sinh\left(\frac{\log M(\alpha)}{[K:\mathbb Q]}\right)\right)^{[K:\mathbb Q]} .
```
This gives the claimed bound since $`\mathop{\mathrm{arsinh}}(1/4)>(\log\varphi)/2`$.
