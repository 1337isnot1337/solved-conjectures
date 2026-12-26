# Trace splitting fields after adjoining all CM fields

Let $`C=\mathbb Q^{\mathrm{tr}}(i)`$ be the compositum of all totally real and CM number fields in a fixed algebraic closure in $`\mathbb C`$. Write $`\mathbb Q^{\mathrm{sol}}`$ for the maximal solvable extension of $`\mathbb Q`$. There exists an absolute $`\epsilon>0`$ such that every nontorsion algebraic unit in $`C\mathbb Q^{\mathrm{sol}}`$ has Mahler measure at least $`1+\epsilon`$. In every degree, the Salem numbers in this field are exactly the Salem numbers solvable by radicals over $`\mathbb Q`$.

The field descent works for an arbitrary normal algebraic extension $`T/\mathbb Q`$. Fix a measure ceiling $`B`$. For every sufficiently large-degree reduced reciprocal unit $`\alpha`$ with $`M(\alpha)\le B`$,
```math
 \alpha\in CT\quad\Longrightarrow\quad
 \text{the splitting field of }\alpha+\alpha^{-1}\text{ over }\mathbb Q
 \text{ is contained in }T.                                      \tag{1}
```
For a Salem number of degree at least six, (1) holds at every measure. Here reduced means that distinct conjugates have nontorsion quotient. The absolute gap uses the [alternating-block theorem](independent-alternating-actions-on-all-blocks.md) for reduced bounded-measure inputs. A separate tuple-height inequality below applies to arbitrary algebraic units.

## Removing the CM field from a comparison

On any finite normal CM or totally real field, ordinary complex conjugation $`c`$ is central. Conversely, if $`c`$ is central in the group of a finite normal field, its fixed field is totally real. If $`c`$ is nontrivial, this makes the normal field CM. Every CM field lies in $`C`$: for $`x`$ in it, $`x+\bar x`$ and $`(x-\bar x)/i`$ are totally real. These facts also show that $`C/\mathbb Q`$ is normal and that $`c`$ is central on $`C`$. In a finite normal extension $`L/\mathbb Q`$ with group $`G`$, put
```math
 N=\langle [c,g]:g\in G\rangle^{G}.
```
The superscript denotes normal closure in $`G`$. Then $`L^N=L\cap C`$.

For every normal $`T/\mathbb Q`$ with $`L\subset CT`$, the fixed field $`L^{C_G(N)}`$ of the centralizer of $`N`$ lies in $`T`$. Indeed choose finite normal $`C_0\subset C`$ and $`T_0\subset T`$ with $`L\subset C_0T_0`$. In the Galois group of this compositum, viewed inside the product of the two factor groups, all commutators with $`c`$ have trivial first coordinate. Their normal closure maps onto $`N`$. The subgroup fixing $`T_0`$ has trivial second coordinate and centralizes that normal closure. Restriction to $`L`$ therefore proves the inclusion.

## The relative group in every signature

Take $`L`$ to be the normal closure of $`\mathbb Q(\alpha)`$, and put $`n=\deg(\alpha)/2`$. The $`n`$ inverse pairs have distinct trace labels. Let $`H`$ be their permutation group and $`K`$ their splitting field. For sufficiently large $`n`$ at fixed $`B`$, there are $`k`$ blocks of size $`b=n/k`$, with
```math
 D=A_b^k\ \subseteq H\ \subseteq S_b\wr S_k,\qquad
 k=O_B((\log(3n))^{26}).
```
The factors act naturally and independently. Their product is normal in $`H`$. Its centralizer on the labels is trivial, since a centralizing permutation must preserve each simple factor's support and commute with its natural alternating action there. Every nontrivial subgroup of $`D`$ normal in $`H`$ contains all of $`D`$, by simplicity and block transitivity. We also use that the number of real roots is $`O_B(\sqrt{n\log(3n)})`$. [Independent block actions and real-root estimate](independent-alternating-actions-on-all-blocks.md). [Block-count estimate from Pontreau's two-height bound](prime-density-separating-bounded-reciprocal-measures.md).

If a trace is nonreal, $`c`$ moves a label and fails to commute with some element of $`D`$. Lift that element to $`G`$. Its commutator with $`c`$ projects to a nonidentity element of $`D`$. Thus the image of $`N`$ in $`H`$ contains $`D`$ and $`C_G(N)`$ fixes every trace label.

If all traces are real, each inverse pair is real or lies on the unit circle. There is at least one real pair by Kronecker's theorem. For sufficiently large $`n`$ there are fewer than $`b`$ real pairs, so a block contains both kinds. Here $`c`$ is a pure sign change, fixing each real root and inverting each compact root. A three-cycle within that block can move a mixed triple of signs. The difference of the original sign vector and its translate flips exactly two labels, regardless of the signs of the chosen lift of the three-cycle. Consequently $`N`$ contains all even flips in each block, by the independent alternating actions and block transitivity. A permutation commuting with these flips fixes every two-element subset in each block, hence every label. This proves (1). In this case $`N`$ itself is elementary abelian and $`L^{C_G(N)}=K`$.

In both cases the degree remaining after the full CM base change satisfies
```math
 v_2([LC:C])\ge
 \begin{cases}
 k(b-1-s_2(b)),&\text{some trace nonreal},
 \\ n-k,&\text{all traces real},
 \end{cases}
 \qquad v_2([LC:C])\ge n-O_B((\log(3n))^{27}),                 \tag{2}
```
where $`s_2(b)`$ counts the ones in the binary expansion. The first bound uses $`v_2(|A_b|)=b-s_2(b)-1`$. There is also an elementary abelian section of the relative Galois group of rank at least $`2k\lfloor b/4\rfloor`$ in the first case by taking the Klein four group on each disjoint quartet in each alternating factor of its quotient. The second case gives an elementary abelian subgroup of rank $`n-k`$.

If every finite quotient of $`\mathrm{Gal}(T/\mathbb Q)`$ has alternating simple composition factors of bounded degree, (1) precludes reduced reciprocal units of bounded measure and unbounded degree in $`CT`$. Otherwise their trace groups, quotients of that Galois group, have composition factor $`A_b`$ with $`b\to\infty`$. A nontorsion unit in $`CT`$ admits norm descent to a reduced unit there of positive, no greater logarithmic measure. A sequence tending to measure one has reduced degree tending to infinity by Northcott and is eventually reciprocal by Smyth's nonreciprocal gap. This gives a uniform gap for each fixed bound on the alternating degrees, including $`T=\mathbb Q^{\mathrm{sol}}`$. An irreducible integer factor of Mahler measure strictly between one and two is a monic unit polynomial up to sign, upon excluding monomials. The same descent and (2) give a uniform gap when $`v_2([LC:C])`$ is bounded for the original normal closures. [Norm descent inside the original splitting field](mahler-gap-for-solvable-splitting-fields.md#descent-to-a-unit-without-torsion-quotients). [Smyth's nonreciprocal measure theorem](https://doi.org/10.1112/blms/3.2.169).

## Exact intersections for real trace fields

There is an exact version for real trace fields in any degree. Let $`R`$ be the nonempty proper subset of real inverse pairs. Two labels lie in the same class if the sum modulo two of their indicators in $`gR`$ is constant as $`g`$ ranges over $`H`$. These classes are the equal-coordinate-character classes of $`N`$, since $`N`$ is the pure sign group spanned by the differences of the translated real-set indicators. An element centralizes $`N`$ precisely when its label permutation preserves each class setwise. Therefore $`T`$ contains the splitting field for the induced action on the classes, with no measure hypothesis. In a primitive label action of degree at least three the classes must be singletons. Otherwise every difference of real-set indicators would be constant on all labels, and the translates of $`R`$ would be just $`R`$ and its complement. Transitivity would then give a nontrivial two-block system.

The CM intersection itself has a real-signature formula. View $`R`$ as a binary vector, and put $`U=\mathrm{span}_{\mathbb F_2}\{gR+R:g\in H\}`$. For all-real traces,
```math
 [LC:C]=2^{\dim U},\qquad
 L\cap C=K\left(\prod_{i\in S}(\alpha_i-\alpha_i^{-1}):1_S\in U^\perp\right),   \tag{RS}
```
where $`\alpha_i`$ is one root of each pair. Indeed $`N=U`$. The sign group $`W=\mathrm{Gal}(L/K)`$ acts on the product indexed by $`S`$ through the binary character $`w\mapsto(-1)^{w\cdot 1_S}`$. All characters of $`W/U`$ extend to the ambient binary space modulo $`U`$, and the displayed nonzero products supply all their eigenvectors. Their common stabilizer in $`W`$ is $`U`$, giving (RS).

For a Salem number of degree $`2n`$, complex conjugations flip every label except one. All omitted labels occur by transitivity. Thus $`N`$ is exactly the even sign group because its generators are the two-label differences, and this even subgroup is normal in the signed permutation group. For $`n\ge3`$ the centralizer fixes all labels, giving (1) and the exact equality $`v_2([LC:C])=n-1`$. If $`T=\mathbb Q^{\mathrm{sol}}`$, its trace splitting field is solvable and the full splitting field is elementary abelian of exponent two over the trace splitting field. Quartic Salem splitting groups lie in $`C_2\wr S_2`$ and are also solvable. This proves the stated equality of Salem sets. The exact relative degree shows why the order inequality in (2) alone leaves the unrestricted Salem infimum open.

In particular, for any Salem number,
```math
 L\cap C=K(\Delta),\qquad
 \Delta=\prod_i(\alpha_i-\alpha_i^{-1}),\qquad
 \Delta^2=(-1)^n P(1)P(-1).
```
Its real part $`L\cap\mathbb Q^{\mathrm{tr}}`$ is $`K(\Delta)`$ for odd $`n`$ and $`K`$ for even $`n`$, since the sign of $`\Delta^2`$ is $`(-1)^{n-1}`$. The native elementary abelian extension over $`K`$ and its possible ranks are described by [Christopoulos and McKee](https://doi.org/10.1017/S0305004109990284).

For Lehmer's degree-ten polynomial the trace polynomial is $`Q=t^5+t^4-5t^3-5t^2+4t+3`$. Here $`Q(2)Q(-2)=1`$, so its full CM intersection is its trace splitting field. Modulo two the trace quintic is irreducible. Modulo five its two irreducible factors are $`t^2+3t+4`$ and $`t^3+3t^2+2t+2`$. The trace group therefore contains a five-cycle and an element whose cube is a transposition. The conjugates of the transposition under the five-cycle connect all five letters and generate $`S_5`$. In particular Lehmer's number itself lies outside $`C\mathbb Q^{\mathrm{sol}}`$.

## Exact simultaneous inversion for small units

Write $`h_W`$ for logarithmic Weil height and $`\varphi=(1+\sqrt5)/2`$. For a finite tuple $`A=(a_1,\dots,a_s)`$ of algebraic units let $`d=[C(A):C]`$. If
```math
 \max_j h_W(a_j)<\frac{\log\varphi}{2d^2},                     \tag{3}
```
there is a single automorphism of $`\overline{\mathbb Q}`$ restricting to $`c`$ on $`C`$ and taking every $`a_j`$ to $`a_j^{-1}`$. In particular, for a tuple chosen from the rational conjugates of a degree-$`m`$ unit of logarithmic measure $`H>0`$, this holds whenever $`d^2<m\log\varphi/(2H)`$. The number of coordinates is arbitrary.

Let $`O`$ be the set of $`d`$ images of $`A`$ over $`C`$, and let $`O^\sharp`$ be its image under coordinatewise $`z\mapsto1/\bar z`$. The desired lift exists precisely when these two orbits coincide, since $`c`$ normalizes the group over $`C`$. If they differ, choose a rational linear form separating the finite union of points. Its two multisets of values differ; Newton identities then distinguish two power sums by degree $`d`$. The multinomial expansion supplies a monomial $`z^\nu`$ of total degree at most $`d`$ for which
```math
 \Delta=\sum_{z\in O} z^\nu-\overline{\sum_{z\in O}z^{-\nu}}\ne0 .
```
Both sums inside the difference are algebraic integers in $`C`$. Take a finite normal CM or totally real subfield containing them and average over all its embeddings, extending each embedding to a normal closure containing the tuple. Conjugation commutes on the two sums. With $`w_z=\sigma(z^\nu)`$, at each embedding,
```math
 |\sigma\Delta|\le \sum_{z\in O}|w_z-1/\overline{w_z}|
 \le 2\sinh\left(\sum_{z\in O}|\log|w_z||\right).
```
The last step uses superadditivity of $`\sinh`$ on the nonnegative half-line. The mean of $`\log|\sigma\Delta|`$ is nonnegative by the nonzero integral norm. Average over all extensions with equal weight. Each monomial value is a rational conjugate of $`\beta=A^\nu`$ and is a unit, so the mean of the sum inside $`\sinh`$ is $`2d h_W(\beta)`$, with all multiplicities retained. Concavity of $`\log\sinh`$ now gives $`1\le2\sinh(2d h_W(\beta))`$. Together with $`h_W(\beta)\le d\max_j h_W(a_j)`$ and $`\sinh(\log\varphi)=1/2`$, this proves (3).

If $`E/C`$ is finite of degree $`d`$, one lift inverts all units of $`E`$ satisfying (3) at once. Every finite subset satisfies the tuple criterion, and the required closed subsets of the compact coset of lifts of $`c`$ have the finite intersection property. Restriction gives a unique involution of the field these units generate over $`C`$, since its values on all generators are prescribed. When $`E/\mathbb Q`$ is normal the field generated this way is normal and the involution is central, since the full set of small units is Galois-stable and $`c`$ is central on $`C`$.

For a single polynomial the stronger degree-linear normalization follows directly from Schinzel's Theorem 72. In its one-variable form, for $`f`$ over a totally real or CM number field $`F`$ with $`f(0)\ne0`$, if $`X^{\deg f}\overline{f(1/\bar X)}`$ is not a scalar multiple of $`f(X)`$, the product of its Mahler measures over embeddings of $`F`$ is at least $`\varphi^{[F:\mathbb Q]/2}N(\mathrm{cont}(f))`$. Here conjugation in the displayed reversed polynomial means conjugation on the coefficients, after formally reversing their order. The content ideal for a monic integral factor is the full ring. [Schinzel, Chapter 6, Theorem 72](https://www.cambridge.org/core/books/abs/polynomials-with-special-regard-to-reducibility/polynomials-over-a-kroneckerian-field/05198395486899EAAFAF13AABC5933AF). [One-variable statement, Theorem 1.2](https://edoc.unibas.ch/615/1/DissB_7940.pdf#page=17).

For a reciprocal irreducible rational unit polynomial $`P`$, its $`k`$ irreducible factors over $`C`$ are Galois conjugate. Choose finite normal $`F\subset C`$ containing their coefficients. Monic conjugate-reversal commutes with Galois on these factors. If one is moved, all are moved and $`k`$ is even. Applying Schinzel to one factor, each conjugate factor occurs $`[F:\mathbb Q]/k`$ times in the product, giving $`M(P)\ge\varphi^{k/2}\ge\varphi`$. Below $`\varphi`$ every such factor is therefore self-inversive. Over $`\mathbb Q^{\mathrm{tr}}`$ every irreducible factor is reciprocal, so each trace factor there has irreducible reciprocal lift. A lift of $`c`$ sends a chosen root $`\alpha`$ to $`\alpha^{-1}`$; it simultaneously inverts $`\zeta\alpha^j`$ for every root of unity $`\zeta`$ and integer $`j`$.

The same one-factor theorem gives $`d_\beta h_W(\beta)\ge(\log\varphi)/2`$ if the minimal polynomial of a unit $`\beta`$ over $`C`$ is not self-inversive, where $`d_\beta=[C(\beta):C]`$. For example, let $`E/\mathbb Q`$ be normal with $`[E:C]=d`$ odd. An off-circle rational conjugate $`u`$ of any nontorsion unit in $`E`$ gives a real positive unit $`\beta=u\bar u\ne1`$. No member of the odd-order group over $`C`$ exchanges $`\beta`$ with $`\beta^{-1}`$; such an element would have even order. Consequently $`h_W(u)\ge(\log\varphi)/(4d)`$. These are bounds for algebraic units. Small-height nontorsion elements of $`C`$ on the unit circle can occur with finite-place denominators. [Pottmeyer, height bounds in finite extensions of the totally real field](https://jtnb.centre-mersenne.org/articles/10.5802/jtnb.961/).

For Salem conjugates, any tuple supported on a proper subset of inverse pairs can be simultaneously inverted over $`c`$ by using an omitted coordinate to make the required sign adjustment even. The complete tuple needs the odd flip at the real pair, so it fails this simultaneous condition and has relative degree $`2^{n-1}`$. Thus the small-tuple condition already holds on all proper subsets here; the substantive Salem restriction in this note is the exact descent (1) for the ambient field.
