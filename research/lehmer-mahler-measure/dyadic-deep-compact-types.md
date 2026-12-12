# Deep dyadic compact types and their exact quadratic weights

For an honest integral dyadic Weil action, the compact types of depth at least seven have zero-vector weights given by four explicit quadratic probabilities. Every positive coefficient eigenvalue in this range is at least $`2^{-4a-1}`$ when the quadratic module has level dividing $`2^a`$.

The [low-type continuation](dyadic-integral-compact-gap.md) completes the compact gap under the same honest integral hypotheses. Individually genuine Fourier pieces, their mixed-vector comparison, the original determinant cost and the curve-source norm remain separate. No complete dyadic Rallis estimate or Mahler gap is asserted.

## 1. Double cosets and multiplicity-freeness

Write

```math
\begin{aligned}
 K&=\mathrm{SL}_2(\mathbb Z_2),\qquad
 H_j=\ker(K\longrightarrow\mathrm{SL}_2(\mathbb Z/2^j)),
 \\ I_j&=K_0(2^j),\qquad
 w=\begin{pmatrix}0&-1\\1&0\end{pmatrix}.
\end{aligned}
```

Fix a real quadratic character $`\eta`$ of $`\mathbb Z_2^\times`$, possibly trivial, of conductor dividing eight. For $`j\ge3`$, view it on $`I_j`$ through the upper-left entry and give $`F_j=\mathrm{Ind}_{I_j}^K\eta`$ its unit coset basis. Then
$`N_j=\dim F_j=3\cdot2^{j-1}`$. The normalized pullback embeds $`F_{j-1}`$ isometrically in $`F_j`$ for $`j\ge4`$.

For $`j\ge5`$, the $`\eta`$-Hecke algebra is commutative of dimension $`4j-12`$. Consequently

```math
F_j\text{ is multiplicity-free with exactly }4j-12
\text{ irreducibles},\qquad j\ge5.
\tag{DT1}
```

The projective charts give double-coset representatives $`1,w`$ and lower unipotents $`\bar n(z)`$ with $`v_2(z)=t\in\{1,\ldots,j-1\}`$. The $`I_j`$ action on $`z\bmod2^j`$ is

```math
z\longmapsto
\frac{\alpha^{-2}z}{1+(\beta/\alpha)z}.
```

For fixed $`t`$, the unit ratios are the product of the squares of odd units and $`1+2^t\mathbb Z_2`$, reduced modulo $`2^{j-t}`$. The squares are exactly $`1+8\mathbb Z_2`$. Thus the orbits are labeled by units modulo $`2^{\min(t,j-t,3)}`$, with
$`2^{\min(t,j-t,3)-1}`$ orbits. Conversely every such ratio is realized by a diagonal unit and an upper unipotent.

For $`j\ge5`$, their sum with the two outer cells is $`4j-12`$: at $`j=5`$ the interior counts are $`1,2,2,1`$; for $`j\ge6`$ they are $`1,2`$, then $`j-5`$ copies of $`4`$, then $`2,1`$.

Every cell supports its $`\eta`$-biequivariant function. For $`g=\bar n(z)`$, compatibility compares $`\eta(\alpha)`$ and $`\eta(\alpha+\beta z)`$. If $`t\ge3`$, the arguments agree modulo eight. If $`t<3`$, the condition $`g^{-1}ig\in I_j`$ gives

```math
(\delta-\alpha)-\beta z\equiv0\pmod{2^{j-t}}.
```

Multiplying by $`\alpha`$ and using $`\alpha\delta\equiv1\bmod2^j`$ yields
$`1-\alpha^2-\alpha\beta z\equiv0\bmod2^{j-t}`$. Here $`j-t\ge3`$ and $`\alpha^2\equiv1\bmod8`$, so $`\beta z\equiv0\bmod8`$. Compatibility follows. On the $`w`$ cell, diagonal inversion preserves a quadratic character.

The anti-involution

```math
\theta\begin{pmatrix}\alpha&\beta\\\gamma&\delta\end{pmatrix}
 =\begin{pmatrix}\delta&\beta\\\gamma&\alpha\end{pmatrix}
```

preserves $`I_j`$ and $`\eta`$, and fixes all displayed representatives. It fixes every biequivariant function while reversing convolution, so the algebra is commutative. Finite unitary decomposition identifies its matrix-block sizes with the multiplicities, proving DT1. The same argument proves multiplicity-freeness for $`j=3,4`$: unsupported cells carry only the zero function. Only the dimension formula requires $`j\ge5`$. This is the dyadic version of the [compact anti-involution argument](quadratic-compact-hecke-spectrum.md#3-an-anti-involution-fixes-the-entire-algebra).

## 2. Four deep types and the dyadic collision

For $`j\ge7`$, let $`V_j=F_j\ominus F_{j-1}`$. It has exactly four irreducible summands, distinguished by four $`K`$-orbits of characters of $`H_{j-3}/H_j`$:

```math
V_j\text{ has four new types},\qquad j\ge7.
\tag{DT2}
```

For $`j\ge6`$, the map $`1+2^{j-3}X\mapsto X\bmod8`$ identifies this quotient with the additive group $`\mathfrak{sl}_2(\mathbb Z/8)`$. Multiplication is additive and the determinant condition is trace zero modulo eight. Every traceless class lifts: choose the first row and lower-left entry and solve the determinant-one equation for the lower-right entry, since the first diagonal entry is a unit.

For a primitive vector $`v\bmod4`$, set

```math
L_v(X)=\det(v,Xv)\pmod8.
```

For $`v=(x,y)`$ and $`X=\left(\begin{smallmatrix}a&b\\c&-a\end{smallmatrix}\right)`$ this equals
$`cx^2-2axy-by^2`$. Changing $`v`$ by $`4h`$ leaves it unchanged modulo eight. Multiplication of $`v`$ by an odd unit also leaves it unchanged, since every such square is one modulo eight. Therefore $`L_v`$ depends on
$`[v]\in\mathbb P^1(\mathbb Z/4)`$, a set of six points.

The 24 functionals $`\alpha L_v`$, for $`\alpha\in(\mathbb Z/8)^\times`$, are distinct. In the chart $`v=(1,z)`$, $`z\bmod4`$, the coefficient of $`c`$ is $`\alpha`$, while the pair $`(-2\alpha z,-\alpha z^2)`$ determines $`z\bmod4`$. In the remaining chart $`v=(x,1)`$, $`x`$ even modulo four, the coefficient of $`b`$ is $`-\alpha`$ and that of $`c`$ is even. This also separates the two charts. A determinant-one basis change sends $`L_v`$ to $`L_{gv}`$, so each fixed $`\alpha`$ gives an orbit of six, and these are the four orbits.

To locate them in $`V_j`$, use the eight-point fibers of

```math
\mathbb P^1(\mathbb Z/2^j)
\longrightarrow\mathbb P^1(\mathbb Z/2^{j-3}).
```

The group $`H_{j-3}`$ acts by translations with infinitesimal polynomial $`c-2az-bz^2`$ in the $`(1,z)`$ chart, or $`b+2ax-cx^2`$ in the other chart. The correcting matrices lie in $`H_{j-3}`$, so the inducing character contributes no phase because $`j-3\ge4`$. The fiber Fourier modes surviving in $`V_j`$ are exactly the four odd frequencies. They give $`\alpha L_v`$, up to a simultaneous sign in the second chart, and every such character occurs. In particular $`v`$ and $`v+4h`$ yield the same character; no nondegenerate trace-pairing identification is assumed.

An irreducible finite representation restricted to a normal abelian subgroup is supported on one orbit of characters: the sum over any one orbit is invariant, hence is either zero or the whole irreducible. DT1 supplies exactly four new irreducibles and all four orbits occur, so one irreducible corresponds to each orbit. Older types are trivial on $`H_{j-1}`$, whereas the displayed primitive characters are not. The projector onto each new type is consequently the sum of the character projectors in its orbit on all of $`F_j`$.

Those projectors preserve each projective fiber modulo $`2^{j-3}`$, hence each fiber modulo two. In their natural copies inside $`F_a`$, $`a\ge j`$, first average $`H_j`$ to $`F_j`$ and then apply the character projectors. Both operations preserve fibers modulo two:

```math
\text{every deep-type projector preserves projective residue fibers}.
\tag{DT3}
```

## 3. Actual zero-vector weights

Let $`D`$ be a nondegenerate finite quadratic two-group with values in
$`2^{-a}\mathbb Z_2/\mathbb Z_2`$, $`a\ge3`$. Assume its unitary finite Weil action $`\rho`$ is honest on $`K`$, and its unit zero vector $`e`$ has the $`I_a`$-character $`\eta`$ above. These are explicit hypotheses; an individually odd metaplectic piece is not covered. Its cyclic module $`C=\mathrm{span}\rho(K)e`$ is a multiplicity-free quotient of $`F_a`$.

For $`7\le j\le a`$, let $`v_j=P_{H_j}e`$. Gauss elimination inside $`H_j`$ expresses this as the average of $`\rho(\bar n(2^ju))e`$ over $`u\in\mathbb Z_2`$: its upper and diagonal factors fix $`e`$, since $`\eta`$ is trivial on $`1+2^j\mathbb Z_2`$. The normalized finite Fourier generator and upper action by $`\psi(tq)`$ give

```math
\langle\rho(\bar n(2^{j-3}u))v_j,v_j\rangle
 =|D|^{-1}\sum_{\substack{x\in D\\2^jq(x)\ {\rm integral}}}
     \psi(-2^{j-3}u q(x)).
\tag{DT4}
```

The sign corresponds to the displayed $`w`$ and only permutes the odd labels below. One can also obtain DT4 by averaging the lower-unipotent Gauss coefficient over its parameter in $`2^j\mathbb Z_2`$. Normality and idempotence justify using $`v_j`$ in both slots.

Normality preserves the $`I_a`$ character under projection. The identity $`I_j=H_jI_a`$ then makes $`v_j`$ an $`I_j`$-character vector, since the character is trivial on $`H_j\cap I_j`$. Its invariance under upper unipotents and its diagonal character force an occurring primitive character to vanish on the upper and diagonal directions in $`H_{j-3}/H_j`$. In the list $`\alpha L_v`$, both coefficients vanish only at $`[v]=(1,0)`$: in the first chart the conditions are $`z^2=0`$ and $`2z=0\bmod8`$, hence $`z=0\bmod4`$; the other chart has odd upper coefficient.

Thus each deep type has only its one lower-unipotent character on this vector. Fourier inversion of DT4 gives its exact projection weight

```math
\|e_\tau\|^2
 =\Pr_{x\in D}
  [\,2^jq(x)\text{ is integral and }2^jq(x)\equiv r\pmod8\,],
\qquad r\in\{1,3,5,7\}.
\tag{DT5}
```

This is independent of the representative of $`q(x)`$ since $`j\ge7`$. These are the four congruences of exact denominator $`2^j`$. An absent type has weight zero. For every present type the set is nonempty, so the [DP quadratic-fiber bound](dyadic-quadratic-fiber-bound.md#5-finite-quadratic-two-groups-and-the-remaining-weight-problem) gives $`\|e_\tau\|^2\ge2^{-3a}`$.

For any matching unitary compact source, [Schur averaging](interior-anchor-rallis-gap.md#1-a-coefficient-spectrum-lemma-for-a-finite-orbit) gives the coefficient eigenvalue $`\|e_\tau\|^2/\dim\tau`$, rank one on each matching irreducible copy with all multiplicities retained. Since $`\dim\tau\le N_a<2^{a+1}`$,

```math
\text{every positive deep-type coefficient eigenvalue}
\ \ge2^{-4a-1}.
\tag{DT6}
```

This argument addresses depths at least seven. The [low-type continuation](dyadic-integral-compact-gap.md#7-consequence-and-exact-remaining-scope) treats the remaining types without identifying their weights with these four primitive fibers. Neither note identifies a mixed genuinely metaplectic compact frame with an honest integral zero-vector frame.

## Written-proof review

The tensor and three-flow researchers independently read and passed the complete actual DT1--DT6 proof, including the double cosets, character compatibility, dyadic character collisions, four new types, exact probabilities and normalization. The tensor reviewer checked the $`I_j=H_jI_a`$ precision; the three-flow reviewer checked it and the small-level anti-involution clarification. The author reread the complete proof. The imported DP probability lemma and compact Weil/Schur conventions were separately reviewed.

The coordinating and three-flow researchers also independently read and passed the complete saved proof and its navigation changes. Exact saved-file hashes and all local dependency targets were checked. No numerical test, genuine-piece gap or global period bound is claimed.
