# Recovering small reciprocal units from Frobenius spectra

For a Salem field $`E\subset\mathbb R`$ of degree $`2n`$, $`n\ge2`$, let $`F`$ be its degree-$`n`$ trace field. Both real embeddings of $`E`$ have the same image in $`\mathbb R`$. Let $`r_K(p)`$ count degree-one primes over an unramified rational prime $`p`$ in a field $`K`$. The signed integer
```math
                          X_E(p)=r_E(p)-r_F(p)
```
at a density-one set of rational primes uniquely determines the embedded real field $`E`$ and hence its primitive norm-one logarithmic period. In particular the relative zeta function $`\zeta_E(s)/\zeta_F(s)`$, given as a function, determines that period. Its value at one enters a formula for the product of the period with a class number.

Even the **unsigned** values $`X_E(p)^2`$ determine the embedded trace field in every Salem degree. They can be read from the ordinary unmarked spectra of the positive conjugacy-averaged Frobenius operator. For any fixed measure ceiling and sufficiently large degree, those unsigned data also determine the primitive period uniquely among Salem fields with period below that ceiling in logarithmic units. More quantitatively, two distinct such periods of the same large degree differ in their positive spectra on a set of primes of density at least a reciprocal power of the logarithm of the degree. For primitive trace actions this density has an absolute positive lower bound. These assertions concern exact labeled prime data for a fixed field. [Frobenius operator, arithmetic local traces and period normalization](residue-embeddings-and-the-spectrum-of-reciprocal-units.md).

## Isolating the real pair with complex conjugation

Work in a common normal closure inside $`\mathbb C`$ and let $`c`$ be ordinary complex conjugation. In the permutation space on the root embeddings, even functions under inversion give the permutation space on the trace embeddings. Odd functions give a signed permutation representation $`\rho`$ on $`n`$ coordinate lines, with character $`\chi`$. At unramified primes $`X_E(p)=\chi(\mathrm{Frob}_p)`$. Conjugating $`c`$ gives sign changes reversing all coordinates except any one chosen coordinate. Products give every even sign change, and all sign changes when $`n`$ is even. Their characters distinguish the odd coordinate lines, including at $`n=2`$. Thus $`\rho`$ is irreducible. [Salem sign action](https://pure.royalholloway.ac.uk/ws/files/4543610/SalemGaloispsp.pdf).

Orient the real coordinate by the real Salem root $`\alpha>1`$ and put $`t=\alpha+\alpha^{-1}`$. Complex conjugation fixes that vector and negates all the other coordinate vectors. Therefore $`(I+\rho(c))/2`$ projects onto precisely the real coordinate line. For every element $`g`$ of the common Galois group,
```math
 \frac{\chi(g)+\chi(gc)}2
 =\begin{cases}
       1 & g\alpha=\alpha,
   \\ -1 & g\alpha=\alpha^{-1},
   \\  0 & gt\ne t .
   \end{cases}
 \tag{1}
```
This is the diagonal coefficient of the signed permutation at that coordinate. If the signed prime data agree for two fields outside a density-zero set, Chebotarev makes their characters identical on the common group. Applying (1) gives the same root stabilizer, so their embedded real fields coincide. The coefficient of $`p^{-s}`$ in the absolutely convergent logarithm of the relative zeta function for real $`s>1`$ is exactly $`X_E(p)`$, proving the function assertion. [Chebotarev density theorem](https://math.mit.edu/classes/18.785/2021fa/LectureNotes28.pdf).

There is also an unsigned section. The commutator $`cgcg^{-1}`$ is the identity if $`gt=t`$, and reverses exactly two coordinates otherwise. Hence
```math
 \chi(cgcg^{-1})^2
   =\begin{cases}n^2 & gt=t,\\(n-4)^2 & gt\ne t.\end{cases}
 \tag{2}
```
The two answers are distinct for $`n\ge3`$. Equality of squared characters on the common group determines $`n`$ by evaluation at the identity and determines the trace stabilizer by (2). Chebotarev again transfers this to primes. For $`n=2`$ the two-coordinate reversal is central and (2) has equal answers.

Let $`T_p`$ denote the average of global conjugates of the unramified Frobenius permutation. Every eigenvalue of $`T_p^*T_p`$ lies in $`[0,1]`$. On the odd space it is $`X_E(p)^2/n^2`$ with multiplicity at least $`n`$ in the full spectrum. The even space has dimension $`n`$ and contains the constant eigenvector of eigenvalue one. Thus if there is an eigenvalue different from one of multiplicity at least $`n`$, it is uniquely the odd value. In all other cases the odd value is one. This recovers the squared character from the unmarked spectrum.

In fact even the binary event $`T_p^*T_p=I`$ determines the Salem trace field for $`n\ge3`$. A conjugacy average of permutations has normalized squared Hilbert–Schmidt norm one exactly when the summands are identical. This follows by expanding the mean squared distance from a summand to the mean. Since the permutation action on all roots is faithful, the event is exactly centrality of Frobenius in the splitting group. Chebotarev therefore recovers its preimage as a subset of the common group. A sign change on two coordinates in (2) is noncentral when $`n\ge3`$: a central sign change has constant signs by transitivity of the trace labels. Evaluating this same bit on the commutators in (2) identifies the trace stabilizer.

The same binary event is $`|\chi(g)|=n`$, since the trace of an orthogonal signed permutation attains that absolute value exactly for $`I`$ or $`-I`$. These scalar matrices are precisely the center in the faithful irreducible odd action. At $`n=2`$ the splitting group is the full signed group on two coordinates, of order eight: both single sign changes occur and the labels can be exchanged. Its center has order two. The field fixed by this center is biquadratic and contains the trace field. It is not totally real since complex conjugation is a single sign change outside the center. Its unique real quadratic subfield is therefore the desired $`F`$. The completely splitting rational primes of this biquadratic field are exactly the primes giving the central bit. For $`n\ge3`$ the central quotient has order at least $`n2^{n-2}>4`$, so the quartic case can also be recognized from this field alone.

## The period bound within one unsigned data set

Two nonisomorphic Salem extensions producing the same positive spectra must consequently be quadratic over the very same real field. Let $`L_1,L_2`$ be their primitive positive logarithmic periods. The two primitive generators are multiplicatively independent: each gives a nonzero vector in the multiplicative group modulo torsion of the compositum, on which the group over $`F`$ acts by a different quadratic character. Their absolute logarithmic heights are $`L_i/(2n)`$ and their compositum has degree at most $`4n`$. The two-variable product-of-heights bound gives the uniform estimate
```math
                 L_1 L_2\ge \frac{4\cdot10^{-42}\,n}{(\log(12n))^{26}} .
 \tag{3}
```
The explicit two-variable estimate follows by squaring Pontreau’s bound for the geometric mean of the heights. One may use the higher-dimensional product theorem for any number of distinct fields over this recovered trace field, giving the product estimate in (UF4). For fixed $`B`$, two distinct periods at most $`B`$ cannot share the data once $`n`$ is sufficiently large. The same conclusion holds using only the centrality bit. Equation (3) constrains a pair of distinct extensions and supplies no degree-uniform lower bound for the sole possible short period. [Pontreau, Corollary I.1](https://www.impan.pl/shop/en/publication/transaction/download/product/82160#page=3). [Amoroso and Viada, Corollary 1.6](https://doi.org/10.4171/CMH/256). [Height and degree substitution in (UF4)](a-band-of-large-eigenvalues-for-logarithmic-unit-translates.md#primitive-periods-over-the-same-totally-real-field). [Quartic fields with identical positive spectra](salem-periods-with-the-same-positive-frobenius-statistics.md).


## How often unsigned spectra differ

Let $`E_1,E_2`$ be two Salem fields of the same trace degree $`n`$ whose unsigned characters differ, and let $`f_i`$ denote the number of trace labels fixed by a group element in the action for $`E_i`$. Average over the common Galois group, equivalently over unramified rational primes in natural density. Put $`M_i=\mathbb E[f_i^4]`$, the number of orbits on ordered quadruples of trace labels, allowing repetitions. Then
```math
 \mathop{\mathrm{dens}}\{p:X_{E_1}(p)^2\ne X_{E_2}(p)^2\}
                   \ge \frac{4}{105(M_1+M_2)} .
 \tag{4}
```
The difference $`Y=\chi_1^2-\chi_2^2`$ is a nonzero virtual character of degree zero. Its irreducible multiplicities include a positive and a negative integer. Character orthogonality gives $`\mathbb E Y^2\ge2`$. Conditional on a trace permutation fixing $`f`$ coordinates, the absolute signed trace has the law of the absolute sum of $`f`$ independent fair signs. Indeed a coset of the sign kernel projects uniformly to any proper subset; if the whole set is fixed and only even signs occur, $`n`$ is odd and simultaneous reversal preserves absolute value while exchanging parity classes. In the expansion of the eighth moment every surviving tuple of eight indices has even multiplicities and admits a pairing of equal indices. There are 105 pairings, so its expectation is at most $`105 f^4`$. Since $`|\chi_1^2-\chi_2^2|^4\le\chi_1^8+\chi_2^8`$, Cauchy–Schwarz applied to $`Y^2`$ on its support gives (4). [Signed trace distributions](residue-embeddings-and-the-spectrum-of-reciprocal-units.md#the-signed-eigenvalue-and-the-primitive-salem-period).

Suppose both periods are at most $`B`$, $`n`$ is sufficiently large depending on $`B`$, and the primitive periods differ. Their unsigned characters differ by (3). For each trace action the independent alternating-block theorem gives $`k_i\ll_B(\log(3n))^{26}`$ equal blocks, each of size at least six, and a product of independent alternating groups on these blocks. We have $`M_i\le15 k_i^3`$. Indeed one can move the first block of a quadruple to a chosen block; there are at most $`k_i^3`$ choices for the other three blocks and fifteen equality partitions of the four entries. For fixed blocks and equality partition, independent alternating actions are transitive since at most four positions are used in each block. Thus the density in (4) is at least
```math
 \frac{4}{1575(k_1^3+k_2^3)}
          \gg_B \frac1{(\log(3n))^{78}} .
```
Every one of these primes distinguishes the **unmarked** positive spectra. [Alternating-block theorem](independent-alternating-actions-on-all-blocks.md). Comparing the two prime permutations jointly improves the power to 26 and applies to trace-root parity alone. [Joint prime-density bound](prime-density-separating-bounded-reciprocal-measures.md).

When both trace groups are four-transitive, the bound improves to $`2/379`$, valid for any such pair whose squared characters differ and $`n\ge4`$. For a uniform group element the first four falling factorial moments of $`f`$ are all one, by Burnside on ordered distinct labels. For $`f`$ independent signs the eighth moment of their sum is
```math
 f+63 f(f-1)+210 f(f-1)(f-2)+105 f(f-1)(f-2)(f-3).
```
The coefficients count set partitions of eight indices into one, two, three or four blocks of even size. Hence $`\mathbb E\chi^8=379`$. Use $`4/(379+379)`$ in the same argument. In particular this applies to high-degree bounded-period fields with primitive trace action. The density conclusions do not specify how small the first distinguishing rational prime must be.


## The binary prime test in every reciprocal signature

Fix a measure ceiling and consider two reduced nontorsion reciprocal algebraic units of sufficiently large degrees. Here reduced means that no two distinct conjugates have a root of unity as their quotient. An exact descent permits this condition in the small-measure problem. Suppose the binary indicators $`T_p^*T_p=I`$ agree outside a set of primes of density zero; the two permutation spaces need not initially be of the same dimension. Then the degrees agree and one can choose conjugates $`u,v`$ and nonzero integers $`a,b`$ with
```math
                         u^a=v^b .
```
In particular the embedded fields generated by these conjugates agree. The bit therefore identifies the underlying multiplicative line among these bounded-measure inputs; different powers on that line are possible. [Exact descent](exact-mahler-measures-under-repeated-dyadic-substitution.md).

For one input let $`L`$ be its normal closure, $`G`$ its Galois group, $`K`$ the splitting field of its trace polynomial and $`H`$ the group on the inverse pairs. The indicator is centrality by the squared-distance calculation above, so the set of such primes in unramified characteristic is the set splitting completely in $`P=L^{Z(G)}`$. By Chebotarev on a common normal closure, equality up to density zero of two such splitting sets gives equality of their fields: the kernels of the two actions are conjugacy-invariant subsets of the common group and their indicators agree on every conjugacy class.

Write $`W`$ for the kernel of $`G\to H`$. It consists of sign changes and is an elementary abelian 2-group. By the alternating-block theorem, $`H`$ preserves $`k`$ blocks of common size $`m\ge7`$ and contains $`D=A_m^k`$ acting independently by the natural actions on them. This product is normal in $`H`$. Its centralizer in the permutation group on the labels is trivial: a centralizing permutation preserves the support of each simple factor and commutes with the doubly transitive alternating action there. Any normal 2-subgroup of $`H`$ centralizes $`D`$, since their commutators lie in their intersection, a normal 2-subgroup of the product of nonabelian simple groups. Thus the largest normal 2-subgroup of $`H`$ is trivial and so is its center. In particular $`Z(G)\subset W`$, and
```math
 O_2(G/Z(G))=W/Z(G),\qquad
              K=P^{O_2(\mathrm{Gal}(P/\mathbb Q))}.
```
The second identity reconstructs the common trace splitting field intrinsically from $`P`$. [Block and sign actions](independent-alternating-actions-on-all-blocks.md).

The action of $`H=\mathrm{Gal}(K/\mathbb Q)`$ on the trace labels also has an intrinsic description here. Every nontrivial normal subgroup meets $`D`$ nontrivially by triviality of its centralizer. Its intersection with $`D`$ contains a simple factor, hence all factors by block transitivity. Therefore $`D`$ is the unique minimal normal subgroup; the number of its factors gives $`k`$ and their orders give $`m`$. The labels in the block of a factor $`A_m`$ identify with their point stabilizers inside that factor. All automorphisms of $`A_m`$ are induced by permutations for $`m\ge7`$, so its natural class of point stabilizers is preserved. This gives an $`H`$-equivariant identification of the two label sets by conjugation on these subgroups, including the permutations of blocks. In particular the trace degree $`n=km`$ agrees, and the trace fields of suitably matched roots coincide as embedded fields.

The original roots $`u,v`$ over these two matched traces generate a field of degree at most $`4n`$. If they were multiplicatively independent, their heights $`\log M(u)/(2n)`$ and $`\log M(v)/(2n)`$ would again imply the product lower bound (3) for their two logarithmic measures. This contradicts the fixed ceiling at large degree. A relation up to torsion becomes $`u^a=v^b`$ after clearing the torsion. Finally, any nonzero power of a reduced unit generates its field, by injectivity on its conjugates. This proves the assertion in all signatures. The prime sets may be extremely sparse; their exact identification leaves open whether a short primitive line exists with measure arbitrarily close to one. [Exact permutation and moment checks](verify_frobenius_period_recovery.py).
