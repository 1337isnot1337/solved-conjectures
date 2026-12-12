# Ramification and abelian block fields of sparse units

Suppose a nontorsion unit $`\alpha`$ of degree $`n`$ has a rational relation with at most $`k`$ terms, exponent width $`W`$, and $`W h(\alpha)\le H`$ for absolute logarithmic height $`h`$. Assume each positive power of $`\alpha`$ generates $`K=\mathbb Q(\alpha)`$. This holds for the reduced units in the natural alternating block reduction. Bounded $`M(\alpha)`$ and $`W=O(n)`$ give the required bound on $`H`$. [Alternating block reduction](reduction-to-natural-alternating-blocks.md).

* Every abelian field $`E/\mathbb Q`$ contained in $`K`$ has Galois group of exponent dividing an integer $`u(k,H)`$. Every cyclic such field has degree at most $`u(k,H)`$.
* For every intermediate field $`E\subset K`$, Galois or otherwise, inertia at each sufficiently large rational prime has at least $`[E:\mathbb Q]/k`$ orbits on its embeddings. For a Galois $`E`$, the inertia group at each such prime is cyclic of order at most $`k-1`$.
* Consequently, if the Galois action on the $`t`$ minimal alternating blocks is abelian with at most $`v`$ generators, then $`t\le u(k,H)^v`$. More generally $`t`$ is bounded for a regular nilpotent action of bounded class and bounded generator count.

These bounds allow block fields to vary and apply to a rational relation with additional noncyclotomic factors. The assertions concern subfields of a root field. For a nonregular action its block field and the normal closure of that field can have different ramification.

## A bound on the different at each rational modulus

Choose a minimally dependent subset of the powers in the relation, shift its smallest exponent to zero and divide its exponent differences by their greatest common divisor $`\ell`$. With $`\beta=\alpha^\ell`$ the resulting integer polynomial $`F=\sum_{i=1}^s c_i X^{b_i}`$ has $`b_1=0`$, $`\gcd_i b_i=1`$, $`3\le s\le k`$ and $`F(\beta)=0`$. Its primitive coefficients satisfy $`A=\sum_i|c_i|\le k!e^{(k-1)H}`$ and $`(\deg F)h(\beta)\le H`$. No proper subset of the monomials at $`\beta`$ is dependent. Our field assumption ensures $`\mathbb Q(\beta)=K`$. The coefficient bound follows from the maximal minors of the conjugate evaluation rows. [Sparse relation and its minimal dependence](a-sparse-division-line-gap-without-field-torsion-bounds.md#a-minimal-rational-dependence-among-powers).

Put $`C=4Ae^H`$ and $`r=s-1`$. For any integer $`m\ge2`$ the ideal $`\mathfrak a_m=\mathfrak D_{K/\mathbb Q}+mO_K`$, the ideal gcd of the different and $`mO_K`$, satisfies
```math
             (N\mathfrak a_m)^{1/n}\le C m^{1-1/r}.              \tag{BR1}
```
Indeed there is a nonzero vector of small residues $`r_i\equiv v b_i\bmod m`$, $`i=2,\ldots,s`$, with $`\max |r_i|\le4m^{1-1/r}`$. The $`m`$ multiples of the primitive exponent vector are distinct modulo $`m`$, so two lie in the same box when each coordinate of $`[0,m)^r`$ is divided into $`\lfloor(m-1)^{1/r}\rfloor`$ equal intervals. With $`r_1=0`$ the polynomial $`R=\sum c_i r_i X^{b_i}`$ uses fewer monomials and $`R(\beta)\ne0`$. Modulo $`m`$, its value is $`v\beta F'(\beta)`$. The minimal-polynomial derivative of an integral generator belongs to the different by trace duality, and consequently so does $`F'(\beta)`$. Thus $`R(\beta)\in\mathfrak a_m`$. Its normalized absolute norm is at most $`4Am^{1-1/r}\exp((\deg F)h(\beta))`$, proving (BR1). [Different of a power order and of the maximal order](https://kconrad.math.uconn.edu/blurbs/gradnumthy/different.pdf).

For any $`E\subseteq K`$, transitivity of the different gives $`\mathfrak D_{K/\mathbb Q}\subseteq\mathfrak D_{E/\mathbb Q}O_K`$. Hence (BR1) holds for the normalized norm of $`\mathfrak D_{E/\mathbb Q}+mO_E`$ as well. At $`\mathfrak p\mid p`$ in $`E`$, let $`e_{\mathfrak p},f_{\mathfrak p},d_{\mathfrak p}`$ be the ramification index, residue degree and different exponent. With $`t=[E:\mathbb Q]`$, take $`m=p^j`$ in (BR1) to get
```math
 \frac1t\sum_{\mathfrak p\mid p} f_{\mathfrak p}
    \min(d_{\mathfrak p},j e_{\mathfrak p})
       \le \log_p C+j(1-1/r).                                    \tag{BR2}
```
The lower bound $`d_{\mathfrak p}\ge e_{\mathfrak p}-1`$ at $`j=1`$ gives
```math
    \sum_{\mathfrak p\mid p} f_{\mathfrak p}
            \ge t\bigl(1/r-\log_p C\bigr).                       \tag{BR3}
```
The sum counts inertia orbits on the embeddings of $`E`$: each local factor has $`e_{\mathfrak p} f_{\mathfrak p}`$ embeddings, partitioned into $`f_{\mathfrak p}`$ orbits of size $`e_{\mathfrak p}`$. In particular the fraction is greater than $`1/(r+1)`$ for $`p>C^{r(r+1)}`$.

For a Galois $`E`$ write $`d_p,e_p`$ for the common exponents. Equation (BR3) then gives $`e_p\le r`$ for $`p>C^{r(r+1)}`$. For $`p>r`$ as well this is tame inertia, hence cyclic. Taking $`j=\max(1,\lceil d_p/e_p\rceil)`$ in (BR2) also gives, at every prime,
```math
             d_p/e_p\le r\log_p C+r-1 .                           \tag{BR4}
```

## An exponent bound over the rationals

Assume $`E/\mathbb Q`$ abelian, and let $`a_p`$ be the highest conductor exponent at $`p`$ among its characters. The conductor–discriminant formula identifies $`d_p/e_p`$ with their average conductor exponent, because $`v_p(\mathop{\mathrm{disc}} E)=t d_p/e_p`$. If $`a_p>0`$, the characters of smaller conductor form a proper subgroup, so at least half have conductor exponent $`a_p`$. Hence $`a_p\le2d_p/e_p`$. The inertia group is a quotient of $`(\mathbb Z/p^{a_p}\mathbb Z)^\times`$ by cyclotomic class field theory. [Conductor–discriminant formula and local inertia](https://math.stanford.edu/~conrad/248APage/handouts/cfthistory.pdf).

Put $`P=\max(r,C^{r(r+1)})`$. For $`p>P`$, $`e_p\le r`$. For $`p\le P`$ and $`a_p>0`$ use (BR4) to obtain
```math
        e_p\le p^{a_p}\le C^{2r}P^{2(r-1)} .
```
Thus every finite inertia group has bounded order. Together they generate the Galois group over $`\mathbb Q`$, since a quotient in which each finite inertia group dies is everywhere unramified at finite primes and has absolute discriminant one. In an abelian group generated by elements of bounded order $`Y`$, the exponent divides $`\mathrm{lcm}(1,\ldots,\lfloor Y\rfloor)`$. Taking the maximum of the preceding order bounds over $`3\le s\le k`$ and replacing $`A`$ by its stated upper bound gives an explicit $`u(k,H)`$.


The part of $`E`$ of degree supported on primes greater than $`r`$ lies in a **fixed finite field**, even when its generator count varies. Indeed, any abelian subextension of such degree is unramified at every prime $`p>P`$, since there its inertia order must divide an integer at most $`r`$. At $`p\le P`$ its conductor exponent is at most $`\lfloor 2r\log_p C+2(r-1)\rfloor`$. By Kronecker–Weber and the definition of the conductor it lies in
```math
       \mathbb Q(\zeta_M),\qquad
       M=\prod_{p\le P}p^{\lfloor 2r\log_p C+2(r-1)\rfloor}.
```
Thus any unbounded degree of abelian block fields must come from their Sylow factors at primes at most $`k-1`$. For example a regular abelian block group of prime-power order with prime at least $`k`$ has bounded order, even with unrestricted rank and varying prime.

## Application to a block action

For the block containing the label of $`\alpha`$, its setwise stabilizer contains the root stabilizer. Its fixed field $`E`$ lies in $`K`$, has degree $`t`$, and its embeddings correspond to the blocks. Formula (BR3) applies directly to this action. A transitive abelian permutation group acts regularly, so if the action on the blocks is abelian then $`E/\mathbb Q`$ is Galois with that group. The exponent bound gives $`t\le u(k,H)^v`$ for a group generated by $`v`$ elements. Thus unboundedly many blocks in an abelian action require unbounded generator count.

For a regular action by a nilpotent group $`G`$ of class at most $`c`$, the block field is Galois with group $`G`$, and the field of its abelianization still lies in $`K`$. The exponent of $`G/[G,G]`$ divides $`u(k,H)`$. In the lower central series the layer of weight $`i`$ is generated by simple commutators of weight $`i`$. These commutators are multilinear in the abelianized inputs modulo the next layer. With $`v`$ generators, this gives at most $`v^i`$ generators of exponent dividing $`u(k,H)`$ for that layer. Consequently
```math
              t=|G|\le u(k,H)^{\,v+v^2+\cdots+v^c}.
```
No universal bound on $`t`$ for arbitrary block actions follows from the inertia-orbit estimate. In particular a growing elementary abelian group is compatible with bounded exponent.

There is a separate bound for blocks actually presented by a polynomial composition. If a sparse annihilator is $`G(X)=g(h(X))`$ with $`g,h\in\mathbb Q[X]`$ and $`h(\alpha)`$ generates a proper block field $`E`$, then $`t\le\deg g\le2l(l-1)`$, with $`l`$ the number of nonconstant monomials of $`G`$. Indeed $`g(h(\alpha))=0`$, and Zannier bounds the outer degree unless $`h(X)=aX^m+b`$. In that exceptional form $`h(\alpha)`$ generates $`K`$ by the power hypothesis. In particular, when the minimal polynomial itself is sparse, it suffices that some generator of $`E`$ is $`h(\alpha)`$ with $`\deg h\le [K:E]`$. Its minimal polynomial composed with $`h`$ vanishes at $`\alpha`$ and has degree at most $`n`$, hence equals the minimal polynomial of $`\alpha`$ up to a scalar. A block system by itself supplies an intermediate field, without imposing this degree condition on a polynomial representative. [Zannier, Theorem 1](https://www.impan.pl/shop/en/publication/transaction/download/product/83902).

For comparison, a bound on the number of irreducible factors of a sparse polynomial over $`\mathbb Q`$ counts rational Galois orbits. The $`t`$ blocks under consideration belong to a **single** rational orbit, so this count alone cannot bound $`t`$. Dimitrov's relative results concern specified composita of abelian and totally $`p`$-adic fields. A block field of a general permutation action need not lie in such a compositum for a fixed prime. [Dimitrov, *The Schinzel–Zassenhaus conjecture*](https://annals.math.princeton.edu/articles/22975).

## Sparsity over an abelian block field

There is also a bound on $`t`$ that allows the abelian block action to have arbitrarily many generators. Suppose $`M(\alpha)\le B`$ and the root $`\alpha`$ satisfies a further relation with coefficients in its abelian block field $`E`$, with at most $`l`$ terms and exponent width $`V\le D[K:E]`$. For fixed $`k,H,l,D,B`$ the block count $`t`$ is bounded. For an unbounded sequence of abelian block counts, the minimum number of terms over $`E`$ in any such relative-degree window therefore tends to infinity. The coefficients of the additional relation can have arbitrary height.

Indeed all the abelian fields $`E`$ under consideration are contained in a fixed infinite field $`\mathcal A=\mathbb Q_{\mathrm{ab}}^{(u)}`$, the maximal abelian subfield of the compositum of number fields of degree at most $`u=u(k,H)`$. An abelian extension of exponent dividing $`u`$ is the compositum of its cyclic subextensions of degrees at most $`u`$, by its characters. Bombieri and Zannier proved that $`\mathcal A`$ has the Northcott property, meaning it contains only finitely many elements below any given absolute height bound. [Bombieri and Zannier, Theorem 1](https://www.bdim.eu/item?id=RLIN_2001_9_12_1_5_0).

More generally, suppose the additional relation has $`Vh(\alpha)\le H'`$. Take a minimally dependent subset of its powers over $`E`$. As in the rational calculation, now use embeddings of $`K`$ fixing $`E`$ to obtain the projective coordinates of the unique relation on that subset. Shifting the lowest exponent to zero, the logarithmic projective height of the relation is at most
```math
              \log((l-1)!)+(l-1)H'.
```
The nonzero coordinate ratios belong to $`E`$, and their individual logarithmic heights are each at most this projective bound. Northcott's property puts all these ratios, simultaneously for every allowed $`E`$ and every such relation, in one finite extension $`M/\mathbb Q`$. The relation, normalized by one nonzero coefficient, therefore annihilates $`\alpha`$ over $`M`$ in degree at most $`V`$. In particular
```math
               \deg(\alpha)\le [M:\mathbb Q] V .
```
In the relative-degree window one can use $`H'=D\log B`$, because $`Vh(\alpha)\le D\log B/t`$. It follows that $`t\le D[M:\mathbb Q]`$. In particular this applies when the relative minimal polynomial, or any multiple of it of at most $`D`$ times its degree, has bounded term count. The finite-field descent itself applies to any family of coefficient fields contained in a fixed field with the Northcott property.
