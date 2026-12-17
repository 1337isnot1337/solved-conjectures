# Stanley's conjecture across a flat of arbitrary corank

[Issue 336](https://github.com/1337isnot1337/solved-conjectures/issues/336) · [ProofAtlas 486](https://www.proofatlas.ai/open-problems/#problem-stanley-conjecture-on-matroid-h-vectors-as-pure-o-sequences) · [Sources and checks](flat-audit.md)

**Partial theorem.** Let $M$ be a finite matroid of rank $r$ and $F$ a flat of rank $a$ with $`2\le a\lt r`$. Write $`P=M|F`$ and $`N=M/F`$. Suppose $N$ is a direct sum of matroids whose simplifications are uniform. There is no bound on the number of summands, their ranks or the sizes of the parallel classes. Set $`b=r-1`$ and $`K=\lfloor(b+2)^2/4\rfloor`$. Either of the following suffices for Stanley's pure O-sequence conjecture for $M$.

1. The cogirth of $P$ is at least $`4b^4 K^b`$.
2. There is a set $`S\subseteq F`$ of size greater than $K$ such that $`K|S\cap H|\lt |S|`$ for each hyperplane $H$ of $P$.

In particular this works with **arbitrary contraction of rank two**, since a simple rank-two matroid is uniform. A uniform restriction of rank $`r-2\ge2`$ on more than $`K(r-3)`$ points suffices, by taking its closure. This extends the [hyperplane theorem](hyperplane.md). The flat condition and the restriction on the contraction still leave the general conjecture open.

The proof separates the two tasks. Compressed ideals on $F$ decide which outside supports to retain. On the complement we build a second order ideal with an integer attached to each monomial. This integer controls the last degree in which that monomial may be used. Unlike just computing an ordinary Hilbert series, we must show that every monomial below the required final degree can be extended.

## 1. Splitting the independence polynomial

Write $`E=E(M)\setminus F`$, $`s=r-a`$, $`u=t/(1-t)`$, and let $`\rho`$ be rank in $N$. We can assume $N$ has no coloops. A coloop of $N$ is a coloop of $M$ by the rank formula. Deleting these elements does not change the independence $h$-polynomial $`H_M(t)=(1-t)^r\sum_{I\ \mathrm{independent}}u^{|I|}`$. We may keep the original larger bound parameter in the [fixed-exponent lemma](hyperplane.md#a-fixed-exponent) if the rank decreases. If only $F$ remains, the [large-cogirth or restriction theorem](cogirth.md) applies directly.

For independent $`J\subseteq E`$ let $`j=|J|`$, $`P_J=(M/J)|F`$ and $`q_J=a+\rho(J)-j`$, the rank of $P_J$. Take the colex-compressed monomial order ideal $U_J$ with counts

```math
 [t^i](1-t)^r \sum_{I\ \mathrm{independent\ in}\ P_J}u^{|I|}
 \quad(0\le i\le q_J).
```

Here and below an order ideal is closed under divisors. Use a common ordered alphabet for all $U_J$. Existence follows from the fixed-exponent lemma with exponent $`b+1=r`$. Indeed every proper flat on $F$ after these contractions is contained in a hyperplane of $P$, since closure on $F$ only increases and a spanning set remains spanning. This also applies when contracting elements of $F$ and retaining them as loops. Thus the hypotheses of that lemma hold for all required positive ranks. The rank-zero ideal contains just the unit.

As in [the nested-ideal argument](hyperplane.md#nested-order-ideals-on-the-hyperplane), $`U_{J+e}\subseteq U_J`$ whenever $J+e$ is independent. If $`\rho(J+e)=\rho(J)+1`$, the element $e$ is outside the closure of $`F\cup J`$, so $J+e$ is automatically independent and $`P_{J+e}=P_J`$. Otherwise the rank on $F$ drops by one. The lost independent sets on $F$ contain a unique circuit minus $e$ of the form $W$, where $`W+e`$ is a circuit in $M/J$. The difference of the two series defining the counts is therefore

```math
 \sum_{W+e\ \mathrm{circuit}} t^{|W|}(1-t)^{r-|W|}
       \sum_{I\ \mathrm{independent\ in}\ P_J/W} u^{|I|}.
```

Through degree $`q_J-1`$ each summand is nonnegative by the same lemma with the exponent lowered by $`|W|`$. Colex compression turns the inequalities into inclusion.

Fix $`v\in U_\varnothing`$ of degree $i$ and put $`B=a-i`$. The family

```math
 \Delta_v=\{J\subseteq E:J\text{ independent in }M,\ v\in U_J\}
```

is a simplicial complex. It is closed under adjoining any element that raises $`\rho`$. Each face satisfies $`j-\rho(J)\le B`$. Use $`T_l`$ for truncation through degree $l$. Splitting $H_M$ by $J$ and then by $v$ gives

```math
 \begin{aligned}
 H_M(t)&=\sum_{v\in U_\varnothing} t^{\deg v} W_v(t),
 \\ W_v(t)&=\sum_{J\in\Delta_v}(1-t)^{s-\rho(J)}
          T_{B+\rho(J)}\left(\frac{u^j}{(1-t)^{s-\rho(J)}}\right).
 \end{aligned}
```

Indeed, before splitting by $v$, the contribution of $J$ is $`t^j(1-t)^{s-\rho(J)}H_{P_J}(t)`$. Recover $`H_{P_J}`$ from its numerator above by dividing by $`(1-t)^{r-q_J}`$ and truncating at $q_J$. Multiplication by $j$ powers of $t$ after taking out the degree-$`i`$ monomial gives the displayed truncation since $`q_J+j-i=B+\rho(J)`$.

## 2. The auxiliary construction

For a loopless coloopless rank-$`s`$ matroid $N$ consider every simplicial complex $\Delta$ on its ground set which contains the empty face and is closed under rank-increasing additions. We seek monomial order ideals $`A(\Delta)`$, possibly infinite, in one alphabet, nested under inclusion of complexes. We also seek an integer $`0\le g(m)\le s`$ on the monomials, independent of $\Delta$, satisfying the following conditions.

* Multiplication by a variable increases $g$ by zero or one.
* For each $m$ with $`g(m)\lt s`$ there is one variable, depending on $m$ alone, such that multiplication raises $g$ by one and stays in every $`A(\Delta)`$ containing $m$.
* The two-variable identity is
```math
 \sum_{m\in A(\Delta)} t^{\deg m} w^{g(m)}
   = \sum_{J\in\Delta} u^{|J|}
     ((1-t)w)^{\rho(J)} (1-tw)^{s-\rho(J)}. \tag{1}
```

Here is why these properties suffice. For each $v$ use $`A(\Delta_v)`$, and introduce $s$ more variables common to all $v$. Take exactly the monomials $vmz$ where $`m\in A(\Delta_v)`$, $z$ is a monomial in the new variables, and

```math
 \deg m+\deg z\le B+g(m).
```

Division in $v$ enlarges $\Delta_v$ and increases $B$. Division in $m$ loses at most one unit of $g$. Hence the family is divisor-closed. When the inequality is strict we can multiply by a new variable. At equality below total degree $r$ we have $`g(m)\lt s`$ and can use the second property. This proves purity.

To verify the counts, divide (1) by $`(1-t)^s`$ and send each $`f(t)w^l`$ to $`T_{B+l} f(t)`$ by linearity. The left side counts the allowed $mz$. In the term on the right for $J$, expanding $`(1-tw)^{s-\rho(J)}`$ shifts the degree and the cutoff by the same amount. Factoring the resulting binomial sum outside the truncation gives exactly the summand of $W_v$. This proves the theorem once we have the construction.

## 3. A single summand

Suppose $N$ has $p$ parallel classes $`E_1,\ldots,E_p`$ and rank is the number of occupied classes capped at $s$. Work over the rationals. Write $`R(\Delta)`$ for the face ring on variables $x_e$, with monomials whose supports are nonfaces set to zero. Its Hilbert series is $`\sum_{J\in\Delta}u^{|J|}`$, by exact support.

Use the class sums $`l_i=\sum_{e\in E_i} x_e`$. In each class keep all but one of the original variables as $X_i$ and replace the remaining one by $l_i$. Quotient by $s$ linear combinations of the sums with every $s$ columns of their coefficient matrix independent, for instance a Vandermonde matrix. Denote the remaining $`p-s`$ independent sum coordinates by $Z$. Thus every $l_i$ is now a linear form in $Z$.

Take $`A(\Delta)`$ to be the standard monomials in $`X_1,\ldots,X_p,Z`$ for this quotient. Use graded order, breaking ties by larger total $X$-degree first as leading term, then by a fixed lexicographic order. Equivalently a monomial is standard if it cannot be expressed as a linear combination of strictly smaller monomials of its degree. They form an order ideal by multiplication of relations, and nest since passing to a subcomplex adds relations.

For a monomial $m$ let $I$ be the set of classes in which it uses an $X$-variable. Set

```math
 g(m)=\min(s,|I|+\deg_Z m).
```

The first property in Section 2 is immediate.

### Total count

We justify that the $s$ forms are a regular sequence. More generally take any representing matrix of a rank-$`s`$ matroid and a complex closed under rank-increasing additions. Group the supports $J$ by their cyclic part $C$, the union of all circuits contained in $J$. The remaining elements are precisely the coloops of the restriction to $J$. Thus the supports with cyclic part $C$ are exactly $`C\cup D`$ for $D$ independent in $N/C$, whenever the cyclic set $C$ is a face. One direction uses rank-increasing additions and the other uses the coloop description.

Filter the face ring by adding these groups in reverse inclusion order of $C$. Each partial sum is a submodule since multiplication can only increase the cyclic part or give zero. The quotient for $C$ is a degree shift by $`|C|`$ of the tensor product of the polynomial ring on $C$ with the face ring of the independence complex of $N/C$. Indeed one first factors out $`\prod_{e\in C} x_e`$ in this group. The tensor product is Cohen–Macaulay by [Stanley's matroid theorem](https://math.mit.edu/~rstan/pubs/pubfiles/34.pdf#page=9). Its facets are $C$ together with a basis of $N/C$. Each spans $N$, so the forms have rank $s$ on every facet. They are a partial system of parameters, since the union of the corresponding coordinate spaces drops in dimension by $s$. Hence they are regular on each quotient. Regularity passes up this filtration by the short exact sequences, which stay exact after each successive regular element.

This gives (1) at $`w=1`$. It also applies on any set of at most $s$ classes, taking all their sums as parameters, since rank there counts occupied classes. In particular such a restricted ring is free over the polynomial ring in its class sums with basis given by lifts of standard monomials modulo the sums. Indeed the lifts span by induction on degree, and the Hilbert series from regularity gives equality of dimensions in every degree.

### Low values of the integer

For $`|I|\le s`$ restrict $\Delta$ to the union of the classes in $I$, then kill all their class sums. Call its standard monomial set $A_I$, using the induced order on $X$-variables. We claim that whenever $`|I|+\deg_Z m\le s`$,

```math
 m\in A(\Delta)\quad\Longleftrightarrow\quad m_X\in A_I,
 \tag{2}
```

where $m_X$ is the $X$-part. A relation for $m_X$ modulo those sums lifts to the full ring with additional terms involving sums. After substitution of the forms in $Z$ these terms have smaller $X$-degree. Thus nonstandardness on the right implies nonstandardness on the left.

Conversely put $`h=s-|I|`$. Keep the restricted face ring on $I$, extend scalars by sending its class sums to the specified forms in $Z$, and impose that all monomials of $Z$-degree $`h+1`$ vanish. There is a map from the full quotient to this ring. In classes outside $I$ put all $X$-variables to zero and send the omitted variable to the class sum. A nonface monomial survives only if its part in $I$ is a face and it uses at most $h$ outside elements, in different outside classes. But every such support is a face by rank-increasing additions. This verifies the map.

The target is free over the truncated polynomial ring on $Z$ with basis $A_I$ by the freeness just proved and base change. Reducing an $X$-monomial on $I$ into this basis can only lower $X$-degree or, in equal $X$-degree, use the ordinary reduction modulo the class sums. Thus a standard $m_X$ times the indicated $Z$-monomial cannot be expressed by smaller terms. This proves (2), including equality at $s$.

When $`g(m)\lt s`$ and $`p>s`$, multiplying by a fixed variable in $Z$ now works in every complex containing $m$ as a standard monomial. When $`p=s`$, choose a missing class and a fixed $X$-variable in it. It exists because there are no coloops. The restricted complex on $I$ together with this class contains the join of the old restriction with the complex of singletons in the added class. After killing all class sums the join gives a tensor product, so the old standard monomial times the new variable is standard there, hence also in the larger complex. Apply (2) again. The choices can be made from $m$ alone.

### Counting by occupied classes

Write $`D_P=\sum_J u^{|J|}`$ over faces whose class set is exactly $P$. For $`|I|\le s`$, the series for $A_I$ equals $`(1-t)^{|I|}\sum_{P\subseteq I}D_P`$. Restriction to a smaller set of classes preserves exactly the standard monomials using only its variables. Indeed projection setting the other classes to zero and inclusion are both well-defined after killing the class sums.

By inclusion-exclusion the series of $X$-monomials in $A_I$ occupying exactly $I$ is

```math
 \sum_{P\subseteq I} (1-t)^{|P|}D_P (-t)^{|I|-|P|}.
```

To count powers of $w$ strictly below $s$, multiply by $`w^{|I|}(1-tw)^{-(p-s)}`$ and sum over $I$, using (2). For a fixed $P$ the sum over supersets contributes $`(1-tw)^{p-|P|}`$ up to the required degree after the factor $`w^{|P|}`$. Thus the term for $P$ is

```math
 D_P ((1-t)w)^{|P|}(1-tw)^{s-|P|}\pmod{w^s}
 \qquad (|P|\lt s).
```

This agrees with (1). Both polynomials in $w$ have degree at most $s$ and agree at one, so the final coefficient agrees too.

## 4. Direct sums

Suppose the construction is available for $N_1,N_2$ on disjoint sets and take $`N=N_1\oplus N_2`$. For a face $J$ on the second set write $`\Delta_J=\{I:I\cup J\in\Delta\}`$ on the first. For a monomial $x$ of the first alphabet put

```math
 \Gamma_x=\{J\in\Delta:\ J\subseteq E(N_2),\ x\in A_1(\Delta_J)\}.
```

Each $\Delta_J$ is closed under rank-increasing additions for $N_1$. Each nonempty $\Gamma_x$ is a complex by nesting, and is closed under rank-increasing additions for $N_2$ since such an addition does not change $\Delta_J$. Use the empty monomial family for a void complex. Set

```math
 A(\Delta)=\{xy:y\in A_2(\Gamma_x)\},\qquad g(xy)=g_1(x)+g_2(y).
```

Nesting holds in $\Delta$, and division in $x$ enlarges $\Gamma_x$, so these are order ideals. If the second integer is deficient, raise it by its prescribed variable. Otherwise if the first is deficient, raising it by its prescribed variable preserves $\Gamma_x$ exactly. This uses the same choice simultaneously in every $\Delta_J$ and divisor closure for the reverse inclusion.

Finally apply (1) for $N_2$ to each $\Gamma_x$, then collect by $J$. The sum over $x$ for that $J$ is (1) for $N_1$ and $\Delta_J$. The factors multiply because cardinalities and ranks add. This gives (1) for the direct sum and completes the proof.
