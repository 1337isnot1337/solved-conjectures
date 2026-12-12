# The number of signed translates needed to cover a group

[Problem 1192](https://www.erdosproblems.com/1192) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/802) · [Finite reduction](https://github.com/1337isnot1337/solved-conjectures/blob/98d50f2adf8efea92fd6b48e3e868e08827f21cc/research/erdos-1192-square-mean-bases/README.md)

**Partial result.** In a family containing the Bose–Chowla and projective Singer constructions, we determine the cost of turning a higher Sidon set of the optimal order of magnitude into an additive basis by adjoining translates and reflected translates. Unrestricted bases remain open.

## 1. The covering threshold

Fix an integer $`r\ge 3`$. Let $q$ be a prime power and let $`F\in\mathbb F_q[T]`$ be any monic squarefree polynomial of degree $`n=r+1`$. In odd characteristic we will also allow arbitrary monic $F$ of this degree. Write

```math
 A=\mathbb F_q[T]/(F),\qquad G=A^\times/\mathbb F_q^\times,\qquad
 B=\{[aT+b]\in G:(a,b)\in\mathbb F_q^2\setminus\{0\}\}.
```

Take only units. We write $G$ additively, so that adding its elements means multiplying representatives. For squarefree $F$ we can equivalently evaluate binary linear forms at $n$ distinct projective nodes permuted by Frobenius, taking classes modulo common scalars. The affine model uses the roots of $F$ with lifts $`(\alpha,1)`$. A change of projective coordinate over $`\mathbb F_q`$ is allowed, including moving a node to infinity. Changing equivariant lifts translates $B$. Since we work as $q$ tends to infinity, a rational point outside the nodes is available.

* With $F$ irreducible we get the projective construction in a cyclic group of order $`1+q+\cdots+q^r`$.
* With a degree-$`r`$ irreducible factor and one rational node at infinity, normalize at infinity to get $`\{\alpha+t:t\in\mathbb F_q\}\subset\mathbb F_{q^r}^\times`$, the Bose–Chowla construction in the cyclic group of order $`q^r-1`$.
* Distinct rational nodes give a product of $r$ copies of $`\mathbb F_q^\times`$.

**Multiple roots in odd characteristic.** The group is unchanged in definition. In the general case it has order

```math
 |G|=\frac{q^n}{q-1}\prod_{\pi\mid F}(1-q^{-\deg\pi})
```

over distinct monic irreducible factors. Reduction modulo $F$ replaces evaluation at distinct nodes, including the prescribed multiplicities. The important example $`F=T^{r+1}`$, in characteristic greater than $r$, gives the additive moment curve

```math
 \{(t,t^2,\ldots,t^r):t\in\mathbb F_q\}\subset\mathbb F_q^r .
```

Indeed normalize the constant coefficient of a unit to one, take the truncated formal logarithm and scale the coefficient of $`T^j`$ by $`-j`$. The logarithm is additive on products modulo $`T^{r+1}`$ by the formal identity through degree $r$, which uses only invertible denominators. The coefficient map is triangular with nonzero diagonal. It takes $`1-tT`$ to the displayed vector.

In all cases $`|G|=q^r+O_r(q^{r-1})`$ by the Chinese remainder theorem, and $`|B|=q+O_r(1)`$. Equal sums of $r$ elements of $B$ give proportional binary forms of degree $r$, since the forms agree up to a scalar modulo the degree-$`(r+1)`$ form $F$. Unique factorization recovers the multiset of summands.

**Theorem 1.** Among sets $C$ that are unions of translates of $B$ and $-B$ and satisfy $`rC=G`$, the following orders are sharp uniformly in $F$.

```math
\begin{aligned}
 \min \{\text{number of copies}\}&\asymp_r (\log q)^{1/r},
 \\ \min |C|&\asymp_r q(\log q)^{1/r},
 \\ \min E_r(C)&\asymp_r |G|(\log q)^2.
\end{aligned}
```

Here $`E_r(C)`$ counts pairs of ordered $r$-tuples from $C$ with equal sum. Translates of $B$ alone suffice for the upper bounds. In particular no bounded number of copies gives even density tending to one. This rules out the [almost-covering transfer](https://github.com/1337isnot1337/solved-conjectures/blob/98d50f2adf8efea92fd6b48e3e868e08827f21cc/research/erdos-1192-square-mean-bases/VECTOR-TRANSFERS.md) for this family.

The main ingredient is a uniform joint density formula. For $`0\le k\le r`$ and $`u\in G`$ write

```math
 S_{k,u}=u+kB-(r-k)B.
```

A zero-fold sum means $`\{0\}`$. Take any $m$ distinct pairs $`(k,u)`$ in a list $`\mathcal L`$.

**Theorem 2.** There is a constant $`K_r>1`$ such that

```math
 \frac{\left|G\setminus\bigcup_{(k,u)\in\mathcal L} S_{k,u}\right|}{|G|}
 =
 \prod_{(k,u)\in\mathcal L}\left(1-\frac{1}{k!(r-k)!}\right)
 +O_r\left(K_r^m q^{-1/2}\right).
```

For example, with $r=3$, a single copy of each sign gives four tests, all with translation zero. The missed proportion tends to $`(5/6)^2(1/2)^2=25/144`$. The estimate also controls a small constant times $`\log q`$ tests. That uniformity gives the matching orders in Theorem 1.

## 2. From joint densities to the threshold

Assume Theorem 2. Every factor in its main term is at least $`1/2`$. Thus any list with $`m\le c_r\log q`$ leaves a positive number of elements uncovered for all sufficiently large $q$, by taking $`c_r`$ small enough that $`(2K_r)^m q^{-1/2}=o(1)`$. If $C$ consists of $t$ copies, then $`rC`$ is a union of at most $`t^r`$ sets of the indicated kind. This proves the lower bound on $t$.

Two distinct copies intersect in at most two points. For equal signs this follows from uniqueness of nonzero differences in $B$. For opposite signs it follows from uniqueness of unordered two-term sums. Both assertions follow by padding to length $r$. Hence a subfamily of $`s=\lfloor(c_r\log q)^{1/r}\rfloor`$ distinct copies has union of size at least $`s|B|-2\binom{s}{2}`$. For large $q$ the intersection bound also excludes coincidences between different signs or between different translations of one sign. We can discard repeats before selecting this subfamily. Cauchy–Schwarz gives the energy lower bound

```math
 E_r(C)\ge |C|^{2r}/|G|.
```

For the upper bounds take $`t=\lceil L_r(\log q)^{1/r}\rceil`$ and choose any $t$ elements $U$ of $B$. The set of offsets $`H=(r-1)U`$ has exact size $`m=\binom{t+r-2}{r-1}`$. Theorem 2 gives the following bound for the proportion missed by $`H+rB`$:

```math
 (1-1/r!)^m+O_r(K_r^m q^{-1/2})
 \le \exp(-m/(2r!)).
```

Indeed $`m=o(\log q)`$ and $`m\to\infty`$. Take $t$ further offsets $`v_i`$ independently and uniformly in $G$. The expected number of targets missed by all $`v_i+H+rB`$ is at most $`|G|\exp(-tm/(2r!))`$. This is less than one for fixed sufficiently large $`L_r`$. The choice

```math
 C=(U+B)\cup\bigcup_{i=1}^t(v_i+B)
```

therefore works for some offsets. Its size is at most $`2t|B|`$. For energy, each of the at most $`(2t)^r`$ choices of copies gives a translate of the $r$-term representation function of $B$, which has maximum at most $`r!`$. Their sum dominates the representation function of $C$. Squaring and summing over $G$ gives the asserted upper bound.

**Robust consequence.** For every fixed $t$, a set of size $`O(q)`$ lying inside $t$ signed translates except for $`o(q)`$ elements misses a positive fraction of $G$ in its $r$-fold sumset. In fact the covered part using no exceptions leaves a fraction at least $`2^{-t^r}-o(1)`$. Tuples using exceptions can add only $`o(q^r)`$ targets. Thus even deleting arbitrary points and making a vanishing proportion of repairs cannot produce the almost-covering required for the transfer.

## 3. Interpolating the two forms

Embed $G$ as the rational points of the open set $X$ of projective units in $`\mathbb P(A)`$. These are exactly the projective points with representative in $`A^\times`$. We use $`K=\overline{\mathbb F}_q`$ for geometric arguments. A node means a root of $F$ in $K$.

For the test $`S_{k,u}`$ first subtract $u$ from the target to get $w$. Write $`d=k,\ e=r-k`$. In the following interpolation step one can also take any $`d,e\ge 0`$ with $`n=d+e+1`$. Seek forms $`P,Q`$ of degrees $`d,e`$ satisfying

```math
 P=wQ\pmod F.                                             \qquad (1)
```

We use affine representatives of the binary forms, allowing zeros at infinity. The matrix has $n$ rows and $n+1$ columns, using coefficients in $A$. At full rank it determines the projective pair $`([P],[Q])`$, independent of the chosen representative of $w$. Both forms are nonzero since $w$ is a unit and both degrees are less than $n$. The construction is defined over $`\mathbb F_q`$.

There is an isomorphism of open sets between

* pairs in $`\mathbb P^d\times\mathbb P^e`$ of relatively prime forms avoiding the nodes, and
* full-rank $w$ whose pair has these properties.

The forward map takes the projective ratio modulo $F$. If a second solution exists at the same representative, cross-multiplication gives an identity, since a difference of degree at most $r$ is divisible by $F$. Coprimality leaves just the common scalar. The inverse uses maximal minors. Thus the two forms are independent generic forms over the function field of $X$. On this open set an $`\mathbb F_q`$-target passes the test if and only if both forms split completely over $`\mathbb F_q`$. One direction uses products of the linear factors in a representation and uniqueness. The converse uses those factors as summands. Constants count as split.

We need to understand the exceptional sets at divisors. In any solution cancel the entire homogeneous gcd $H$ of degree $h$. Let $`J=\gcd(H,F)`$ have degree $s$. The reduced pair interpolates modulo $`F/J`$, and its two coprime forms must be units there. The targets admitting such a solution have dimension at most $`r-2h+s`$. Indeed the reduced pair contributes at most $`r-2h`$ dimensions. There are only finitely many choices for $J$, and projection of projective units modulo $F$ to those modulo $`F/J`$ has fibers of dimension $s$ by linear algebra.

For $`h=0`$ the solution is unique up to scalar. If $`h=s=1`$, cross-multiplication of any solution with the reduced pair gives an identity modulo $`F/J`$ of degree at most $`r-1`$, hence a polynomial identity. Thus all solutions are the reduced pair times a linear form. Rank deficiency would allow every linear multiplier, so the reduced pair would already interpolate modulo $F$ and the targets would have dimension at most $`r-2`$. In all other cases with $`h\ge1`$ the dimension bound is at most $`r-2`$ from the outset. Consequently:

1. Rank deficiency occurs only in codimension at least two.
2. The only possible divisors outside the isomorphism arise from a common linear factor at one node. Neither unreduced form then has a repeated root generically. Indeed a zero at a node must be common by (1). When $`h=s=1`$ the reduced pair has dimension $`r-2`$ before adjoining the free parameter, so any further proper closed condition on that pair again gives codimension at least two.

## 4. The repeated-root divisors

For forms of degree $`d\ge 2`$ let $`D_d`$ denote the usual discriminant in odd characteristic and its polynomial square root in characteristic two. Write $`b=2`$ in odd characteristic and $`b=1`$ otherwise. This is a reduced irreducible polynomial of degree $`b(d-1)`$. We recall the details to include the small characteristics.

On the monic chart the expression is the product of the $`b`$-th powers of the root differences. It is symmetric, also for $`b=1`$ in characteristic two. In the latter case its square is the monic discriminant. Restoring the leading coefficient gives a polynomial of degree $`b(d-1)`$, since the degree of a square doubles. This expression detects repeated projective roots by the product formula in homogeneous linear factors, valid by density. The locus is irreducible by parameterizing a squared linear factor times an arbitrary form. The multiplicity is one. Indeed for quadratics the reduced equations are $`B^2-4AC`$ and $B$ respectively for coefficients $`(A,B,C)`$. Multiply a varying quadratic by a fixed squarefree form of degree $`d-2`$ and specialize near a double root away from its roots. The product formula shows only the quadratic contributes a zero there. More generally,

```math
 D_{a+c}(UV)=D_a(U)D_c(V)\mathop{\mathrm{Res}}(U,V)^b
```

up to a nonzero constant for positive degrees $`a,c`$, using $`D_1=1`$.

For each individual form of degree at least two, the repeated-root divisor on $X$ is reduced and irreducible by the isomorphism of Section 3. Its exceptional sets contribute no other components. We will separate all these divisors in odd characteristic and all but one type of pair in characteristic two.

### Odd characteristic, including multiple nodes

Write $`b(t)=[t-T]`$ in the projective unit group over $K$. A repeated-root divisor for the first form of degrees $`(d,e)`$ is the closure of

```math
 u+\sum_{j=1}^{r-1}m_j b(t_j),
 \qquad (m_j)=(2,\underbrace{1,\ldots,1}_{d-2},
                      \underbrace{-1,\ldots,-1}_{e}).
```

For a repeated root in the second form the distinguished weight is $`-2`$, with $d$ positive ones and $`e-2`$ negative ones. This description uses a generic double root and otherwise distinct roots, all finite and away from $F$.

At a smooth general point of the divisor translate its tangent space back to the identity. In the vector space $`A_K/K\cdot 1`$ with $`A_K=K[T]/(F)`$, it contains the classes

```math
 m_j(t_j-T)^{-1},\qquad 1\le j\le r-1.
```

This follows by differentiating the product of the factors to their indicated powers and dividing by that product. Each multiplier is nonzero in odd characteristic.

For a functional $`\lambda`$ on this vector space put

```math
 H_\lambda(t)=\lambda\left(\frac{F(t)-F(T)}{t-T}\right).
```

The association identifies the dual with polynomials of degree at most $`r-1`$. Indeed the top term in $t$ has scalar coefficient and vanishes under $`\lambda`$. The remaining coefficients in descending order are monic in $T$ of degrees one through $r$, hence give a basis modulo constants. At points away from the nodes we have $`H_\lambda(t)=F(t)\lambda((t-T)^{-1})`$. Thus the annihilator of the displayed tangent vectors consists of multiples of $`\prod_j(t-t_j)`$. The vectors span the tangent hyperplane, and that hyperplane recovers the unordered set of distinct parameters.

If two such divisors coincide, use independent indeterminates $t_j$ to parameterize the generic point of the first. Over an algebraic closure of its function field there is also a generic representation from the second. Recovery from the tangent hyperplane identifies the two lists up to a permutation. Subtracting the representations gives a constant translate equal to a sum of independent one-variable terms $`c_j b(t_j)`$, with integer $`|c_j|\le4`$. Each term must be constant. For $`1\le c\le4`$ the class of $`(t-T)^c`$ is nonconstant. If the characteristic does not divide $c$, the coefficients of $`t^c`$ and $`t^{c-1}`$ are independent in $`A_K`$. The only other possibility is $`c=3`$ in characteristic three, where $1$ and $`T^3`$ are independent as $`\deg F\ge4`$. Inversion handles negative weights. Therefore all weight differences vanish as integers, so the same form type and translation were used. This proves separation in odd characteristic.

### Characteristic two, with distinct nodes

Identify $X$ over $K$ with the projective torus of values $`[w_1:\cdots:w_n]`$ at the distinct nodes $`a_i`$, all entries nonzero. Translation becomes diagonal scaling, negation becomes inversion, and (1) is $`P(a_i)=w_i Q(a_i)`$ at all $n$ nodes. We work in these coordinates through Section 5.

Use the signed vector of maximal minors in (1) to choose the first form $`P_w`$. Expansion along the $`Q`$ columns gives

```math
 P_w(T)=
 \sum_{\substack{S\subseteq\{1,\ldots,n\}\\ |S|=e+1}}
 c_S\left(\prod_{i\in S}w_i\right)\prod_{j\notin S}(T-a_j),
 \qquad c_S\ne 0.                                          \qquad (2)
```

Indeed, to evaluate the cofactor form adjoin a row evaluating the $P$ columns at $T$, zero in the others. The two determinants for a term are Vandermonde determinants on the selected rows and on the remaining rows augmented by $T$.

Set $`D_{d,e}(w)=D_d(P_w)`$. Restricting to the torus, its divisor is reduced and irreducible. This follows on the isomorphism of Section 3 from the generic first form, and the exceptional sets there contribute no further components. Put $`L=b(d-1)`$. By (2) each variable has exponent between zero and $L$, every monomial has total degree $`L(e+1)`$, and for each $`|S|=e+1`$ the coefficient of $`\prod_{i\in S}w_i^L`$ is nonzero. Only that term of (2) can contribute and its form has distinct roots. In particular the minimum and maximum exponents occur for every variable. The polynomial has no coordinate factor.

For $`d\ge 2`$ the repeated-root test on the first form uses this polynomial up to diagonal scaling. For a second form of degree $d$ paired with a first of degree $e$, swap (1) and invert the coordinates. Its equation up to scaling is therefore

```math
 \widehat D_{d,e}(w)=(w_1\cdots w_n)^L D_{d,e}(1/w).
```

Again each variable has minimum exponent zero and maximum $L$. The total degree is now $`Ld`$.

## 5. Separating the divisors in characteristic two

If two displayed equations define the same divisor in the projective torus, the polynomials differ by a scalar. In fact their pullbacks to the affine torus differ by a Laurent monomial times a constant, since each is irreducible and reduced there. The pullback to the affine torus just adds a free scalar coordinate. The minimum exponent zero in each variable removes the monomial. Hence the maximum exponents force the same $d$, and so the same $e$.

**Different scalings.** The diagonal stabilizer of $`D_{d,e}`$ in the projective torus is trivial. First fix any set $J$ of $e$ indices. Take the coefficient of $`\prod_{j\in J}w_j^L`$ in the discriminant, keeping all the other variables. By (2) this is the discriminant of a form given in its $d+1$ evaluation coordinates at the remaining nodes, each scaled by a fixed nonzero number. Indeed only summands with $`S\supset J`$ enter and the remaining basis is the Lagrange basis up to scaling. Any diagonal symmetry must preserve this smaller equation up to scalar.

For a degree-$`d`$ form $P$ in evaluation coordinates, set the value at a node $a_i$ to zero. Write $`P=(T-a_i)R`$. The restricted discriminant is proportional to

```math
 R(a_i)^b D_{d-1}(R).
```

The remaining $d$ coordinates, after rescaling, give all evaluations of $R$ at the other nodes. By interpolation the linear form $`R(a_i)`$ has all coefficients nonzero. It is the unique linear factor unless $`d=3`$ in characteristic two, when there can be two. In that case squaring the diagonal transformation fixes each factor. A diagonal transformation fixing a linear form up to scalar must have equal entries on its support. Equality of squares of entries in characteristic two already gives equality. Varying $i$ forces equality of all $d+1$ entries. Varying $J$ proves the assertion, since any two indices can be kept. Inversion gives the same conclusion for $`\widehat D_{d,e}`$. Thus two different translations within the same test type cannot share this divisor.

**Opposite signs.** Equality of total degrees between a first-form divisor and a second-form divisor would force $`e+1=d`$. Take this case, and restrict to $`w_i=0`$ for one index $i$.

* For $`D_{d,e}`$ each surviving summand in (2) has a factor $`T-a_i`$. After division, the remaining form $R$ is the first cofactor form for degrees $`(d-1,e)`$ on the remaining nodes, up to nonzero constant and diagonal scaling. Indeed (1) now has $`P(a_i)=0`$. Use the value at $a_i$ as one coefficient coordinate, eliminate this row and divide the other rows by $`a_j-a_i`$. The restricted equation is $`R(a_i)^b D_{d-1}(R)`$ up to scalar. The factor $`R(a_i)`$ is nonconstant even on the torus of the other variables, since its expansion has multiple monomials with nonzero coefficients. For $`d\ge 3`$ the other factor is nonconstant there as well.
* For $`\widehat D_{d,e}`$ the restriction uses the top power of $`1/w_i`$ in the original discriminant. This takes the degree-one coefficient of the first cofactor form in that variable before applying $`D_d`$. It is the first cofactor form for degrees $`(d,e-1)`$ on the other nodes up to constant and diagonal scaling. Indeed the top row contribution imposes $`Q(a_i)=0`$, so write $`Q=(T-a_i)Q_0`$ and absorb the factors $`a_j-a_i`$ into the target coordinates. The resulting equation, after inversion and removal of the monomial unit, is reduced and irreducible on the torus of the other variables by Section 4.

These restrictions differ in reducibility or multiplicity except when $`d=2`$ and the characteristic is two. In that case $`r=3`$ and $`e=1`$. The stabilizer result shows that any shared divisor then occurs for at most one pair of tests, one of each sign.

## 6. Independent permutations of the roots

Work over the common function field $`K(X)`$. Take all the first and second forms from the $m$ tests, ignoring degrees zero and one. Each degree-$`d`$ form separately has geometric Galois group $`S_d`$, the full symmetric group. Indeed on the product of projective spaces in Section 3, a monic form has independent coefficient variables, with the other form contributing only independent variables. The splitting extension is the field in the ordered root variables, with symmetric subfield generated by the coefficients. This argument holds in every characteristic. We prove that the joint group is the full product.

At the generic point of one repeated-root divisor take the discrete valuation ring of the unit group there and complete it. We may enlarge the residue field by any finite separable extension while keeping the same uniformizer. Indeed lift the monic minimal polynomial of a primitive element and adjoin a root by quotienting by that polynomial. The resulting finite free algebra is complete, has the enlarged field modulo the uniformizer, and has no uniformizer torsion. Every nonzero element is a power of the uniformizer times a unit, by separatedness and the geometric series for lifting units. This gives a complete discrete valuation ring again. Choose a constant change of parameter if necessary to put all residual roots in the affine chart, and normalize the forms to be monic. Section 3 ensures that each pair has nonzero projective reductions at a divisor. Make all simple residual roots rational by such a finite separable extension. They lift by [Hensel's lemma](https://stacks.math.columbia.edu/tag/04GE). The remaining factor at a generic repeated-root divisor is quadratic with a double residual root. No second collision occurs in the same form, by the generic description in Section 4.

If this divisor occurs for only one form, the quadratic gives a transposition in that factor alone. In odd characteristic the discriminant has valuation one, so it cannot be a square. In characteristic two the double residual root is purely inseparable of degree two over the residue field at the divisor before the separable extension. In fact the generic monic form on this divisor can be written

```math
 (T^2+s)R(T),
```

with $s$ and the monic coefficients of $R$ independent. The quadratic is recovered rationally as the monic gcd with the derivative, as the remaining roots are simple. The companion form just adds independent variables. Thus $s$ has no square root in that field, or in its separable closure. The quadratic cannot split over our henselian field.

Here we used that a nonsplit separable quadratic has a nontrivial automorphism. Automorphisms of the compositum over the enlarged field inject into the joint group by restriction. Thus a locally isolated transposition suffices. We address the only possible overlap next.

### The characteristic-two overlap

Suppose two quadratics in the exceptional case of Section 5 have the same divisor. Take their cofactor representatives from (2), clearing the reciprocal form by multiplying by $`\prod_i w_i`$. Their middle coefficients are proportional by Section 5. Normalize these coefficients to be the same polynomial $D$ and write the two quadratics as

```math
 AT^2+DT+C,\qquad A'T^2+DT+C'.
```

The second one is the reciprocal test. The letters $A,C$ here denote coefficients. On a projective chart setting one of the $w_j$ to one, the two splitting extensions are the Artin–Schreier equations

```math
 z^2+z=AC/D^2,\qquad z'^2+z'=A'C'/D^2.                     \qquad (3)
```

Each is nontrivial locally by the preceding argument. We claim that $`AC+A'C'`$ is nonsquare in the function field of $`D=0`$.

To see this, set $`w_i=0`$ with $`i\ne j`$ and all other coordinates nonzero. On this face the second form, projectively, is an arbitrary quadratic in evaluation coordinates at the other three nodes after inversion and diagonal scaling, by the top-power calculation in Section 5 with $`e-1=0`$. The face equation $`D=0`$ therefore corresponds to an open set of the line of quadratics with zero middle coefficient. It is smooth and irreducible there. In particular the hypersurface $`D=0`$ in the chart allowing $`w_i=0`$ is smooth at the generic point of this face section, since a derivative along the face is nonzero. The coefficient ratio $`C'/A'`$ is a rational coordinate on the line. Hence $`A'C'=A'^2(C'/A')`$ restricts to a nonsquare in its function field. The first form vanishes at $`a_i`$ on the face, so $`C=Aa_i^2`$ on the section. Thus $`AC`$ restricts to a square. The sum restricts to a nonsquare. If it were square on the hypersurface its square root would be regular at the generic point of the section by the discrete valuation there, giving a square on restriction. This proves the claim.

The nonsquare stays nonsquare under the separable extension. For the valuation with uniformizer $D$, a sum $`z^2+z`$ of valuation $`-2`$ has square leading residue after multiplication by $`D^2`$. Therefore the sum of the two right sides of (3) is not of this form. The two quadratic extensions are distinct. Indeed if equal, the nontrivial automorphism would add one to each root, fixing their sum. Their compositum thus allows each swap separately, with all other forms already split locally.

This proves that for each factor the joint group contains a transposition supported only in that factor. Conjugation, using the surjectivity onto the factor, supplies all its transpositions. These generate the full direct product, as claimed.

## 7. Counting simultaneous tests with uniform error

Return to $`\mathbb F_q`$. We include the dependence on the number of tests since an error with an arbitrary constant for each $m$ would not give Theorem 1. In this section $`C_r>1`$ can increase from line to line. For any nonempty sublist of $s$ tests let

```math
 N=\prod_{(k,u)\text{ in the sublist}}k!(r-k)!\le (r!)^s.
```

We show that the fraction passing every test in the sublist is

```math
 1/N+O_r(C_r^s q^{-1/2}).                                  \qquad (4)
```

It suffices to work with $`q>N^2`$, since otherwise the error can cover one. Work in a rational affine chart with $r$ variables $x$ of the projective space $`\mathbb P(A)`$, using a basis of $A$ over $`\mathbb F_q`$. On a nonempty open set all forms are separable, have full affine degree and satisfy the open conditions of Section 3. Their monic coefficients are rational functions of $x$ over $`\mathbb F_q`$ with degrees bounded in terms of $r$ alone. Indeed the system in $A$ uses a fixed linear multiplication for each translation and a matrix of size bounded by $r$. The nonvanishings of the norm, selected minors, leading coefficients, discriminants and resultants (including avoidance of the nodes) exclude at most $`O_r(s q^{r-1})`$ points along with the chart boundary. This uses the polynomial zero bound on a finite grid.

Over the generic point there are $N$ ways of ordering all root lists. Choose a linear combination of their entries with coefficients in $`\mathbb F_q`$ that separates the $N$ orderings. Each pair excludes at most a fraction $`1/q`$ of choices, so this is possible. Form the monic polynomial in $Y$ whose roots are these $N$ values. It has coefficients in $`\mathbb F_q(x)`$ by separate symmetry. By Section 6 the geometric group acts transitively on these orderings, so it is irreducible even over $`K(x)`$.

After clearing denominators and removing content we obtain an absolutely irreducible hypersurface equation $`H(x,Y)`$ of total degree at most $`C_r^s`$. For the degree bound, the symmetric expressions have total root degree at most $N$. Expressing each in the elementary symmetric functions preserves weighted degree, with weight $j$ for the $j$-th elementary symmetric function. Clearing the product of all coefficient denominators, each raised to power $N$, therefore costs degree $`O_r(sN)`$. For absolute irreducibility use Gauss's lemma. Content cannot appear after extending the finite field of constants, since the product of a common factor's distinct normalized conjugates would give a common factor over $`\mathbb F_q`$.

Discard the zeros of the leading coefficient and the discriminant in $Y$ of $H$, and any cleared denominators. Together with the earlier exclusions these cost at most $`O_r(C_r^s q^{r-1})`$ base points, since the discriminant degree is bounded quadratically in the total degree. Even counting $q$ choices of $Y$ for an identically vanishing specialization needs care. On the original good open set the leading coefficient is a unit: before removing content it is a product of denominators, and we can take all those denominators nonvanishing there. To count hypersurface points above the entire excluded locus, let $g(x)$ be the product of the excluded nonzero polynomials. The intersection $`H=g=0`$ has dimension at most $`r-1`$ and degree sum at most $`\deg H\deg g\le C_r^s`$ by Bézout, since $H$ is absolutely irreducible of positive $Y$-degree. It therefore has $`O_r(C_r^s q^{r-1})`$ rational points. The elementary bound used here for a component of dimension $a$ and degree $b$ is $`bq^a`$. Induct on dimension by slicing with the $q$ rational values of a nonconstant coordinate, using the degree sum bound for a hyperplane section. Components may be taken over the algebraic closure.

For an absolutely irreducible affine hypersurface of degree $`\delta`$ in dimension $`r+1`$, the [Cafure–Matera estimate](https://arxiv.org/abs/math/0405302), also stated as [Theorem 3 in Slavov](https://arxiv.org/pdf/1703.05062#page=2), bounds the error from $`q^r`$ by

```math
 (\delta-1)(\delta-2) q^{r-1/2}
       +5\delta^{13/3}q^{r-1}.
```

Thus the number of points on the remaining hypersurface is $`q^r+O_r(C_r^s q^{r-1/2})`$. At each remaining base point the specialized linear combinations still separate all orderings, and a combination is rational exactly when its ordering is fixed by Frobenius. This means every root is rational. Consequently the fiber has $N$ rational points if every test passes and zero otherwise. Dividing by $N$, restoring the excluded targets with their error bound, and normalizing by $`|G|`$ proves (4).

Inclusion-exclusion over the original list gives Theorem 2. The error sum is bounded by $`O_r((1+C_r)^m q^{-1/2})`$. This finishes both proofs.
