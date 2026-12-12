# Reciprocal factors in finite-rank torus models of sparse polynomials

Fix a bound $`k`$ for the number of terms and $`C`$ for the absolute values of the integer coefficients of a nonzero polynomial $`P`$. The exponents are unrestricted. Discard any initial monomial. Call $`P`$ reciprocal up to sign if $`X^{\deg P}P(1/X)=\pm P(X)`$. A reciprocal root here means a nonzero algebraic number conjugate over $`\mathbb Q`$ to its inverse.

Every nontorsion reciprocal root $`\alpha`$ of $`P`$ satisfies
```math
             G(\alpha^{a_1},\ldots,\alpha^{a_r})=0
```
for a Laurent polynomial $`G`$ from a finite list depending only on $`k,C`$. Here $`G`$ is rationally irreducible and reciprocal up to a Laurent unit, its support has affine rank $`r\ge1`$, and its section $`G(T^{a_1},\ldots,T^{a_r})`$ is not identically zero. The exponent directions $`a_i`$ can vary freely. One has $`2r\le k`$. If the host $`P`$ is not reciprocal up to sign, then **$`2r<k`$ whenever $`r\ge2`$**.

In particular all nontorsion reciprocal roots of all nonreciprocal hosts with at most four terms and coefficient bound $`C`$ are powers or roots of powers on finitely many fixed algebraic lines: for each such $`\alpha`$ there are $`a\ne0`$ and a member $`\beta`$ of a fixed finite set with $`\alpha^a=\beta`$. Only finitely many Mahler measures occur among them. Only finitely many Salem numbers occur as roots at all. The term count counts nonzero coefficients before any factorization.

## Specializing at a reciprocal point

Use one torus coordinate per nonconstant monomial of $`P`$. Its coefficient list gives an affine linear form $`F`$ from a finite list; its exponent vector gives a homomorphism $`\phi:\mathbb G_m\to\mathbb G_m^s`$, with $`P(T)=F(\phi(T))`$. Factor $`F`$ and its inversion $`F^\iota(y)=F(y^{-1})`$ over the rational Laurent polynomial ring. Two distinct rational irreducible factors have no common geometric hypersurface component, since a shared absolute factor brings along its Galois orbit. If the curve hits their intersection at any nontorsion parameter, the rank-one unlikely-intersection theorem supplies a bounded nonzero character $`b`$ with $`b\cdot e=0`$ for the exponent vector $`e`$ of the curve. Indeed the theorem gives a multiplicative relation on the coordinates of the point, and its parameter is nontorsion. Restrict to the connected kernel of the primitive vector in this direction by an integral change of basis and refactor there. [Amoroso, Leroux and Sombra, Theorem 3.1](https://www.maia.ub.edu/~sombra/publications/Surdetermine/SparsePolys.pdf#page=11).

At each stage use all pairwise intersections among distinct rational irreducible factors of $`F F^\iota`$. Only finitely many restrictions are possible at each node because the varieties at that node are fixed, and each step lowers the dimension. The section of $`F`$ stays equal to the same nonzero host up to monomials. At termination different rational irreducible factors have disjoint nontorsion root sets on the curve. Choose the factor $`G`$ of $`F`$ vanishing at $`\phi(\alpha)`$. Since $`G`$ and $`\phi`$ are rational, $`G(\phi(\alpha^{-1}))=0`$, so $`G^\iota(\phi(\alpha))=0`$. Thus $`G^\iota`$ and $`G`$ are associates. Express $`G`$, up to translation of its support, in a basis of the saturated lattice spanned by the differences in that support. This gives a full-dimensional model on $`r`$ coordinates from a finite list. Its section cannot vanish identically since it divides a nonzero section. A rank-zero monomial cannot vanish at the point. [Simultaneous specialization and multiplicities](a-uniform-gap-for-factors-isolated-by-sparse-polynomial-arithmetic.md).

## Counting vertices at equality

Write $`F=GU`$ at the terminal node and denote their Newton polytopes by $`N_F,N_G,N_U`$. Leading forms multiply, so $`N_F=N_G+N_U`$ as a Minkowski sum. Reciprocity makes $`N_G`$ centrally symmetric. In dimension $`r`$ it has at least $`2r`$ vertices: the vectors from the center to one vertex of each opposite pair span $`r`$ dimensions. The sum $`N_F`$ has at least as many vertices as $`N_G`$, since its normal fan refines that of each summand; equivalently, choose a generic linear functional exposing each vertex and recover its unique maximizer in each summand. Specializing the original linear forms to subtori only identifies terms, hence $`N_F`$ has at most $`k`$ vertices.

Suppose $`k=2r`$ and $`r\ge2`$. All inequalities are equalities, and the support of $`F`$ consists exactly of the vertices of $`N_F`$. The two polytopes have the same affine dimension. Otherwise the projection of $`N_F`$ modulo the direction space of $`N_G`$ has two distinct exposed vertices. The preimage face above each is the sum of $`N_G`$ and a face of $`N_U`$, with at least $`2r`$ vertices each. In the common direction space the normal fans of $`N_F,N_G`$ now coincide, since a proper refinement would increase the number of full-dimensional cones.

The polytope $`N_G`$ with $`2r`$ vertices is an affine cross-polytope, with opposite vertices in $`r`$ independent directions. For $`r=2`$ the corresponding polygon $`N_F`$ is a parallelogram because its opposite edges are parallel. For $`r\ge3`$ it is a translate and positive dilation of $`N_G`$. To see this, corresponding edges are parallel. On each triangular face all three edge-length ratios must be equal by the closing vector equation. Each facet is a simplex, and adjacent facets share at least one edge. The connected facet graph transmits the same ratio to all edges. Integration along edge paths gives the claimed dilation. In either case the vertices of $`N_F`$ occur in independent opposite pairs about one center.

## Inversion at the last hypersurface

It remains to check the coefficients, since a symmetric support alone does not imply reciprocity. Work in the saturated direction lattice of $`N_F`$, after removing translations. For $`r=2`$ the four corners of a lattice parallelogram give
```math
                 A+B Y+C Z+D YZ
```
in the two monomials from adjacent edge vectors. The corresponding map of two-dimensional tori is finite and surjective. If $`AD=BC`$, the polynomial splits into binomials. Every geometric factor after monomial pullback is then a binomial in a single character, and every rational irreducible factor is supported on a segment since its conjugates have parallel supports. This contradicts rank two for $`G`$. Otherwise the displayed bilinear polynomial is absolutely irreducible. Since $`G`$ is common to $`F`$ and $`F^\iota`$, the finite monomial map sends a geometric component of their common hypersurface onto a hypersurface in the intersection of the bilinear polynomial and its inverse. They must be associates. Coefficient comparison gives $`(D,C)=\epsilon(A,B)`$ with one sign $`\epsilon=\pm1`$.

For $`r\ge3`$, double the lattice exponents by pulling back under coordinatewise squaring, and center the support by an integral monomial. The vertices now have exponents $`\pm u_i`$ for linearly independent integer vectors $`u_1,\ldots,u_r`$. A further finite monomial map puts the equation downstairs in the form
```math
              F_0=\sum_{i=1}^r (A_iY_i+B_iY_i^{-1}),\qquad A_i B_i\ne0 .
```
This polynomial is absolutely irreducible. Over $`\mathbb C(Y_2,\ldots,Y_r)`$, the quadratic obtained by multiplying by $`Y_1`$ has discriminant $`S^2-4A_1B_1`$, where $`S=\sum_{i=2}^r(A_iY_i+B_i/Y_i)`$. Regard $`S`$ as a function of $`Y_2`$, with nonconstant additive term from $`Y_3,\ldots,Y_r`$. Each of the two level equations $`S=\pm2\sqrt{A_1B_1}`$ then has two simple nonzero roots over the algebraic closure of $`\mathbb C(Y_3,\ldots,Y_r)`$: its quadratic discriminant is nonzero because the additive term is nonconstant. The two levels are disjoint. The discriminant therefore has simple zeros and is not a square. The unit leading coefficient and Gauss's lemma give irreducibility in the Laurent ring. The common hypersurface survives the finite pullback and has hypersurface image under the finite map to the $`Y_i`$. Consequently $`F_0`$ and $`F_0^\iota`$ are associates. Their centered supports force the associating monomial to be constant, and inversion forces that constant to be a sign. Undoing the coordinate maps gives $`F^\iota=\pm y^v F`$ for some character $`v`$. For the squaring pullback this descent also follows directly by pairing the original coefficients at opposite support vertices. Specializing along $`\phi`$ shows the actual host $`P`$ is reciprocal up to sign. This proves the strict inequality.

## Finite measures for four terms and the fifth-term threshold

When $`k\le4`$ and the host is not reciprocal up to sign, the surviving rank is one. Thus $`\alpha^a=\beta`$ where $`\beta`$ is a nontorsion root of a member of a fixed finite list of univariate polynomials; $`a=0`$ would make the entire section zero. By inverting $`\beta`$ we may assume $`a>0`$. Put $`E=\mathbb Q(\alpha)`$, $`K=\mathbb Q(\beta)`$, $`h=[E:K]`$ and $`u=N_{E/K}(\alpha)`$. Then $`u^a=\beta^h`$. For the absolute logarithmic height $`h_{\rm abs}`$ this gives
```math
       \log M(\alpha)=[E:\mathbb Q]h_{\rm abs}(\alpha)
                      =[K:\mathbb Q]h_{\rm abs}(u).
```
Every such measure is at most $`kC`$ before taking logarithms, by multiplicativity for primitive integer factors and the coefficient length of the host. In each fixed field $`K`$, Northcott's theorem leaves finitely many $`u`$ of this bounded height. Each is nontorsion. This proves finiteness of all reciprocal root measures, even for nonunits. Combined with Smyth's lower bound for nonreciprocal algebraic integers and the elementary measure bound two for nonunits, it gives a common gap above one for **all** factors in this class. For a Salem number $`\alpha`$, distinct conjugates cannot have equal $`a`$th powers: the fiber over the unique expanding conjugate power has cardinality one, and fiber cardinalities are equal by Galois transitivity. Hence its degree is bounded by the maximum degree of the finite set of $`\beta`$. Its measure is bounded, so Northcott also gives finiteness of the Salem numbers themselves. [Smyth's bound and the even-degree reduction](forcing-even-degree-in-lehmers-problem.md).

At five terms one can disguise every reciprocal quadrinomial of the form
```math
     P_0=A+B X^a+\epsilon X^b(B+A X^a),\qquad
     0\lt a\lt b,\qquad A B\ne0,\quad |A|\ne|B|,\quad\epsilon=\pm1 .
```
Multiplication by $`A-BX^a`$ gives
```math
 (A-BX^a)P_0=A^2-B^2X^{2a}
        +\epsilon X^b\big(AB+(A^2-B^2)X^a-ABX^{2a}\big).
```
This has at most five terms and is not reciprocal up to sign, since $`P_0`$ is reciprocal up to sign and the binomial multiplier is not. Its coefficients stay bounded when $`A,B`$ are bounded. Thus moving from four to five terms already includes the full reciprocal quadrinomial factor problem at fixed coefficient bound. For $`|A|=|B|`$ the reciprocal quadrinomial splits into binomials with torsion roots, so omitting that case costs no nontorsion roots. The general even-degree problem admits hosts of unbounded support and gives no fixed $`k,C`$ for this finite-list argument.

In fact the threshold for finiteness of Salem numbers is sharp, already with coefficient bound four. For each $`b\ge3`$ take
```math
       S_b=X^b(X-2)+(1-2X),\qquad
       (1+2X)S_b=1-4X^2-2X^b-3X^{b+1}+2X^{b+2}.
```
The right side has exactly five terms and is not reciprocal up to sign. On the unit circle $`|X-2|=|1-2X|`$. For $`0<\lambda<1`$, Rouché's theorem gives exactly one exterior root of $`X^b(X-2)+\lambda(1-2X)`$, with multiplicity. Passing to the limit shows $`S_b`$ has at most one strictly exterior root. It has a real one $`\tau_b`$ strictly between two and $`5/2`$ by the signs at those endpoints. The real equation is $`(x-2)/(2x-1)=x^{-b}`$. The left side increases strictly for $`x>2`$ and the right side decreases, so $`\tau_b`$ decreases strictly with $`b`$ and tends to two. The monic polynomial $`S_b`$ is reciprocal with constant one. Its only possible interior root is $`\tau_b^{-1}`$, and the unit $`\tau_b`$ requires an interior conjugate. It cannot be a reciprocal quadratic unit, since its trace would be an integer strictly between $`2+1/2`$ and $`5/2+2/5`$. Hence every $`\tau_b`$ is Salem. This gives infinitely many distinct Salem numbers of unbounded degree in the five-term class. Their limit is two; this example concerns the sharp term threshold for finiteness.

For four terms, the quantitative intersection theorem also bounds the primitive width of the entire nonreciprocal host by a power of the logarithm of the largest coefficient. The [coefficient-height bound](a-degree-bound-in-the-coefficient-height-for-reciprocal-factors-of-quadrinomials.md) gives the proof. The [exact checks](verify_sparse_end_gap_bounds.gp) cover bilinear inversion, the five-term Salem construction and power substitutions preserving a four-term witness.
