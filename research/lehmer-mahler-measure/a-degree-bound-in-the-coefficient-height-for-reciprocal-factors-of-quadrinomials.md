# A degree bound in the coefficient height for reciprocal factors of quadrinomials

Let $`P\in\mathbb Z[X]`$ have exactly four nonzero terms. Remove any initial monomial and divide the coefficients by their gcd. Suppose $`P`$ is not reciprocal up to sign. Write
```math
       P(X)=P_0(X^\ell),\qquad P_0=c_0+c_1X^a+c_2X^b+c_3X^D,
       \qquad 0\lt a\lt b\lt D,\quad (a,b,D)=1,\quad C=\max_i |c_i|.
```
For every $`\eta>0`$ there are effective constants $`A_\eta,B_\eta`$ independent of the exponents **and of the coefficients** with the following alternative. If $`\alpha`$ is a nontorsion root conjugate to its inverse and $`\beta=\alpha^\ell`$, then
```math
       [\mathbb Q(\beta):\mathbb Q]\le A_\eta
       \quad\text{or}\quad
       D\le B_\eta(1+\log C)^{2+\eta}.
```
In fact the normalized degree of the **host itself** satisfies $`D\ll_\eta(1+\log C)^{2+\eta}`$ in both branches. Thus at fixed $`C`$ there are only finitely many entire primitive hosts $`P_0`$ with any reciprocal nontorsion factor. The bound permits a direct exclusion when a displayed four-term host has much larger primitive width. If $`\alpha`$ is Salem its degree equals the degree of $`\beta`$. All constants are independent of the discarded exponent factor $`\ell`$.

## Excluding the positive-dimensional cosets

Set $`F=c_0+c_1Y_1+c_2Y_2+c_3Y_3`$ on the three-dimensional torus, and $`\phi(t)=(t^a,t^b,t^D)`$. No nonzero power of $`\beta`$ is rational, since the conjugation taking $`\beta`$ to $`\beta^{-1}`$ would give $`\beta^j=\beta^{-j}`$. Thus the four nonzero terms of $`F(\phi(\beta))=0`$ have no vanishing proper subsum. A vanishing pair would give a rational power and a vanishing triple would leave a single nonzero term.

More generally, at a point with this property on a Laurent polynomial of full support rank, no positive-dimensional torus coset through the point is contained in its zero locus. Indeed group the monomials by their characters on the translating subtorus. At least two different characters occur because the support differences have full rank. Linear independence of distinct characters forces a proper subsum to vanish on the coset and hence at the point.

By reciprocity $`z=\phi(\beta)`$ lies in $`V(F,F^\iota)`$, where inversion sends each variable to its inverse. The two Laurent polynomials are absolutely irreducible and nonassociate: their supports are a tetrahedron and its reflection, which are not translates. Every component of the intersection therefore has codimension at least two. For any component $`W`$ containing $`z`$, the coset argument puts $`z`$ in $`W^\circ`$, the complement of the positive-dimensional cosets contained in $`W`$.

## A height-uniform two-dimensional section

Apply the quantitative rank-one intersection theorem of Amoroso, Sombra and Zannier with $`N=3`$. The equations after clearing monomials have degrees at most three and coefficient heights $`O(1+\log C)`$. The monomial curve is injectively parametrized by primitivity of $`(a,b,D)`$, with size $`D`$. For each $`0<\epsilon<1`$, either $`D^{(1-\epsilon)/2}\ll_\epsilon 1+\log C`$ or a bounded-degree torsion hypersurface contains the point. In the latter case its character equation is $`y^u=\omega`$ with $`u`$ of bounded size depending only on $`\epsilon`$. Since $`\beta`$ is nontorsion this forces $`u\cdot(a,b,D)=0`$ and $`\omega=1`$. Dividing $`u`$ by its content gives a bounded primitive character annihilating the entire curve. Choose $`\epsilon=\eta/(2+\eta)`$ to obtain the asserted power $`2+\eta`$ in the first case. [Amoroso, Sombra and Zannier, Theorem 2.3 and Remark 2.4](https://arxiv.org/pdf/1412.8059#page=5).

In the second case choose an integral basis for the kernel torus. Only finitely many primitive characters occur, so the three original coordinates become fixed-size monomials in two variables, uniformly in $`C,D`$. The curve has primitive exponents $`(u_1,u_2)`$ in these new coordinates, since injectivity persists. The restriction $`F_2`$ of $`F`$ has four distinct terms (their sections have distinct exponents) and support of affine rank two (the restricted coordinate characters generate the character lattice). Consider $`w=(\beta^{u_1},\beta^{u_2})`$. Nondegeneracy of the four summands again excludes any positive-dimensional coset in $`V(F_2)`$ passing through $`w`$.

Take a rational irreducible factor $`G`$ of $`F_2`$ vanishing at $`w`$. A segment-supported factor is impossible: over the algebraic closure its zero set is a union of positive-dimensional cosets in $`V(F_2)`$. A two-dimensional reciprocal $`G`$ would force $`F_2`$ itself to be reciprocal up to a Laurent unit by the four-vertex Newton polygon argument, hence its one-variable specialization $`P_0`$ would be reciprocal up to sign. Thus $`G`$ and $`G^\iota`$ have no common geometric component. Both vanish at $`w`$. Clearing monomials in $`F_2`$ gives an ordinary polynomial of bounded total degree. Translate $`G`$ to an ordinary factor, whose degree is consequently bounded, and clear monomials for its inverse. Bézout now bounds the number of common isolated points in the torus by a constant depending only on $`\epsilon`$. These equations are rational, so $`[\mathbb Q(w):\mathbb Q]`$ is at most this constant. Finally $`\mathbb Q(w)=\mathbb Q(\beta)`$ because the two new exponents are coprime. This proves the large-width alternative. [Four vertices and inversion on a parallelogram](reciprocal-factors-in-finite-rank-torus-models-of-sparse-polynomials.md#inversion-at-the-last-hypersurface).

## Bounding the whole host degree in the remaining branch

Order the exponents as $`e_1=D>e_2>e_3>e_4=0`$, relabel the coefficients, and let $`U_j=\sum_{i\le j}c_i\beta^{e_i-e_j}`$ for $`1\le j\le3`$. Each $`U_j`$ is nonzero by the absence of vanishing proper subsums. Write $`C_v=\max_i|c_i|_v`$. At every place with $`|\beta|_v>1`$ the complementary $`4-j`$ terms give
```math
      |\beta|_v^{\,e_j-e_{j+1}} |U_j|_v\le (4-j)^{\delta_v} C_v ,
```
where $`\delta_v=1`$ at infinity and zero elsewhere. When $`|\beta|_v\le1`$, use the defining $`j`$ terms to get $`|U_j|_v\le j^{\delta_v} C_v`$. Sum the logarithms with local-degree weights over all places. The contributions from $`U_j`$ cancel by the product formula. Next sum over the three gaps. At each archimedean place the three factors contribute $`\log(3!)`$, whether they occur in increasing or decreasing order. Since the coefficients are primitive rational integers, the weighted sum of $`\log C_v`$ is $`\log C`$. This gives the whole-width inequality
```math
                       D h(\beta)\le3\log C+\log6 .
```
This is the product-formula argument of the lacunary gap principle, keeping the sizes of both groups of terms. If $`\deg\beta\le A_\eta`$, the height of the nontorsion number $`\beta`$ is bounded below by a positive constant depending only on $`A_\eta`$, by Northcott. Thus $`D\ll_\eta1+\log C`$ in that branch, proving the host-width bound in all cases. Combined with its entry condition $`D^{(1-\epsilon)/2}\gg_\epsilon1+\log C`$, the same estimate bounds $`D`$ by a constant in the large-width branch itself. [Avendaño, Krick and Sombra, Lemma 2.3](https://www.maia.ub.edu/~sombra/publications/factorizacion/AvKrSo06.pdf#page=11).

## Consequences for Mahler measure

Set $`E=\mathbb Q(\alpha)`$, $`K=\mathbb Q(\beta)`$ and $`v=N_{E/K}(\alpha)`$. Then $`v^\ell=\beta^{[E:K]}`$. Writing $`h`$ for absolute logarithmic height gives the exact identity
```math
       \log M(\alpha)=[K:\mathbb Q]h(v)
                    =[K:\mathbb Q(v)]\log M(v),
       \qquad v\ \text{nontorsion}.
```
In the bounded-degree alternative this gives an absolute gap depending only on $`\eta`$ by Northcott; it is uniform even when $`\ell`$ and $`C`$ grow. In general take $`\eta=1`$ and enlarge an absolute constant in $`B_0=C_0(1+\log C)^3`$ so that $`[K:\mathbb Q]\le B_0`$ and $`B_0\ge16`$. Dobrowolski's lower bound applied to $`v`$ then gives an absolute constant $`c>0`$ such that
```math
           \log M(\alpha)\ge c\left(\frac{\log\log B_0}{\log B_0}\right)^3.
```
The function decreases beyond a fixed threshold, and bounded degrees can be absorbed into $`c`$. Nonunits already have measure at least two. For Salem roots, powering keeps the unique exterior conjugate distinct from all others and all power fibers have the same size. Thus the degree bound applies directly to $`\alpha`$. [Dobrowolski's theorem](https://doi.org/10.4064/aa-34-4-391-401).

There is also an exponent cost for a factor of very small measure. The four monomials at $`\beta`$ have rational rank three unless three of them already satisfy a rational relation. In that exceptional case a three-term relation $`A+B\beta^i+C\beta^j=0`$, with nonzero coefficients and distinct nonzero $`i,j`$, and its inverse give
```math
       AB(\beta^i+\beta^{-i})=C^2-A^2-B^2 .
```
A power of $`\beta`$ then lies in a field of degree at most two, and the same norm identity gives an absolute gap for $`\alpha`$. Otherwise the four-term relation has a unique primitive coefficient vector up to sign. The three-by-three minors of its conjugate evaluation matrix bound its height by $`\log C\le\log(3!)+3D h(\beta)`$. Indeed each row has logarithmic projective height at most $`D h(\beta)`$, and the determinant expansion costs at most $`3!`$ at infinity. [Minor-height proof](a-sparse-division-line-gap-without-field-torsion-bounds.md#a-minimal-rational-dependence-among-powers).

Consequently, along any sequence of these hosts and reciprocal roots with $`\log M(\alpha)\to0`$, the primitive widths $`D`$ tend to infinity and, for every $`0<\epsilon<1`$, eventually
```math
 \log C\gg_\epsilon D^{(1-\epsilon)/2},\qquad
 D\gg_\epsilon \big(1/h(\beta)\big)^{2/(1+\epsilon)} .
```
The first assertion follows because the bounded-degree branch gives a gap, and the second combines the first with the minor bound. In particular bounded coefficients, or even coefficients of subcritical exponential growth in the primitive width, cannot yield a counterexample in the nonreciprocal four-term class. The even-degree reduction still permits reciprocal hosts and signed witnesses with arbitrarily many terms.

Writing $`m=\log M(\alpha)`$, the degree-free measure estimate also gives $`\log\log C\gg m^{-1/3}\log(1/m)`$ on any such sequence tending to zero. Indeed $`y=\log B_0`$ must tend to infinity and must satisfy $`y/\log y\gg m^{-1/3}`$. Thus a small measure would require doubly exponential coefficient growth in this four-term nonreciprocal presentation.

## Bounded linear relations on the whole support at higher term counts

The same quantitative theorem controls the exponents of the original host, even when its coefficient list varies. Let $`k\ge3`$ be the exact term count. Normalize the exponents to $`0=e_0<e_1<\cdots<e_{k-1}=D`$ with $`\gcd(e_1,\ldots,e_{k-1})=1`$, and put $`e=(e_1,\ldots,e_{k-1})`$. Suppose the relation at a nontorsion reciprocal root $`\beta`$ has no vanishing proper subsum. For each fixed $`k,\eta>0`$ (with $`k`$ integral) there is a finite list of rational subspaces of $`\mathbb Q^{k-1}`$ depending only on $`k,\eta`$, such that either
```math
            D\ll_{k,\eta}(1+\log C)^{\,k-2+\eta}
```
or $`e`$ belongs to a listed subspace of dimension $`r\le\lfloor k/2\rfloor`$. If the host is nonreciprocal up to sign, then $`2r<k`$ whenever $`r\ge2`$. Membership gives $`k-1-r`$ independent integer linear relations on the original exponent vector, with coefficients uniformly bounded in terms of $`k,\eta`$. The coefficients of the host do not enter the list. Thus this controls the support of the host as well as the support rank of an auxiliary factor.

Start in the torus of dimension $`k-1`$ as before. At any node of the descent, retain the whole host $`F`$, restricted to the current connected subtorus of dimension $`j`$. Its $`k`$ characters stay distinct because their sections are the original distinct powers. Their differences span the character space since the original coordinate characters restrict surjectively onto the character lattice. Thus its support has full affine rank and the point lies on no positive-dimensional coset contained in $`V(F)`$, by the proper-subsum argument.

Pick a rational irreducible factor $`G`$ through the point. If $`G^\iota`$ is an associate, its Newton polytope must have full dimension $`j`$: otherwise a positive-dimensional subtorus would act by scalar multiplication on $`G`$, and its orbit through the point would be a coset in $`V(F)`$. The [vertex bound and its equality case](reciprocal-factors-in-finite-rank-torus-models-of-sparse-polynomials.md#counting-vertices-at-equality) now give the claimed bound on $`j`$, including the strict case. The rational cocharacter space of this torus is one of the listed subspaces.

If $`G,G^\iota`$ are nonassociate and $`j\ge2`$, their intersection has codimension at least two, contains the point, and the point lies in the required coset complement for each component through it. At each node the degrees of the character monomials are bounded, after shifts, in terms of the bounded coordinate maps above this node. The primitive coefficients of $`G`$ have logarithmic height $`O_{k,\eta}(1+\log C)`$. Indeed write the shifted $`F`$ as a product of primitive integral factors and a constant. Their coordinate degrees are at most those of $`F`$. Substitute successive powers of one variable using a fixed radix bigger than these degrees. This preserves every coefficient, respects multiplication, and gives bounded ordinary degree. The specialized factor has Mahler measure at most that of the specialized $`F`$, which is at most $`kC`$. The ordinary coefficient bound by a binomial coefficient times measure proves the assertion. The inverse factor has the same coefficient bound.

Apply the quantitative intersection theorem in dimension $`j`$ with $`\epsilon=\eta/(k-2+\eta)`$. The norm of the current primitive cocharacter is comparable to $`D`$ since its injection into the original lattice is one of finitely many bounded matrices. In the small-width branch the resulting power of $`1+\log C`$ is $`(j-1)/(1-\epsilon)\le k-2+\eta`$. In the other branch descend along a nonzero bounded primitive character. Choosing one integral coordinate map per kernel produces only finitely many children, independently of the coefficient list, and lowers $`j`$. When $`j=1`$, the primitive cocharacter is a generator up to sign, so its image $`e`$ is itself bounded. This completes the induction.

For a Salem root of degree at least four the proper-subsum hypothesis is automatic at up to seven terms. Otherwise both a vanishing subsum and its complement are nonempty, and one contains at most three terms. One or two terms are impossible. A three-term relation gives a power of degree at most two by the trace identity above, contrary to preservation of the Salem degree under powers. In particular, outside the stated primitive-width bound every nonreciprocal **six-term** host with a Salem root lies in one of finitely many two-parameter exponent families independent of its coefficients. Every seven-term host with such a root similarly lies in a family of at most three parameters. Bounding Salem degrees on the remaining varying families is still necessary for a full gap.
