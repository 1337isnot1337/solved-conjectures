# Separation on a general line for compressed Gorenstein algebras

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026 · [Issue 3223](https://github.com/1337isnot1337/solved-conjectures/issues/3223)

**Research draft, awaiting independent review.** The degree-$`d`$ equations of a compressed ternary Gorenstein algebra of socle degree $`2d-1`$ embed a general line. In particular a binary functional witnessing failure of middle multiplication cannot have an apolar quadratic, for any corank or minimal presentation. This is a partial result on [Migliore and Zanello, Question 3.8](https://arxiv.org/pdf/0803.3413#page=10). In the [odd compressed reduction](https://arxiv.org/pdf/1302.5742#page=4), the full problem asks for the complete linear system on that line. An embedding can use a proper subsystem.

The [abstract of Ueoka's quadratic residue note](https://doi.org/10.5281/zenodo.21763648) describes the identification of two roots by the Pfaffian morphism, excludes a tangent case under its hypotheses, and leaves a squarefree correspondence. See also the [spectral](https://doi.org/10.5281/zenodo.21764566) and [normalization](https://doi.org/10.5281/zenodo.21766506) notes. The argument here studies the whole fibre of the morphism over a moving point of a line. It uses no classification of double covers.

## 1. A plane morphism

Work over an algebraically closed field of characteristic zero.

**Lemma.** Let $`\phi:\mathbb P^2\to\mathbb P^n`$ be a morphism given by forms of one positive degree $`d`$ without common zeros. Suppose each scheme fibre over the image is contained in a finite intersection of plane conics, meaning the common zero scheme of a collection of quadrics with finite support. Then the restriction of $`\phi`$ to a general line separates every pair of distinct points and every tangent direction on the line.

*Proof.* The map is finite onto its image. A contracted curve would have degree zero for $`\phi^*\mathcal O(1)=\mathcal O(d)`$. Write $`f`$ for its degree. Over a dense open subset of the image the map is finite étale of degree $`f`$, by separability. Two general members of a system of conics with finite base locus have no common component. By Bézout, $`f\le4`$.

The locus of directions killed by the differential has dimension at most one in the incidence of points and lines. Indeed, the differential has rank two at a general point, at rank one there is only one kernel direction, and the rank-zero locus is finite. On a curve of rank-zero points the map would be constant by characteristic zero. This proves the assertion about tangent directions.

Assume that a general line $`B`$ contains distinct points $`p,q`$ with the same image. The variety of ordered distinct pairs with the same image is finite to one over the first point. It has dimension at most two. Pairs over the complement of the étale open above have dimension at most one, so their joining lines cannot fill the dual plane. It follows that on a general $`B`$ there are finitely many such pairs, at least one, and they are over the étale open.

In $`B\times\mathbb P^2`$ let $`Z`$ be the reduced closure of the family
```math
                   (p,q),\qquad \phi(p)=\phi(q),
```
over the open part of $`B`$ mapping into that étale open. Include the diagonal $`q=p`$. Write $`\pi,\rho`$ for the two projections of $`Z`$. This is a finite flat family of length $`f`$ over $`B`$. Indeed it is closed in the finite base change of the map, and all its components dominate the smooth curve $`B`$, so its direct image algebra is torsion-free and hence locally free. Every fibre $`Z_p`$ is contained scheme-theoretically in the fibre of $`\phi`$ over $`\phi(p)`$. In particular no subscheme of length three in $`Z_p`$ can lie on any line. All quadrics cutting out the containing finite scheme would then vanish on that line.

On $`Z`$ the two pullbacks of $`\mathcal O(d)`$ are isomorphic since $`\phi\pi=\phi\rho`$, viewing $`B`$ inside the plane. Thus
```math
               \deg \rho^*\mathcal O(1)=\deg\pi^*\mathcal O_B(1)=f.          \tag{1}
```
Let $`Z'`$ be the reduced union of all components other than the diagonal. No component of $`Z'`$ maps into $`B`$ by $`\rho`$, by the finiteness of the pairs on $`B`$. The pullback of the equation of $`B`$ to $`Z'`$ has degree $`f-1`$ by (1). It has two distinct zeros, the ordered pairs $`(p,q)`$ and $`(q,p)`$ for a collision on $`B`$. This excludes $`f\le2`$.

Let $`S_j`$ denote the space of ternary forms of degree $`j`$. For $`f=3,4`$ consider the bundle $`E`$ on $`B`$ of conics through the family, with exact sequence
```math
  0\longrightarrow E\longrightarrow S_2\otimes\mathcal O_B
    \longrightarrow \pi_*\rho^*\mathcal O(2)\longrightarrow0 .            \tag{2}
```
For length three, linear forms already give an isomorphism on each fibre by noncollinearity. Multiplying by a linear form avoiding the support gives surjectivity for quadrics. For length four, the two conics in the Bézout argument cut out exactly $`Z_p`$ by length. Their complete intersection has a two-dimensional space of conics and imposes four independent conditions. This proves (2) by finite flat base change. In particular $`\mathrm{rank}\,E=6-f`$.

We compute
```math
                           \deg E=-(6-f).                                 \tag{3}
```
Write $`Z(j)`$ for the line bundle $`\rho^*\mathcal O(j)`$ on $`Z`$. We use the standard [degree formula on curves](https://stacks.math.columbia.edu/tag/0AYQ) and [cohomology of projective space](https://stacks.math.columbia.edu/tag/01XS). By (1),
```math
                   \chi(Z(2))-\chi(Z(1))=f .
```
For $`f=3`$, $`\pi_*Z(1)`$ is trivial of rank three by the linear evaluation above. Hence $`\chi(Z(2))=6`$ and $`\chi(E)=0`$ by (2), giving (3).

For $`f=4`$ the universal evaluation of the conics of $`E`$ cuts out $`Z`$ in $`B\times\mathbb P^2`$. This holds on every fibre by the complete intersection description, hence globally by flatness of $`Z`$ over $`B`$ and Nakayama's lemma applied to the quotient of ideals. Locally the two equations are a regular sequence, by codimension two in a smooth threefold. The Koszul resolution of $`Z(1)`$ has preceding terms
```math
  (\det E)\boxtimes\mathcal O(-3),\qquad E\boxtimes\mathcal O(-1),
                   \qquad\mathcal O_B\boxtimes\mathcal O(1)
```
in this order. Thus $`\chi(Z(1))=3+\chi(\det E)=4+\deg E`$. Also $`\chi(Z(2))=6-\chi(E)=4-\deg E`$ by (2). Their difference is four, again giving (3).

Next $`H^0(B,E)=0`$. A nonzero fixed conic through every $`Z_p`$ contains $`B`$ by the diagonal, so it is $`B`$ times a second line $`M`$. The image of $`Z'`$ lies in $`M`$ since no component maps into $`B`$. Both $`p`$ and $`q`$ of a collision therefore belong to $`M`$, forcing $`M=B`$, a contradiction.

By (3), $`\chi(E)=0`$ and hence $`H^1(B,E)=0`$ as well. Applying the exact sequence of a point of $`B`$ to $`E(1)`$ shows that its sections evaluate isomorphically at every point. Consequently
```math
                           E\simeq \mathcal O_B(-1)^{6-f}.
```
Restrict the conics to $`B`$ in the second variable. With this basis the equations on $`B\times B`$ have bidegree $`(1,2)`$ and vanish on the diagonal. Dividing by its equation of bidegree $`(1,1)`$ leaves fixed linear forms in the second variable. These must have a common zero at the second point of any collision. But no point $`q_0\in B`$ can be a common zero of all those linear forms. Indeed every conic through $`Z_p`$ would then contain $`q_0`$ for every $`p`$, whereas for general $`p`$ the base scheme of the conics is exactly $`Z_p`$. For four points this was proved above. For three distinct noncollinear points it follows by using them as coordinate points. This would force $`\phi(p)=\phi(q_0)`$ for general $`p`$. The contradiction proves the lemma. $`\square`$

## 2. The equations in the first degree

Let $`S=\mathbf k[x_0,x_1,x_2]`$ and $`A=S/I`$ be standard graded Artinian Gorenstein of socle degree $`2d-1`$ with $`I_{d-1}=0`$, where $`d\ge2`$. Write $`V=I_d`$. By symmetry $`\dim V=d+1`$. Let $`v`$ be a column listing a basis of $`V`$. We study the rational map $`\phi=[v]`$.

We use two facts about its equations. First, for any nonconstant form $`C`$ of degree $`a\le d`$,
```math
              \dim(V\cap C S_{d-a})\le d-a+1.                         \tag{4}
```
For $`a=d`$ this is immediate. Otherwise $`S/(I:C)`$ is Gorenstein of socle degree $`2d-1-a`$, by pairing products after multiplication by $`C`$. It has no relations through degree $`d-a-1`$. Its Hilbert function does not decrease at $`d-a`$, by [Stanley's theorem, as proved by Zanello, Theorem 4](https://arxiv.org/pdf/math/0411231#page=4), since $`2(d-a)\le2d-1-a`$. This also holds in embedding dimension at most two by binary Hilbert function growth and symmetry. Subtracting from $`\dim S_{d-a}`$ gives (4). In particular $`V`$ has only finitely many base points.

Second, with $`s`$ the dimension of the space of linear relations among $`v`$, the middle differential of the minimal graded free resolution of $`A`$ has block form
```math
           \begin{pmatrix} Q & R\\ U & 0\end{pmatrix},\qquad
                 Q\text{ of size }(d+1)\times(d+1),\quad
                 R\text{ of size }(d+1)\times s .                    \tag{5}
```
Here $`Q`$ is quadratic, $`R,U`$ are linear, and the columns of $`R`$ form a basis of the linear relations. At every projective point $`p`$ the matrix (5) has a one-dimensional kernel spanned by a column whose first $`d+1`$ entries give another basis of $`V`$ evaluated at $`p`$.

For completeness, take the minimal graded resolution over $`S`$, of length three by the Hilbert syzygy theorem and the nonzero socle. Its last term is $`S(-2d-2)`$, since the top Koszul homology on the variables is the socle shifted by three. Dualizing the resolution into $`S`$ gives a resolution in reverse order of $`\operatorname{Ext}^3_S(A,S)`$, which has the same length as $`A`$ as a module, with all lower Ext groups zero. Both statements follow by filtering the finite length module by shifted copies of the residue field and using the Koszul complex. The last column of the original resolution thus generates an ideal containing $`I`$, since $`I`$ kills this Ext group, and of the same colength, so the ideal is $`I`$. After shifting by $`-2d-2`$ the reversed resolution is another minimal resolution of $`A`$. Consequently a generator of degree $`j`$ corresponds to a first syzygy of degree $`2d+2-j`$. Since all first syzygies have degree at least $`d+1`$, the only generator degrees are $`d,d+1`$ and there are $`s`$ generators of degree $`d+1`$. Minimality gives (5). Sheafifying on the plane gives a locally split exact complex, since $`A`$ is Artinian. Hence it stays exact at each point, as asserted.

## 3. Separation

**Theorem.** Under the hypotheses of §2, the system $`V`$ embeds a general line $`B`$ in $`\mathbb P^d`$.

*Proof.* If $`s=0`$, (5) has constant corank one. Its kernel column gives the map up to a linear coordinate change, with no base points. Each scheme fibre over $`[u]`$ is cut out by $`Q(p)u=0`$. Indeed an invertible minor locally reduces the equations to membership in the kernel line subbundle. The lemma proves the result in this case.

Suppose $`s>0`$. A general line avoids the finite base locus. If the image closure is a curve, the restriction to the line is nonconstant by its positive degree and is therefore dense in that curve. Since the curve spans $`\mathbb P^d`$, the restriction is the complete degree-$`d`$ system. We can assume that the image is a surface.

The only curves that can be contracted to one given point have total reduced degree at most one. Indeed a hyperplane through the image point pulls back to a form divisible by the product of their distinct equations. This gives a space of dimension $`d`$, so (4) applies. Nor can the differential vanish identically along a curve away from the base points. Such a curve would be contracted in characteristic zero, and all those pullbacks would vanish to order at least two on it, again contradicting (4). As in §1 the tangent directions killed by the differential therefore do not include the direction of a general line at any of its points.

Suppose two distinct points of a general line have the same image. Some irreducible family of such ordered pairs dominates the space of joining lines. Both its point projections are dominant on the plane. Indeed, if just one were dominant, the common image would have dimension two and so both would be. If neither were, two dimensions of pairs would require a product of curves on which the map is constant with the same value. Both curves would be the same line, impossible for general joining lines.

For each column $`R_j`$ of $`R`$, write its linear syzygy, using a second vector of variables $`X`$, as
```math
                   R_j(X)^{\mathsf T}v(p)=X\cdot T_j(p).
```
The three entries of $`T_j`$ are degree-$`d`$ forms. They are not all zero since the entries of $`v`$ are independent. Wherever defined, the line $`T_j(p)`$ contains $`p`$ by the syzygy. At a general pair $`p,q`$ as above it also contains $`q`$ since $`v(p),v(q)`$ are proportional. Thus every $`T_j(p)`$ gives the same joining line. The first projection is dominant, so the polynomial triples are proportional over the function field. Taking out common factors gives
```math
                    T_j=C_j T,\qquad 1\le j\le s,
```
with a primitive polynomial triple $`T`$ and polynomial coefficients $`C_j`$ by unique factorization. The $`C_j`$ are linearly independent by independence of the syzygies. The map $`T`$ is dominant onto the dual plane because the joining lines are general.

It follows that $`R(X)`$ has rank $`s`$ at **every** projective $`X`$. Indeed a dependence with scalars $`b_j`$ would give the polynomial identity
```math
                \left(\sum_j b_j C_j(p)\right)(X\cdot T(p))=0 .
```
Dominance of $`T`$ makes the second factor nonzero and independence gives $`b_j=0`$. By (5) the first $`d+1`$ entries of the kernel column can now never vanish simultaneously. Thus $`V`$ has no base points and $`\phi`$ is finite.

The family over a general line from §1 now applies through (1), which used only finiteness. For a collision $`p,q`$ from the dominant family, the entire fibre of $`f`$ distinct points lies on their joining line $`B`$. Indeed any linear relation with $`T_j(p)\ne0`$ gives that same line at every point of the fibre. Hence the pullback to $`Z'`$ of the equation of $`B`$ has at least $`f(f-1)`$ distinct zeros, one for each ordered pair of different points in the fibre. Its degree is $`f-1`$. Since $`f\ge2`$ this is impossible. Thus the basepoint-free restriction separates all points and tangent directions, giving an embedding. $`\square`$

## 4. Consequence for weak Lefschetz

Put $`B=\{L=0\}`$ for a general linear form and write $`D=S/(L)`$. The cokernel of $`L:A_{d-1}\to A_d`$ is $`D_d/(V|_B)`$. Its dual identifies with the kernel of that multiplication by the perfect socle pairing. Explicitly a kernel element $`u`$ gives $`G(g)=(ug)_{2d-1}`$ under a fixed identification $`A_{2d-1}\simeq\mathbf k`$, well defined on $`D_d`$ since $`Lu=0`$.

**Corollary.** For every nonzero such $`G`$ and every $`0\ne q\in D_2`$,
```math
                              G(qD_{d-2})\ne0 .
```
Indeed $`D_d/qD_{d-2}`$ is the space of degree-$`d`$ sections on the length-two subscheme of $`B`$ cut out by $`q`$. The system $`V`$ maps onto this two-dimensional space, by separation of two points or a tangent direction on $`B`$. If $`G`$ vanished on $`qD_{d-2}`$ as well as on $`V|_B`$, it would be zero. $`\square`$

This argument does not exclude a nonzero kernel with no such quadratic annihilator.
