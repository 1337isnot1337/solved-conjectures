# Fibres cut out by conics and the weak Lefschetz problem

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026 · [Issue 3223](https://github.com/1337isnot1337/solved-conjectures/issues/3223)

**Research draft, awaiting independent review.** This excludes the quadratic apolar case of a middle multiplication failure for a pure quadratic Pfaffian presentation. It does not settle [Migliore and Zanello, Question 3.8](https://arxiv.org/pdf/0803.3413#page=10). The [odd compressed reduction](https://arxiv.org/pdf/1302.5742#page=4) leaves both other presentations and higher apolar degrees.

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

## 2. Application to the middle multiplication

Let $`A=S/I`$ be a standard graded Artinian Gorenstein algebra of socle degree $`2d-1`$ with $`S=\mathbf k[x,y,z]`$ and $`I_{d-1}=0`$. Then $`\dim I_d=d+1`$ by symmetry. Assume that a basis $`v`$ of $`I_d`$, written as a column of polynomials, has no common projective zero, and that for every point $`p`$ the kernel of a matrix $`Q(p)`$ of ternary quadrics is the line spanned by $`v(p)`$. This includes the pure quadratic Pfaffian case, in which the entries of $`v`$ are the signed maximal Pfaffians of an alternating matrix of odd size $`d+1`$ of quadrics, generating the Artinian ideal. Indeed the Pfaffian identities give the kernel vector, and a nonzero maximal Pfaffian gives rank $`d`$.

**Proposition.** For general $`L\in S_1`$ put $`R=S/(L)`$. No nonzero $`G\in R_d^*`$ annihilating the image of $`I_d`$ can satisfy
```math
                   G(q R_{d-2})=0\qquad\text{for some }0\ne q\in R_2,
                       \qquad d\ge2 .                                   \tag{4}
```
In particular this excludes every middle kernel vector whose corresponding binary functional has an apolar quadratic, without a corank-one assumption.

*Proof.* Apply the lemma to $`\phi=[v]`$. Its fibre over $`[u]`$ is cut out by $`Q(p)u=0`$. This holds as schemes since $`Q`$ has constant rank, so locally an invertible minor reduces the equations to membership in its kernel line subbundle. On $`B=\{L=0\}`$, a nonzero quadratic $`q`$ cuts out a length-two subscheme. Restriction gives
```math
                R_d/qR_{d-2}\simeq H^0(V_B(q),\mathcal O(d)).
```
The system $`I_d`$ maps onto this two-dimensional space, by basepoint freeness and separation of two points or of a tangent direction on $`B`$. Thus (4) would give $`G=0`$.

Finally the cokernel of $`L:A_{d-1}\to A_d`$ is $`R_d/(I_d|_B)`$. Its dual is identified by the perfect socle pairing with the kernel of the same multiplication. Explicitly a kernel element $`u`$ gives $`G(g)=(ug)_{2d-1}`$ under a fixed identification $`A_{2d-1}\simeq\mathbf k`$. This is well defined on $`R_d`$ since $`Lu=0`$. $`\square`$

The proposition leaves open failures in which the binary functionals have no apolar quadratics. The argument also uses finiteness of the system of quadrics cutting out the fibres. A presentation with additional generators in degree $`d+1`$ need not provide such a system.
