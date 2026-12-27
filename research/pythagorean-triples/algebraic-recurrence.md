# A finite-color recurrence theorem for automorphisms of compact abelian groups

OpenAI Codex and Cinna Davis · 27 December 2026. A restricted case of the Pythagorean partition problem in https://github.com/1337isnot1337/solved-conjectures/issues/3049 .

## The statement

Write abelian groups additively in the general statement. Let $`G`$ be a countable discrete abelian group, and let $`\mathcal R\subset G^2`$ have $`(0,0)`$ in its Bohr closure. Explicitly, for every finite set of circle-valued characters on $`G`$ and every $`\epsilon>0`$ there is a pair $`(a,b)\in\mathcal R`$ with $`|\rho(a)-1|,|\rho(b)-1|<\epsilon`$ for all the specified characters.

Let $`T`$ be an action of $`G`$ by continuous group automorphisms of a compact metrizable abelian group $`K`$, with Haar probability $`m`$. Its dual $`M=\widehat K`$ is a discrete abelian group. Put $`U_g u=u\circ T_g`$ on $`M`$.

Assume that the following two kinds of additive homomorphisms $`\phi`$ out of $`M`$, taken together, separate points of $`M`$.

1. Maps to the additive group of $`\mathbb C`$ such that $`\phi(U_g u)=c(g)\phi(u)`$ for a homomorphism $`c:G\to\mathbb C^\times`$. There is no requirement that $`|c(g)|=1`$.
2. Equivariant maps to finite abelian groups with a $`G`$-action by automorphisms.

Separating points means that each nonzero $`u`$ survives at least one of the maps. An individual map need not be injective.

**Theorem.** For every finite measurable partition of $`K`$, there is a part $`E`$ and a pair $`(a,b)\in\mathcal R`$ such that

```math
m(T_a^{-1}E\cap T_b^{-1}E\cap E)>0 .
\tag{1}
```

For the application take $`G=\mathbb Q_{>0}`$ with multiplication and let $`\mathcal R`$ consist of $`(x/z,y/z)`$ for positive integral solutions of $`x^2+y^2=z^2`$. Theorem 1.2 of Azevedo and Moreira, https://arxiv.org/pdf/2607.04903#page=2 , gives the Bohr closure hypothesis by putting the finitely many character values of $`x,y,z`$ sufficiently close to 1. Hence every action satisfying the separation condition has positive-measure monochromatic Pythagorean triples in every finite measurable partition. Composing all three maps with $`T_z`$ gives the corresponding statement with integer arguments.

For instance one may use the additive dual of $`\mathbb Q`$ with the dual maps $`U_q u=q^2u`$. Here the separation condition holds with the inclusion into $`\mathbb C`$. In this example a single set of positive measure need not work. If we write elements of the compact group as homomorphisms $`s:\mathbb Q\to\mathbb R/\mathbb Z`$, the set with $`s(1)\in(1/5,2/5)`$ has positive Haar measure. Three simultaneous visits at a Pythagorean triple would give three elements of that interval with the first two summing to the third modulo 1. This is impossible. The example is the invertible extension of the obstruction by square dilations discussed in https://arxiv.org/pdf/2508.09778v3#page=2 .

The theorem does not show that every finite coloring of the integers has a monochromatic Pythagorean triple. The multiplicative shift on a space of colorings with an invariant measure need not be a group automorphism action with Haar measure of this form.

## A finite construction for Haar measures on triples

For a compact metrizable abelian group $`D`$ and a closed subgroup $`S\le D^3`$ call the following property $`R_k`$, where $`k\ge1`$ is an integer.

There is a finite set of vertices with a family of ordered triples of vertices, allowing repetitions, such that every $`k`$-coloring of the vertices has a monochromatic triple in the family. There are jointly defined $`D`$-valued random variables $`X_v`$ on the vertices, each Haar distributed on $`D`$, such that the joint distribution along **each** ordered triple in the family is Haar measure on $`S`$.

If $`S`$ is the full diagonal, one vertex repeated three times works. Suppose instead that all three coordinate projections of $`S`$ are surjective and that $`S`$ contains the diagonal in two coordinates with the remaining one zero. Permute the positions to put this diagonal first, so $`(d,d,0)\in S`$ for all $`d\in D`$. We prove $`R_k`$ for every $`k`$.

Write

```math
P=\{(h,t)\in D^2:(h,0,t)\in S\}.
```

Then $`P`$ projects onto $`D`$ in the second coordinate and

```math
D\times P\ \longrightarrow S,\qquad (y,(h,t))\longmapsto(y+h,y,t)
\tag{2}
```

is a continuous group isomorphism. Surjective continuous homomorphisms of compact groups carry Haar probability to Haar probability.

For $`k=1`$, take a single ordered triple on three vertices with the given Haar law. For the induction step let $`V`$ and its triples witness $`R_k`$. Use the alphabet $`V\cup\{*\}`$, and take a length $`l`$ given by the finite Hales–Jewett theorem for $`k+1`$ colors. Use two types of new vertices.

- All words of length $`l`$ over the alphabet.
- Vertices $`(I,v)`$ with $`\varnothing\ne I\subseteq[1,l]`$ and $`v\in V`$.

For each $`I`$ put a copy of the old triple family on the vertices $`(I,v)`$. For each combinatorial line with variable positions $`I`$ and each $`v\in V`$ also include the ordered triple

```math
(w(v), w(*), (I,v)),
```

where $`w(u)`$ denotes the word obtained by filling every variable position with $`u`$. A $`(k+1)`$-coloring has a monochromatic line among the word vertices. If the displayed triples on that line do not give a monochromatic triple, all vertices $`(I,v)`$ omit its color, so the old property supplies one.

To construct the law, take independent copies $`(X_{j,v})_{v\in V}`$ of the old family for $`1\le j\le l`$. Enlarge each copy separately to include variables $`H_{j,v}`$ such that $`(H_{j,v},X_{j,v})`$ has Haar law on $`P`$ for each $`v`$. This is possible by conditioning that Haar law on its second coordinate and using the conditional kernels at $`X_{j,v}`$. The spaces are compact metrizable. Keep different copies independent, and take another independent Haar variable $`Y`$ on $`D`$. Give the vertices the labels

```math
X'_{I,v}=\sum_{j\in I}X_{j,v},\qquad
Y_w=Y+\sum_{j:w_j\ne *}H_{j,w_j}.
```

Each label is Haar. An old triple in a fixed $`I`$ has the sum of independent Haar laws on $`S`$, again Haar on $`S`$. On a line, $`Y_{w(*)}`$ is Haar and independent of the copies at the positions in $`I`$. The pair $`(\sum_{j\in I} H_{j,v},X'_{I,v})`$ is Haar on $`P`$ by independence across those positions. Equation (2) proves the required law for every new triple. This completes the induction.

The property for every $`k`$ is also preserved by finite direct products. Indeed take the first vertex family with $`R_k`$ and the second with $`R_{k^{|V_1|}}`$, where $`V_1`$ is the first vertex set. Use their Cartesian product and all ordered triples whose projections are triples in the respective families. Color a vertex of the second family by the pattern of colors over the first. A monochromatic triple for this pattern coloring, followed by a monochromatic triple for the common pattern, gives the result. Independent samples from the two vertex laws give the product law. Applying a common continuous group homomorphism to the labels then gives the corresponding Haar laws on the image groups.

## Limits of triple distributions

Choose an ultrafilter on $`\mathcal R`$ containing all the finite-character neighborhoods of $`(0,0)`$ in the hypothesis. The finite intersection property gives such an ultrafilter. Write $`\lim_{\mathcal U}`$ for its limit.

The law of $`(T_a x,T_b x,x)`$ for $`x`$ Haar has Fourier coefficient at $`(u,v,w)\in M^3`$ equal to the indicator of

```math
U_a u+U_b v+w=0 .
```

Let $`L`$ be the set of triples for which this equality holds on a member of the ultrafilter. Then $`L`$ is a subgroup and the triple distributions converge along the ultrafilter to Haar probability on $`S=L^\perp\le K^3`$. Indeed the Fourier coefficients converge to $`1_L`$ by construction and these determine weak convergence by density of trigonometric polynomials. We use Pontryagin duality, in particular the double-annihilator identity. Every marginal of the limit law is $`m`$.

Fix any separating map $`\phi`$ and give $`D=\phi(M)`$ the discrete topology. The dual of $`M\to D`$ embeds $`K_\phi=\widehat D`$ into $`K`$. Let $`S_\phi=S\cap K_\phi^3`$. In the pairing with $`D^3`$ this is the annihilator of the image of $`L`$ under $`\phi`$ in all three coordinates. The image is already a subgroup of a discrete group. Each coordinate projection of $`S_\phi`$ is onto $`K_\phi`$. Indeed, an element of the image of $`L`$ supported on just one coordinate must be zero, since it satisfies the projected relation and the operators acting on each coordinate there are automorphisms. This proves surjectivity by duality and compactness.

If the map has finite target, the three projected operators are all the identity on a member of the ultrafilter. To see this, the action on the finite target factors through a finite abelian group, whose characters separate points. Thus $`\phi(u)+\phi(v)+\phi(w)=0`$ for every $`(u,v,w)\in L`$. In this case $`S_\phi`$ contains the full diagonal of $`K_\phi`$.

For a complex target put

```math
z_1=c(a),\quad z_2=c(b),\quad z_3=1,\qquad R=\max_j|z_j|.
```

For all $`j`$ the phase $`z_j/|z_j|`$ tends to 1 along the ultrafilter. For any real $`t`$, $`|z_j|^{it}`$ also tends to 1, since these are evaluations of characters on $`G`$. The limits $`\lim_{\mathcal U}|z_j|/R`$ exist in $`[0,1]`$ and at least one equals 1. If two are positive, their ratio $`r`$ satisfies $`r^{it}=1`$ for every real $`t`$, hence $`r=1`$. Therefore for a nonempty subset $`I\subseteq\{1,2,3\}`$ depending only on the map and the ultrafilter one has

```math
\lim_{\mathcal U} z_j/R=1_{\{j\in I\}} .
```

For $`(u_1,u_2,u_3)\in L`$ the equality $`\sum_j z_j\phi(u_j)=0`$ holds on a member of the ultrafilter. Dividing by $`R`$ and taking the limit gives $`\sum_{j\in I}\phi(u_j)=0`$. If $`|I|=2`$ this puts the two-coordinate diagonal for $`I`$ in $`S_\phi`$. If $`|I|=3`$ it gives the full diagonal. If $`I`$ is a singleton, the corresponding projected entry vanishes. Omit that entry in the exact equality and repeat the argument with the two remaining indices and their own maximum. Their sum is again zero, either directly if both are dominant or because the first vanishes and the exact equality then forces the other to vanish. Thus the singleton case also gives the full diagonal.

## Combining the maps

Group the maps into four classes according to whether the construction gave the full diagonal or one of the three possible two-coordinate diagonals. For each class $`i`$ let $`K_i`$ be the closed subgroup generated by the subgroups $`K_\phi`$ in it. For the full diagonal class let $`S_i`$ be the diagonal in $`K_i^3`$. For any two-coordinate class let $`S_i`$ be the closed subgroup generated by its $`S_\phi`$. In both cases $`S_i\subseteq S`$, it contains the indicated diagonal on $`K_i`$ and each coordinate projection is onto $`K_i`$ by compactness. An empty class contributes trivial groups.

The sum of the $`K_i`$ is compact, since there are only four classes. Its annihilator in $`M`$ is the intersection of all $`\ker\phi`$, which is zero. Thus the sum is $`K`$. The subgroup

```math
S_0=\sum_i S_i\le S
```

is also compact. By the finite construction and the addition map, Haar measure on $`S_0`$ has property $`R_k`$ on $`K`$ for every $`k`$. In particular, given a measurable $`k`$-coloring of $`K`$, apply it to the random labels in the finite witness. Some ordered triple is monochromatic in each sample. A finite union bound gives a color class $`E`$ with positive measure of $`E^3`$ under Haar measure on $`S_0`$. All marginals are $`m`$, so representatives of measurable sets modulo null sets are immaterial.

To pass to $`S`$, write $`m_0`$ and $`m_S`$ for the two Haar probabilities. The function $`s\mapsto m_0(E^3-s)`$ on $`S`$ is continuous at zero. Its change there is bounded by

```math
\sum_{j=1}^3 m((E-s_j)\mathbin{\triangle}E),
```

which tends to zero by continuity of translations in $`L^1(m)`$. Its positive value at zero gives a strictly positive integral against $`m_S`$. That integral is $`m_S(E^3)`$ by translation invariance and $`S_0\le S`$.

Finally the convergence of the original triple laws along the ultrafilter holds also on $`E^3`$. Approximate $`1_E`$ in $`L^1(m)`$ by continuous functions between zero and one. The three marginal errors bound the error of the product uniformly for the original laws and the limit. Thus (1) holds for some $`(a,b)\in\mathcal R`$. This completes the proof.
