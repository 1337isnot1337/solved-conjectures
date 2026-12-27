# A degree bound for the least realizable power

OpenAI Codex and Cinna Davis, 27 December 2026 · [Issue 3333](https://github.com/1337isnot1337/solved-conjectures/issues/3333)

Call a monic polynomial $`f\in\mathbb Z[X]`$ of positive degree **realizable** if some positive power is the characteristic polynomial of a symmetric integer matrix.

**Theorem.** For every $`d\ge1`$ there is an integer $`B_d`$ such that every realizable monic polynomial of degree $`d`$ has a realization of $`f^m`$ for some $`1\le m\le B_d`$. This includes repeated factors and reducible polynomials.

Thus for each fixed degree one can decide realizability. For a fixed exponent, the order of the matrix is known and every entry is bounded in absolute value by the largest modulus of a root, by symmetry. A Cauchy bound for the roots suffices for finite enumeration. One may instead test the single exponent $`B_d!`$, taking direct sums to reach it. A leading coefficient other than $`\pm1`$ is impossible, and negating a polynomial with leading coefficient $`-1`$ preserves the existence question by doubling the exponent if needed.

This is a nonuniform result. The argument does not compute $`B_d`$ from $`d`$. The question of **one algorithm for all degrees** in [Bukh’s Problem 7](https://www.borisbukh.org/problems.html) remains open.

## 1. Strategy and a fixed order

[Elgamal](https://arxiv.org/pdf/2612.22046#page=2) proves fixed-degree decidability for irreducibles generating primitive fields, as well as decidability in degree at most five. We use his method of finding the standard integral form by equidistribution of adelic periods. In the presence of subfields or several factors, a proper intermediate group can have bounded complexity. We first fix the largest possible bounded part of the algebra and one actual realization of it. A [local transfer lemma](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/symmetric-powers-fixed-degree/LOCAL.md) then lets us keep the dimension of this realization fixed up to a factor of sixteen.

Suppose the theorem fails. Choose realizable $`f_i`$ of degree $`d`$ whose least exponents $`m_i`$ tend to infinity. All roots are real. Pass to subsequences freely and write
```math
 f_i=\prod_{j=1}^s q_{ij}^{a_j},\qquad
 K_i=\prod_{j=1}^s K_{ij},\qquad K_{ij}=\mathbb Q[X]/(q_{ij}),\qquad
 R_i=\mathbb Z[\alpha_i]\subset K_i,
```
where the $`q_{ij}`$ are distinct monic irreducibles for each $`i`$, $`\alpha_i`$ is the tuple of classes of $`X`$, and all degrees and multiplicities are fixed. The factors are totally real fields. The realization of $`f_i^{m_i}`$ makes $`\mathbb Q^{dm_i}`$ a faithful $`K_i`$-module on which $`K_i`$ acts by self-adjoint operators for the dot product. Indeed the minimal polynomial of the realizing matrix is $`\prod_j q_{ij}`$ by diagonalizability. The component over $`K_{ij}`$ has dimension $`a_jm_i`$. The standard integral lattice is stable under $`R_i`$.

By an order we mean a unital subring spanning a finite product of number fields over $`\mathbb Q`$ and finitely generated over $`\mathbb Z`$. Choose a **fixed** order $`S`$ of greatest possible rank admitting unital embeddings into $`R_i`$ for infinitely many $`i`$. At least $`\mathbb Z`$ works. Pass to that subsequence, fix the embeddings and put $`E=\mathbb QS=\prod_\nu E_\nu`$. Each $`K_{ij}`$ receives exactly one $`E_\nu`$. Pass to a further subsequence so this assignment is fixed, and write
```math
 t_\nu=\sum_{j\text{ over }\nu}[K_{ij}:E_\nu],
 \qquad u_\nu=\sum_{j\text{ over }\nu} a_j[K_{ij}:E_\nu].
```
These integers do not depend on $`i`$.

If $`\dim_{\mathbb Q}E=\dim_{\mathbb Q} K_i`$, the $`R_i`$ become overorders of $`S`$ in $`E`$. There are only finitely many, since they lie in the maximal order $`O_E`$ and $`O_E/S`$ is finite. On a constant subsequence, take one realization and use the action of each later generator on it. It is integral and self-adjoint and has the required characteristic polynomial with that same fixed exponent, since the component multiplicities agree. This is impossible. Hence the dimension of $`E`$ is strictly smaller.

## 2. Keeping the local dimension fixed

Let $`P`$ consist of 2, the primes dividing $`[O_E:S]`$ and those ramified in $`E`$. Write $`E_p=E\otimes\mathbb Q_p`$, and likewise for orders and modules, using $`\mathbb Z_p`$ for lattices. For a component field $`F`$ of $`E_p`$ over $`E_\nu`$, the corresponding part of $`K_i\otimes\mathbb Q_p`$ is generated over $`F`$ by $`\alpha_i`$. Its dimension is $`t_\nu`$. The local factors of its minimal polynomial are distinct monic irreducibles with integral coefficients, each coming from a unique $`j`$. This follows from $`K_i=\mathbb Q[\alpha_i]`$, separability, and integrality. On the realizing space the characteristic polynomial uses that factor with exponent $`a_jm_i`$.

For each $`p\in P`$ and each such $`F`$ fix the number, degrees and labels $`j`$ of these factors along a subsequence. Take a further subsequence on which all coefficients converge, using compactness of the local rings of integers. There are only finitely many pairs of a prime in this set and a field component, so we can do this simultaneously.

We will choose one sufficiently late index $`i_0`$, put $`m_0=m_{i_0}`$ and use its realizing space $`W`$ with standard lattice $`L`$. The $`E_\nu`$-dimensions of $`W`$ are $`m_0u_\nu`$. Its dot product is the rational trace of a symmetric $`E`$-bilinear form $`b`$, positive at each real embedding. Indeed, for $`v,w\in W`$ define $`b(v,w)`$ by
```math
 \mathop{\mathrm{Tr}}_{E/\mathbb Q}(a b(v,w))=(av,w)
 \qquad(a\in E).
```
The trace pairing is perfect over $`\mathbb Q`$ and the action is self-adjoint. Positivity follows by decomposing over $`\mathbb R`$.

For each sufficiently large $`i`$ we construct at every prime $`p`$ a self-adjoint action of $`K_{i,p}`$ on $`W_p^{\oplus8}`$ extending $`E_p`$, with these properties.

1. On each component coming from $`K_{ij}`$ the multiplicity is $`8m_0a_j`$. The form $`b^{\oplus8}`$ with this action is the trace to $`E_p`$ of a hyperbolic form over $`K_{i,p}`$.
2. The elements preserving $`L_p^{\oplus8}`$ form an order containing $`R_{i,p}`$. The index of $`R_{i,p}`$ in it is one outside $`P`$, and is bounded independently of $`i`$ at each $`p\in P`$.

Here a hyperbolic form on a module and its dual pairs the two by evaluation, with each summand totally isotropic. We use that the sum of eight copies of the unit form over $`\mathbb Q_p`$ is hyperbolic. Indeed $`-1`$ is a sum of four squares there. For odd $`p`$ use two squares modulo $`p`$ and lift, and for $`p=2`$ use $`-7+1+1+4`$, since $`-7`$ is a square. The four-square identity gives a matrix $`U`$ with $`U^{\mathsf T}U=-I_4`$, whose graph is a half-dimensional isotropic subspace. For odd $`p`$ this splitting works integrally since $`U`$ can be taken integral and the graphs of $`U`$ and $`-U`$ pair by $`2I_4`$.

### The primes in $`P`$

For each such $`p`$, fix a scalar change of basis on the eight copies taking the dot product of the copies to four hyperbolic planes. Both this change and its inverse have denominators bounded by $`p^k`$ for some fixed $`k`$. Fix $`l`$ with $`p^l O_{E,p}\subseteq S_p`$. At every index the original lattice $`L_{i,p}`$ of the realization and its enlargement satisfy
```math
 L_{i,p}\subseteq L_{i,p}^+=O_{E,p}L_{i,p}\subseteq p^{-l}L_{i,p}.
```
Multiplication by $`\alpha_i`$ preserves both.

On the components of $`L_{i,p}^+`$ over the fields $`F`$ apply the local transfer lemma with precision at least $`p^{l+2k}`$ in the sense that the errors map each component into $`p^{l+2k}`$ times itself. These are free lattices over the respective discrete valuation rings. The required precision is fixed **before** choosing $`i_0`$. Choose one $`i_0`$ working for all components and primes in the finite set. The lemma gives, for each sufficiently large $`i`$, an $`E_p`$-linear operator $`B_i`$ on $`W_p`$ that defines an action of $`\alpha_i`$ with multiplicities $`a_jm_0`$. The joint local algebra is the quotient by the componentwise minimal polynomials, so this defines an action of $`K_{i,p}`$ extending $`E_p`$. On $`L_p`$ the operator agrees modulo $`p^{2k}`$ with the original action $`T_0`$ of $`\alpha_{i_0}`$, by the two inclusions.

Write $`B_i^\dagger`$ for its adjoint under the dot product, also its adjoint under $`b`$ by trace duality. It has the same congruence to $`T_0`$, since $`L_p`$ is self-dual and $`T_0`$ is symmetric. In each hyperbolic pair use $`B_i`$ on the first copy and $`B_i^\dagger`$ on the second. The latter is the dual module action. This is self-adjoint, with the asserted multiplicities and hyperbolic form over $`K_{i,p}`$. Indeed the $`E_p`$-dual of a $`K_{i,p}`$-module identifies with its $`K_{i,p}`$-dual by composition with the trace. On undoing the change of basis the eight identical copies of $`T_0`$ stay unchanged. The error remains integral since the two changes cost at most $`2k`$ powers of $`p`$. Consequently the lattice is stable under $`R_{i,p}=\mathbb Z_p[\alpha_i]`$.

To bound the index, for each $`F`$ use as coordinates of the local algebra the powers $`1,\alpha_i,\ldots,\alpha_i^{t_\nu-1}`$. The local lemma gives convergence of the matrices in these coordinates to linearly independent matrices, because the limiting operator still has minimal polynomial of degree $`t_\nu`$. This remains true for the eight copies and the fixed change of basis. A fixed nonvanishing minor at the limit gives a uniform bound on the coordinates of every element acting integrally on the fixed lattice. More explicitly, the entries on the large space are bounded in any fixed basis for integral operators, and inversion of the chosen minor is bounded for all large $`i`$. Thus the order preserving the lattice is contained in $`p^{-a} O_{E,p}[\alpha_i]`$ for some fixed $`a`$. But $`p^l O_{E,p}[\alpha_i]\subseteq R_{i,p}`$. This proves the index bound.

### All other primes

Here $`S_p=O_{E,p}`$, the trace pairing on this ring is unimodular, and $`L_p`$ is unimodular over it for $`b`$ by the defining trace identity. The eight copies therefore split integrally into a module and its dual by the scalar change above. On the first half we can take the following $`O_{E,p}`$-module with its multiplication action:
```math
 R_{i,p}\ \oplus\ \bigoplus_{j=1}^s O_{K_{ij},p}^{\,4m_0a_j-1}.
```
Indeed it is free on each local component, of rank $`4m_0u_\nu`$ there. Use the dual on the second half. The first summand makes the order of elements preserving the lattice exactly $`R_{i,p}`$, since such an element must take $`1`$ into this summand. This completes the local construction.

## 3. A common rational space

On $`\bigoplus_j K_{ij}^{8m_0a_j}`$ take the standard forms over the respective fields and transfer by the trace to $`E`$. The result is isometric over $`E`$ to $`(W^{\oplus8},b^{\oplus8})`$. Indeed the dimensions agree on each factor. Both are positive definite over every real place and hyperbolic at every finite place by the eight-copy splitting. Transfer of a hyperbolic space stays hyperbolic by trace duality. Now use Hasse–Minkowski over the fields $`E_\nu`$.

Fix such an isometry, so we have a rational action of $`K_i`$ on $`W^{\oplus8}`$. At each finite place an $`E_p`$-isometry $`x_{i,p}`$ conjugates this action to the local action of §2. This follows by matching the hyperbolic forms over $`K_{i,p}`$ before transfer. For each fixed $`i`$ we may take $`x_{i,p}=1`$ at almost all primes. Indeed the rational action of the generator is integral there, and $`R_{i,p}`$ is already the maximal order there.

Double the space, action and form. Thus $`V=W^{\oplus16}`$ is fixed, with standard lattice $`\Lambda=L^{\oplus16}`$, standard rational dot product and dimension $`N=16dm_0`$. Denote the resulting self-adjoint algebra embedding by $`\eta_i:K_i\to\mathop{\mathrm{End}}_{\mathbb Q} V`$. Put
```math
 G=\mathop{\mathrm{Res}}_{E/\mathbb Q}
       \mathop{\mathrm{Spin}}(V,b^{\oplus16}),\qquad
 H_i=\prod_j\mathop{\mathrm{Res}}_{K_{ij}/\mathbb Q}
       \mathop{\mathrm{Spin}}(I_{16m_0a_j}).
```
Restriction of scalars from a product denotes the product over its factors. Write $`\rho,\iota_i`$ for the natural actions on $`V`$, transported by the chosen isometries. They have finite central kernels. The image of $`H_i`$ centralizes $`\eta_i(K_i)`$ and lies in the image group of $`G`$. The homomorphism lifts through $`G`$ since $`H_i`$ is simply connected, by taking the identity component of the pullback of the central isogeny. Both groups are semisimple simply connected and anisotropic over $`\mathbb Q`$ by compactness at infinity.

Let $`\mathbb A`$ denote the adeles of $`\mathbb Q`$. There is an element $`g_i\in\rho(G(\mathbb A))`$ with infinite component the identity and finite components
```math
 g_{i,p}=(x_{i,p}\oplus x_{i,p})^{-1}.
```
Indeed the doubled isometry has determinant one and trivial spinor norm over every local field factor. In a reflection decomposition each reflection occurs on both copies, so its two spinor factors multiply to a square. Equivalently, the doubled reflections lift by the product of the two orthogonal Clifford vectors divided by their common squared length. Use the identity lift wherever the map is the identity.

For an adelic matrix $`x`$ put
```math
 \Lambda(x)=V\cap x_f\widehat\Lambda,\qquad
 \widehat\Lambda=\prod_p (\Lambda\otimes\mathbb Z_p)
```
with $`x_f`$ the finite component. Its completions are the prescribed local lattices, by the Chinese remainder theorem. Section 2 now gives
```math
 R_i\ \subseteq\ A_i
   =\{z\in K_i:\eta_i(z)\Lambda(g_i)\subseteq\Lambda(g_i)\},
 \qquad [A_i:R_i]\le C
 \tag{1}
```
for a fixed $`C`$. The index bound follows also by mapping $`A_i/R_i`$ into the product of the finitely many local quotients.

## 4. Why every proper intermediate orbit has growing complexity

We apply [Einsiedler, Lindenstrauss, Mohammadi and Wieser, Theorem 1.1](https://arxiv.org/pdf/2503.21068#page=4) with base field $`\mathbb Q`$. In
$`\mathrm{SL}_N(\mathbb Q)\backslash \mathrm{SL}_N(\mathbb A)`$ the ambient orbit and the periods are
```math
 X=[\rho(G(\mathbb A))],\qquad
 Y_i=[\iota_i(H_i(\mathbb A))g_i].
```
The data are consistent in the sense of that theorem by §3. The dimension $`N`$ and the ambient orbit are fixed. It suffices for equidistribution to show that the minimum complexity tends to infinity. The minimum runs over semisimple intermediate groups
```math
 \iota_i(H_i)\subseteq M\subsetneq\rho(G)
```
defined over $`\mathbb Q`$, including the lower endpoint. We work with their Lie algebras.

**Intermediate algebras.** The commutant $`D`$ of $`\mathop{\mathrm{Lie}} M`$ in $`\mathop{\mathrm{End}}_{\mathbb Q}V`$ is contained in $`\eta_i(K_i)`$ and contains $`E`$ with **strictly larger** dimension than $`E`$.

Here is the argument, extending [Elgamal, Lemmas 16–17](https://arxiv.org/pdf/2612.22046#page=6). Over an algebraic closure, decompose $`V`$ into spaces $`V_\sigma`$ indexed by the embeddings of the field factors of $`K_i`$. Group them according to their restrictions to $`E`$. The lower Lie algebra is the direct sum of $`\mathfrak{so}(V_\sigma)`$, and the upper one is the direct sum of the orthogonal Lie algebras on the groups of spaces. Each standard module has dimension at least sixteen. The standard modules are absolutely irreducible and pairwise inequivalent as modules for the lower Lie algebra, since they have different active summands. Its commutant consists just of scalars on each $`V_\sigma`$, giving $`\eta_i(K_i)`$ over $`\mathbb Q`$.

The additional summands in the upper Lie algebra are the pairwise inequivalent simple modules $`V_\sigma\otimes V_\tau`$, one per unordered pair in the same group. This follows by writing the off-diagonal block and its negative transpose. Thus an intermediate Lie algebra selects a subset of those pairs. Bracketing the blocks for $`\sigma,\tau`$ and $`\tau,\upsilon`$ for distinct indices gives the block for $`\sigma,\upsilon`$, as is seen on matrix units. So the selected pairs form complete graphs on the classes of a refinement of the grouping. The refinement is strict since $`\rho(G)`$ is connected and $`M`$ proper. An endomorphism commutes with the intermediate algebra precisely when its scalars are constant within these refined classes. Dimensions of commutants are unchanged by scalar extension. This proves the assertion.

**Bounded complexity would enlarge the fixed order.** Suppose along a subsequence that some $`M_i`$ have bounded complexity at $`g_i`$. For $`r=\dim M_i`$ this is the product over places of the maximum norms of
```math
 \left(\bigwedge^r\mathop{\mathrm{Ad}}(g_{i,v}^{-1})\right)w_i,
```
where $`w_i`$ is any nonzero rational vector on the Plücker line of $`\mathop{\mathrm{Lie}}M_i`$ in the exterior power of the matrix space. The choice of vector does not matter by the product formula.

Since $`G`$ is anisotropic, $`G(\mathbb Q)\backslash G(\mathbb A)`$ is compact. Choose $`\gamma_i\in\rho(G(\mathbb Q))`$ with $`\gamma_i g_i`$ in a common compact subset, by applying compactness to lifts. Simultaneously conjugate $`M_i`$ and $`\eta_i`$ by $`\gamma_i`$. The complexity is unchanged since the Plücker line transforms by the same adjoint action. Also $`\Lambda(\gamma_i g_i)=\gamma_i\Lambda(g_i)`$, so (1) still holds. We continue with these representatives.

Only finitely many lattices $`\Lambda(g_i)`$ now occur, since the stabilizer of $`\widehat\Lambda`$ is open at the finite adeles. The ordinary Plücker heights of the intermediate Lie algebras are bounded as well. Indeed the product of the local operator norms of the exterior adjoint actions of $`g_i`$ is bounded on the compact subset. Outside a fixed finite set of places all these matrices and inverses are integral. Applying these actions to the displayed vectors gives the height bound. For a primitive integer generator of the Plücker line the ordinary height is the largest absolute coordinate. There are only finitely many possibilities, hence only finitely many commutant algebras $`D_i`$.

Pass to a subsequence fixing both the lattice $`J`$ and this algebra $`D`$. The order $`D\cap\mathop{\mathrm{End}}_{\mathbb Z}J`$ contains $`D\cap\eta_i(R_i)`$ with index at most $`C`$ by (1) and $`D\subseteq\eta_i(K_i)`$. A finitely generated free abelian group has only finitely many subgroups of bounded index. Thus a fixed order of rank $`\dim_{\mathbb Q}D>\dim_{\mathbb Q}E`$ embeds into infinitely many $`R_i`$, contradicting the choice of $`S`$. This proves growth of the minimum complexity.

## 5. Finding the standard lattice

Take the function on $`X`$ indicating that $`\Lambda(x)`$ is isometric to the standard lattice for the rational dot product. This is well defined. Representatives in $`\rho(G(\mathbb A))`$ of the same point differ on the left by a rational orthogonal matrix. The function is invariant at infinity and under the inverse image in $`G(\mathbb A_f)`$ of $`\mathrm{SL}_N(\widehat{\mathbb Z})`$. It is thus an admissible function of fixed level and bounded norm as in [Elgamal, §6](https://arxiv.org/pdf/2612.22046#page=7). Its integral against the ambient probability measure is positive since it is one on a neighborhood of the identity class.

By the equidistribution theorem, for all large $`i`$ some point of $`Y_i`$ has this property. A representative $`x=\iota_i(h)g_i`$ gives a lattice stable under $`\eta_i(R_i)`$, since $`\iota_i(h)`$ commutes with $`\eta_i(K_i)`$ at each place. On identifying this lattice isometrically with the standard one, $`\eta_i(\alpha_i)`$ is a symmetric integer matrix. Its characteristic polynomial is $`f_i^{16m_0}`$ by construction. This contradicts $`m_i\to\infty`$ and proves the theorem. $`\square`$
