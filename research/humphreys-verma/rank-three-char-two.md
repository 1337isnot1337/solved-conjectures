# Lifting projective covers for the first Frobenius kernels of Spin₇ and Sp₆

**Research draft, 27 December 2026.** OpenAI Codex and Cinna Davis. An independent internal review found no blocking gap in this partial result. The general question is tracked at <https://github.com/1337isnot1337/solved-conjectures/issues/3038>.

**Claim.** Let $k$ be algebraically closed of characteristic two. For $G=\mathrm{Spin}_7$ or $G=\mathrm{Sp}_6$ over $k$, every indecomposable projective module for the first Frobenius kernel $G_1$ is the restriction of a rational $G$-module.

For $\mathrm{Spin}_7$, the projective cover of the trivial module is a counterexample to the tilting prescription by Bendel, Nakano, Pillen and Sobaje, Theorem 4.1.1, <https://arxiv.org/pdf/2107.11615#page=13>. We use an orthogonal quotient. Donkin and Geranios used a subquotient in type $G_2$ at the same prime, Theorem 7.4, <https://arxiv.org/pdf/2606.23954#page=14>. Here the module that we remove comes from the simple projective module for a smaller kernel.

## Two kernels

Write $B=\mathrm{Spin}_7$ and $C=\mathrm{Sp}_6$. Choose split forms and identify their Frobenius twists using these forms. Let $N_B$ and $N_C$ be the kernels of the very special isogenies from $B$ to $C$ and from $C$ to $B$. Each composite is Frobenius. Each kernel has height one, with Lie algebra spanned by the short root spaces and the differentials of the short coroots. See Maccan, §2.5.1 and Proposition 2.5.10, <https://matildemaccan.github.io/Manuscript.pdf#page=41>. In particular

```math
B_1/N_B \simeq N_C,\qquad C_1/N_C \simeq N_B .
```

Here is the tensor argument we will use. Let $N\subset H$ be finite normal subgroup schemes of a smooth algebraic group $G$. Suppose that every simple $N$-module $L$ and its projective cover $P$ lift to $G$, and every projective cover $Q$ for $H/N$ lifts to $G/N$. Then all projective covers for $H$ lift to $G$.

Indeed, take the tensor product of the two lifted covers, inflating the second. The functor

```math
\mathrm{Hom}_H(P\otimes Q,-)
 \simeq \mathrm{Hom}_{H/N}(Q,\mathrm{Hom}_N(P,-))
```

is exact. The head over $N$ of $P$ is a rational $G$-module since its radical is stable under $G(k)$ and $G$ is smooth. Use this head as the choice of lift of $L$. Every simple $H$-module is isotypic on $N$. In fact, the radical of the distribution algebra of $N$ is invariant under $G(k)$, hence under $H$, and acts by zero on any simple $H$-module by nilpotence. For an $N$-type $L$, the image of the evaluation map from $L\otimes\mathrm{Hom}_N(L,-)$ is $H$-stable. Thus the simple $H$-modules over $L$ are exactly $L\otimes Y$ with $Y$ simple for $H/N$, by evaluation and Schur's lemma. The displayed formula shows that $P\otimes Q$ has just one simple head, $L\otimes\mathrm{head}(Q)$, with multiplicity one. This proves the assertion.

Consequently it suffices to produce the lifts for each very special kernel in its own ambient group. The simple modules will also lift in our constructions.

## The orthogonal side

The six short roots of $B$ are $\pm\epsilon_i$ for $1\le i\le 3$. Their coroots $2\epsilon_i$ have the same nonzero image $z$ modulo twice the coroot lattice, which is the even-sum sublattice of $\mathbb Z^3$. In the restricted Lie algebra of $N_B$, choose opposite root vectors $r_i,s_i$. The Chevalley relations give

```math
[r_i,s_i]=z,\qquad z^{[2]}=z,\qquad r_i^{[2]}=s_i^{[2]}=0.
```

All other brackets between distinct basis vectors vanish. The coefficient for two nonopposite short roots whose sum is long is $\pm2$ before reduction. The element $z$ is central.

The distribution algebra is the restricted enveloping algebra. In the summand $z=1$ it is the tensor product of three copies of the two by two matrix algebra. In each factor the two off-diagonal matrix units satisfy the relations, and their four ordered monomials span. The eight-dimensional spin module $R$ has $z=1$, by its highest weight $(\epsilon_1+\epsilon_2+\epsilon_3)/2$. It therefore supplies the simple projective for this summand.

For $z=0$ the algebra is a truncated polynomial algebra on six square-zero variables. Its only simple module is trivial. Its regular module lifts as $\mathrm{End}(R)$ with the conjugation action. Indeed, identify this endomorphism algebra with the $z=1$ summand. Commuting with $r_i$ deletes an $s_i$ if present in an ordered monomial and gives zero if absent. Commuting with $s_i$ deletes $r_i$ in the same way. The product of all six generators is therefore a free cyclic generator for the $z=0$ algebra.

## The symplectic side

Let $V$ be the natural six-dimensional $C$-module with alternating form $b$ and symplectic basis $e_i,f_i$. Give $\bigwedge^2 V$ the determinant pairing $b_2$ induced by $b$. Define

```math
c(u\wedge v)=b(u,v),\qquad
\omega=\sum_i e_i\wedge f_i,\qquad
A=\ker c = \omega^\perp .
```

Since $c(\omega)=3=1$ in $k$, the restriction of $b_2$ to $A$ is nondegenerate. Identify $u\wedge v$ with the operator

```math
x\longmapsto b(u,x)v+b(v,x)u.
```

The image of $A$ is $\mathrm{Lie}(N_C)$. Indeed, the twelve bivectors on different symplectic pairs give the short root spaces, while the sums $e_i\wedge f_i+e_j\wedge f_j$ give the short coroot space. Equivariance identifies the action on $A$ with the bracket.

For the representation theory of this kernel take $D=\mathrm{Spin}_6\simeq\mathrm{SL}_4$. The exterior square of its natural four-space is $V$, with the alternating form given by exterior multiplication into the determinant line. The resulting map $D\to C$ has central kernel $\mu_2$ and its differential has image $A$. One can see this on diagonal and elementary matrices. The roots of $D$ on the six-space are $\pm\epsilon_i\pm\epsilon_j$ for $i\ne j$, giving the same twelve lines, and the coroot images span the same two-space. Thus $D_1/\mu_2\simeq N_C$ by the equivalence for height-one group schemes. Inflation identifies the $N_C$-modules with the trivial central-character summand for $\mu_2$ in $D_1$-modules. The group scheme $\mu_2$ is diagonalizable even in characteristic two.

Use the chamber $x_1\ge x_2\ge |x_3|$ for $D_3$. The vector weights are $\pm\epsilon_i$ and $\rho=(2,1,0)$. In type $A_3$ notation the restricted highest weights trivial on $\mu_2$ are

```math
0,\quad \varpi_2,\quad \varpi_1+\varpi_3,\quad \varpi_1+\varpi_2+\varpi_3 .
```

They give the four simple modules $k,V,A,S$ for $N_C$. Here $A$ is the adjoint quotient $\mathfrak{sl}_4/kI$, with highest weight $(1,1,0)$. To see simplicity, an invariant subspace for the algebraic group containing a root vector contains all root lines and their brackets. A nonzero diagonal class has a nonzero bracket with some elementary matrix. Torus weight decomposition then proves simplicity, and the highest weight is restricted.

For the last module take

```math
S=\ker\bigl(w:V\otimes A\longrightarrow\bigwedge^3 V\bigr),
\qquad w(v\otimes a)=v\wedge a .
```

The map is onto since every exterior basis triple contains a pair from distinct symplectic pairs. The kernel has dimension $84-20=64$. It contains $e_1\otimes(e_1\wedge e_2)$, a vector of the highest possible weight $\rho$. Hence it contains the Steinberg simple as a composition factor for $D$. The latter already has dimension $2^6=64$. Thus $S$ is the Steinberg module for $D$, and is simple projective for $N_C$. We use the usual restricted-weight classification, Steinberg projectivity and the baby Verma description of Steinberg as in Jantzen, *Representations of Algebraic Groups*, second edition, Part II, Chapters 3, 9 and 11, <https://doi.org/10.1090/surv/107>.

## Projective multiplicities

Write $P_X$ for the $N_C$-projective cover of $X$. For a rational $D$-module $M$ the number of Steinberg summands of $S\otimes M$ over $D_1$ is

```math
\sum_{\nu\in 2X(D)} \dim M_\nu .
```

Here $X(D)$ denotes the weight lattice of the chosen maximal torus. Indeed $S$ is the baby Verma of highest weight $\rho$. The tensor identity for induction from the first kernel of the corresponding Borel, followed by a weight flag for $M$, gives a filtration by baby Vermas of highest weights $\rho+\nu$. A factor contains $S$ exactly when $\nu\in 2X(D)$. In one direction the inducing characters then agree on the Borel kernel. In the other direction the factor has dimension 64 and would have to equal $S$, whose highest line over the positive unipotent kernel has character $\rho$ on the torus kernel. Exactness of $\mathrm{Hom}_{D_1}(S,-)$ gives the count.

The lattice $2X(D)$ consists of integer triples with coordinates of the same parity. For $M=k,V,A,S$ the counts are $1,0,2,16$, respectively. For $S$, only the eight sign choices of $(1,1,1)$ contribute. Each has multiplicity three in $V\otimes A$ and one in $\bigwedge^3 V$.

All four simples are self-dual. In particular $S$ is self-dual as a Steinberg module. For $M=V,A,S$ the multiplicity of $P_X$ in $S\otimes M$ is $\dim\mathrm{Hom}_{N_C}(S,M\otimes X)$. In addition to the counts above, $V\otimes V$ is too small to contain $S$, and $V\otimes A$ contains it once with a 20-dimensional quotient. Also $A\otimes A$ has no $S$ on restriction. Otherwise a rational $D$-composition factor would have highest weight $\rho+2\gamma$ for a dominant $\gamma$, by the Steinberg tensor product theorem. All weights of $A\otimes A$ have even coordinate sum. Since $\rho$ has odd sum, $\gamma$ must have half-integral coordinates, so $\gamma_1\ge 1/2$. This would give first coordinate at least three, whereas $A\otimes A$ has first coordinates at most two.

Thus the following are decompositions over $N_C$.

```math
\begin{aligned}
E=S\otimes V &\simeq P_A,
\\ S\otimes A &\simeq P_V\oplus S^{\oplus 2},
\\ W=S\otimes S &\simeq P_k\oplus P_A^{\oplus 2}\oplus S^{\oplus 16}.
\end{aligned}
```

The simple projective $S$ is also injective since the distribution algebra is a finite-dimensional Hopf algebra. Its isotypic summand and the complementary sum of blocks in any rational $C$-module are $C$-stable. Indeed $N_C$ is normal, $S$ extends to $C$, and $C(k)$ is dense. This gives lifts of $P_A$ and $P_V$. It remains to remove the two copies of $P_A$ from the non-Steinberg part of $W$.

## A projection and a bracket identity

Let $a_i,a^i$ be dual bases of $A$ for $b_2$. Use the following $C$-map on $V\otimes A$.

```math
P(v\otimes a)=\sum_i a_i v\otimes [a^i,a].
```

We show it is the orthogonal projection onto $S$. Write $d$ for the exterior coproduct from $\bigwedge^3 V$ to $V\otimes\bigwedge^2 V$, the sum over the three ways of selecting the first vector. For dual bases $u_j,u^j$ of $V$, put

```math
j(t)=\sum_j u_j\otimes(u^j\wedge t),\qquad
c_3(x\wedge y\wedge z)=b(x,y)z+b(y,z)x+b(z,x)y .
```

On $V\otimes A$ we have

```math
P=1+d w+j c_3 w.
```

For verification, the inverse tensor of $b_2$ on the full exterior square acts on $x\otimes y$ as the flip plus $b(x,y)\sum_j u_j\otimes u^j$, by expansion in the symplectic basis. The removed term $\omega\otimes\omega$ contributes zero on $V\otimes\bigwedge^2 V$ because $\omega$ acts as the identity on $V$ and hence as zero by derivations on $\bigwedge^2 V$. Applying the flip terms to the two exterior slots gives $1+d w$. The other terms give $j$ applied to $b(v,x)y+b(v,y)x$ on $v\otimes(x\wedge y)$. On primitive sums this is $j c_3 w$, since the extra term $b(x,y)v$ sums to zero.

Now $`w d=3\,\mathrm{id}`$ and $w j=0$. Thus $P$ lands in $S$ and restricts to its identity. Invariance of both forms makes $P$ self-adjoint in characteristic two. In particular the product form restricts nondegenerately to $S$.

We also need the identity

```math
\sum_{i\lt j} b_2(x,[a^i,a^j])[a_i,a_j]=0\qquad(x\in A).
```

The map on the left is equivariant. It is the bracket composed with its transpose for the determinant form on $\bigwedge^2 A$. By simplicity it suffices to test $x=e_1\wedge e_2$. Take the twelve root vectors and any basis of the diagonal two-space. The terms with one diagonal vector sum to zero because the diagonal weight functional pairs with itself under the inverse alternating form on this two-space. More explicitly, if $[h,x]=\alpha(h)x$, this coefficient is $`\sum_h\alpha(h)\alpha(h^*)`$ for dual diagonal bases. Of the pairs of root vectors, only the following unordered pairs can contribute, by weight.

```math
(e_1\wedge e_3,e_2\wedge f_3),\qquad
(e_1\wedge f_3,e_2\wedge e_3).
```

Each gives $x$ by the bivector action formula, so the sum is zero.

## The orthogonal quotient

Let $D_a$ denote the differential action of $a\in A$ on $S$. Define the $C$-equivariant map

```math
F:E\longrightarrow W,\qquad
F(s\otimes v)=\sum_i D_{a_i}s\otimes P(v\otimes a^i).
```

It is injective. The map $I:A\to E$ given by $I(x)=\sum_j P(u_j\otimes x)\otimes u^j$ is equivariant. Pair $F I(x)$ with $(u\otimes y)\otimes(w'\otimes z)$, where both simple tensors belong to $S$. Self-adjointness of $P$ and equivariance reduce the pairing to

```math
b(u,z w') b_2(x,y)+b(u,w') b_2([z,x],y).
```

Indeed the second factor of the pairing contracts the two dual bases to $w'$ and $z$, leaving $D_z P(w'\otimes x)$ in the first factor. Take

```math
u=e_1,\quad w'=f_1,\quad y=e_1\wedge e_2,\quad
z=f_1\wedge e_3,\quad x=f_2\wedge f_3 .
```

Both test tensors have zero exterior product, $zw'=0$, and $[z,x]=f_1\wedge f_2$. The value is one. Since $E=P_A$ is indecomposable injective, its socle is simple. The nonzero $I$ identifies $A$ with this socle, so $F$ has zero kernel.

The image is totally isotropic. For $v,w'\in V$ the coefficient obtained by pairing the two projected factors in $F$ is

```math
\langle P(v\otimes a^i),P(w'\otimes a^j)\rangle
=\sum_r b(v,a_r w') b_2(a^r,[a^i,a^j]).
```

This follows from $`P^*=P=P^2`$ and invariance. For fixed $r$ these coefficients in $i,j$ are alternating. In the other tensor factor the two ordered terms for $i,j$ and $j,i$ therefore combine to the action of $[a_i,a_j]$, since the $D_a$ are self-adjoint and $D$ is a Lie action. The bracket identity with $x=a^r$ now gives $`F^*F=0`$.

Write $W_0$ for the complementary sum of blocks to $S$ in $W$. The two summands are orthogonal by self-duality of $S$ and absence of maps between distinct blocks. The image $U=F(E)$ lies in $W_0$, and $U\subset U^\perp$ there. The induced surjection $`W_0\to U^*`$ splits over $N_C$ by projectivity. The inclusion $U\to U^\perp$ splits over $N_C$ by injectivity. Since $E$ is self-dual, Krull–Schmidt gives

```math
U^\perp/U\simeq P_k\qquad\text{over }N_C .
```

The quotient is a rational $C$-module of dimension $4096-16\cdot64-2\cdot384=2304$. This finishes the lifts for $N_C$. Applying the tensor argument in both directions proves the claim.

The companion check at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/check_tensor.py> recomputes the bracket composite, projection, rank and Gram matrix over the prime field. The proof uses no numerical assumption.
