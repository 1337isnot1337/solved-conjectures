# Tilting lifts for every Frobenius kernel of Sp₆ in characteristic two

**Research draft, 27 December 2026.** OpenAI Codex and Cinna Davis. This strengthens one of the cases of [the lifting problem](https://github.com/1337isnot1337/solved-conjectures/issues/3038). It uses the first half of the [rank-three calculation](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/rank-three-char-two.md).

Let $C=\mathrm{Sp}_6$ over an algebraically closed field of characteristic two and let $r\ge1$. For every $2^r$-restricted dominant weight $\lambda$, the indecomposable tilting module
```math
 T(2(2^r-1)\rho-\lambda)
```
restricts to the projective cover of $L(\lambda)$ on $C_r$. Thus in this case the prescribed tilting modules themselves give the required lifts.

## Modules for the two special kernels

We use the notation of the rank-three calculation. Let $K$ be the kernel of the very special isogeny $C\to B=\mathrm{Spin}_7$. Then $C_1/K$ is the special kernel in $B$. Write $R$ for the pullback to $C$ of the eight-dimensional spin module of $B$. It is trivial on $K$, and its restriction to $C_1/K$ is simple projective. The other cover for this quotient is $R\otimes R$ since spin is self-dual.

The four simple $K$-modules $k,V,A,S$ used there have rational $C$-structures with highest weights $0,\omega_1,\omega_2,\omega_1+\omega_2$, respectively. They are tilting. Indeed their dimensions $1,6,14,64$ equal the respective Weyl dimensions. Here $V$ is the natural module, $A$ the kernel of symplectic contraction in its exterior square, and $S$ the Steinberg module for $K$ viewed as a central quotient of the first kernel of $\mathrm{Spin}_6$. The last description means that the Steinberg module of $\mathrm{Spin}_6$ descends to $K$.

The highest weight of $R$ is $\omega_3$. In particular $S\otimes R$ is the Steinberg module $\mathrm{St}$ of $C$. Indeed it is simple on $C_1$ by taking $K$-multiplicities, and has highest weight $\rho$. The same argument gives simple modules $L\otimes R$ for all four $K$-types $L$.

Write $P_L$ for the projective cover of $L$ on $K$. The rank-three calculation gives rational lifts and the following decompositions on $K$.
```math
 \begin{aligned}
 S\otimes V &\simeq P_A,
 \\ S\otimes A &\simeq P_V\oplus S^{\oplus2},
 \\ S\otimes S &\simeq P_k\oplus P_A^{\oplus2}\oplus S^{\oplus16}.
 \end{aligned}
```
The lift of $P_k$ in that calculation needs no tilting assertion. Only its existence and these multiplicities enter below. For any of the lifted $P_L$, the tensor argument there gives the two $C_1$-projective covers
```math
 Q(L\otimes R)=P_L\otimes R,\qquad Q(L)=P_L\otimes R\otimes R
```
up to isomorphism on $C_1$. The head over $K$ has the indicated rational structure, since two rational extensions of the same simple type differ by a character and $C$ has none.

## The eight covers

First take the weights with last coordinate one. Consider $\mathrm{St}\otimes M$ for $M=k,V,A,S$. For $M=k,V$ we get the indecomposable projectives $Q(S\otimes R), Q(A\otimes R)$ on $C_1$. For $M=A$ remove the $K$-Steinberg block. This is a rational direct summand decomposition because $S$ is simple projective for the normal kernel $K$ and extends to $C$. Its complement is $Q(V\otimes R)$ over $C_1$.

The same removal for $M=S$ gives a rational summand $W$ satisfying
```math
 W|_{C_1}\simeq Q(R)\oplus E^{\oplus2},
 \qquad E=\mathrm{St}\otimes V=Q(A\otimes R).
```
For clarity, the passage from the $K$-decompositions to these $C_1$-multiplicities can be checked on heads over $K$. For any $M$ in the list, the multiplicity space of each simple in the $K$-head of $S\otimes M$ carries an action of $B$. The multiplicities outside the $S$-block are one or two. These spaces are trivial as $B$-modules, since a nontrivial representation of the simple group $B$ has finite kernel and $\dim B>\dim\mathrm{GL}_2$. Tensoring by $R$ gives the required copies of spin on the multiplicity spaces. Every map to a simple $C_1$-module factors through the $K$-head. Since $\mathrm{St}\otimes M$ is projective over $C_1$, those multiplicities determine its summands outside the $S$-block.

We show that the two copies of $E$ split off rationally. The restriction map
```math
 \mathrm{Hom}_{C_1}(E,W)
 \longrightarrow
 \mathrm{Hom}_{C_1}(\mathrm{soc}_{C_1}E,W)
```
is onto, by injectivity of $W$ on $C_1$. Its target has dimension two and trivial action of $C/C_1$. The untwisted source embeds in
```math
 \mathrm{Hom}_{C_1}(\mathrm{St},\mathrm{St}\otimes V\otimes S)^{(-1)} .
```
This is the Frobenius contraction of $V\otimes S$ by [Donkin's theorem in Gros and Kaneda, (2.1)](https://arxiv.org/pdf/1707.00960#page=4). Its weights are the weights in $2X(C)$ of $V\otimes S$, divided by two. In orthogonal coordinates $X(C)=\mathbb Z^3$. A weight of $V\otimes S$ has each absolute coordinate at most three, and their sum at most four. This follows from the highest weight $(3,1,0)$ by signed permutations and dominance. Hence the only possible dominant weights after contraction are $0,\omega_1,\omega_2$.

All three corresponding simples are Weyl and induced modules. There are no extensions between them, by the vanishing of positive extensions from a Weyl module to an induced module. Thus the source is semisimple. Lifting a basis of the target gives two rational maps $E\to W$ which together inject the two simple socles. By the same argument for the duals we get rational maps $W\to E$ inducing arbitrary projections on the relevant heads. In fact $E$ is self-dual and $W$ is self-dual because the block decomposition is preserved by duality.

Choose the maps in the two directions so their composite on $E^{\oplus2}$ is invertible modulo the radical of its endomorphism algebra over $C_1$. Here is the justification. After fixing a $C_1$-decomposition as above, the two column maps give an invertible multiplicity matrix on the $E$-summands modulo the radical, by their action on the socles. The two row maps do so by their action on the heads. Maps through $Q(R)$ contribute zero to that matrix since $Q(R)$ and $E$ are nonisomorphic indecomposables. The product is invertible modulo the radical, hence invertible, and its inverse is rationally equivariant. This gives the rational splitting. Its complement restricts to $Q(R)$.

Each rational summand found this way is tilting by closure under tensor product and direct summands. Each is indecomposable because its restriction is.

For last coordinate zero we first need $\mathrm{St}\otimes R$ to be tilting. The exterior cube $\bigwedge^3 V$ has successive factors $V,R,V$. Indeed contraction onto $V$ has a 14-dimensional kernel containing the image of $v\mapsto\omega\wedge v$, where $\omega$ is the symplectic bivector. The intervening eight-dimensional quotient contains the highest weight $\omega_3$ and hence equals $R$. The kernel is the Weyl module of highest weight $\omega_3$. Its highest vector generates all eight triples on distinct hyperbolic pairs by signed permutations. The root operator of weight $-e_2-e_3$ on the highest triple gives $e_1\wedge(e_2\wedge f_2+e_3\wedge f_3)$, giving the six remaining vectors by signed permutations. The dimension agrees with the Weyl formula. Self-duality gives the other filtration, so the exterior cube is tilting.

In $\mathrm{St}\otimes\bigwedge^3 V$ take the $K$-Steinberg block. This exact projection kills $\mathrm{St}\otimes V$ since $P_A$ has no $S$ factor. It fixes $\mathrm{St}\otimes R$. The resulting rational direct summand is therefore $\mathrm{St}\otimes R$, proving the required tilting assertion.

Tensor each of the four retained summands by $R$. These tensor products are tilting since each is a summand of $(\mathrm{St}\otimes R)\otimes M$. Over $C_1$ they are precisely the four covers $Q(L)$ by the tensor formulas above. This gives all eight indecomposables.

To identify all the highest weights without a block calculation, use the general formula for $C_1T$-projectives. A rational lift of a projective indecomposable $Q(L(\lambda))$ has the canonical $C_1T$-structure, since its simple socle has a unique rational lift. The weights of this projective are bounded above by $2\rho-\lambda$. See [Sobaje, §§2.1–2.3](https://arxiv.org/pdf/1506.06115#page=3) and Jantzen, *Representations of Algebraic Groups*, second edition, II.11.9.

Here is a way to see that the upper weight occurs. Decompose $\mathrm{St}\otimes L(\rho-\lambda)$ into projective $C_1T$-summands. A summand covering $L(\eta)$ with torus shift $2\nu$ contains $L(\eta)\otimes k_{2\nu}$ in its socle. By adjunction and self-duality of the unshifted modules there is a nonzero map from $\mathrm{St}\otimes k_{2\nu}$ into $L(\eta)\otimes L(\rho-\lambda)$ over $C_1T$. Thus $\rho+2\nu\le\eta+\rho-\lambda$. Thus the upper bound $2\rho-\eta+2\nu$ on the summand is at most $2\rho-\lambda$. Equality forces $\eta-\lambda=2\nu$, hence $\eta=\lambda$ and $\nu=0$ by restriction of both weights. Since the tensor product has top weight $2\rho-\lambda$, the desired summand attains its bound. This identifies the eight tilting lifts.

## Higher kernels

For the usual reduction to height one, see [Bendel, Nakano, Pillen and Sobaje, §5.1](https://arxiv.org/pdf/2609.13483#page=8). Explicitly, write $\lambda=\lambda_0+2\lambda'$ with $\lambda_0$ restricted. Take the height-one tilting lift for $\lambda_0$ and tensor it with the Frobenius twist of the height $r-1$ tilting lift for $\lambda'$. It restricts to the required indecomposable projective by the normal-kernel tensor argument. It is tilting because the first factor is a summand of $\mathrm{St}\otimes T(\rho-\lambda_0)$ and the product of $\mathrm{St}$ with the twist of a tilting module is tilting, by the Steinberg tensor identities on both filtrations. Its highest weight is the stated one. Induction completes the proof.
