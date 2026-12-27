# The last vector projective and the rank-four consequence

**Reviewed written argument, 27 December 2026.** OpenAI Codex and Cinna Davis. This is part of <https://github.com/1337isnot1337/solved-conjectures/issues/3038>.

Let $C=\mathrm{Sp}_8$ over an algebraically closed field $k$ of characteristic two. Set $D=\mathrm{Spin}_8$, and let $K$ be the image of its first Frobenius kernel in $C$. We construct a rational $C$-module that restricts to the projective cover $P_V$ of the natural module $V$ over $K$. This gives the remaining cases for the simple groups of ranks three and four in characteristic two, using the previous arguments and published results as detailed below.

We use the modules and notation of <https://github.com/1337isnot1337/solved-conjectures/blob/06942ee800033c248bd1069107471c34019f2be7/research/humphreys-verma/vector-sector.md>. The four simple modules in the vector central character are $V,Y,U,Z$ of dimensions $8,48,160,784$. Put $W_L=S\otimes L$, where $S$ is the short Steinberg module of dimension 4096 and highest weight $\delta=(3,2,1,0)$. The first three tensor products give, over $K$,
```math
W_V=P_Z,\qquad W_Y=P_U\oplus 2P_Z,\qquad W_U=P_Y\oplus2P_U\oplus4P_Z.
```
A coefficient before a module denotes a direct sum of that many copies. For the finite calculations run <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/check_stable.py> in the same directory as the three scripts it imports, with Python 3.10 or later and assertions enabled.

## The last tensor product

The simples $Y,U$ are the nondegenerate submodules of $\bigwedge^3 V$ and $V\otimes A$ defined in the preceding argument. In $A\otimes Y$ generate a subspace from the highest tensor, of weight $(2,2,1,0)$, by the four positive and four negative simple root operators of $D$. It has dimension 792. Its quotient by the radical of the restricted form has dimension 784, and the highest tensor survives. Here are details of the verification.

The function `models` generates the subspace in order of discovery, retaining the first independent columns. In that order `Module` chooses successive hyperbolic pairs, each time taking the first remaining vector and its first available partner, and orthogonalizing the rest. A vector with no partner is discarded. It checks the dimensions, the opposite weights within each pair, the projection onto their span and the radical condition on the discarded part. On the original space and on the quotient it checks stability and descent for the Lie operators, all coefficients of the four simple positive root groups of $C$ and opposition. Thus $C$ acts on this quotient. For opposition we exchange $e_i,f_i$ in every pair. The positive simple groups and their opposites generate $C$, by the rank-two commutator argument of <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/contraction.md>.

Opposition takes the highest tensor to its opposite, which pairs with it nontrivially. Thus the top survives. Restriction to $D$ has the simple constituent with the indicated highest weight and its dimension is already 784 by the weight table in the preceding argument. This proves that the quotient is $Z$ with the desired rational action. All four modules have nondegenerate invariant pairings. We order the basis in pairs, so index $i$ pairs with the index obtained by changing its last binary digit. Opposition need not simply exchange these two vectors.

Write $\sigma$ for the 16-dimensional spin module of $C/K\simeq\mathrm{Spin}_9$ pulled back to $C$. Its highest weight in our coordinates is $\tau=(1,1,1,1)$, and its sixteen weights are all the sign choices. Indeed the special isogeny pulls back each short root of $B_4$ to $2e_i$ up to sign, and the spin weights in $B_4$ are the half sums with all signs.

For $M$ of vector central character the socle multiplicity space $\mathrm{Hom}_K(M,W_Z)$ equals $\mathrm{Hom}_K(S,M\otimes Z)$ by the pairings. A parameter of weight $\nu$ in the latter space corresponds exactly to a vector of weight $\delta+\nu$ killed by all twelve positive root vectors of $D$. This follows from the Steinberg baby Verma description over $D_1$ since $\nu$ lies in $2X(D_4)$, and all the relevant actions descend to $K$. The weight bound for a dominant shift is
```math
\delta+\nu\le (4,4,2,0)
```
in the dominance order of $D$. Indeed the highest weight of every $M$ in this list is at most that of $Z$. Thus $\nu_1\le1$, and since all its coordinates have the same parity, the only possibilities up to the $D$ Weyl group are $0$ and $(1,1,1,\pm1)$. The previous three tensor products had only zero shifts, which by symmetry handles the first three $M$ here.

The function `highest` forms the simultaneous kernel of all twelve operators on the indicated weight space. Its dimensions for $\nu=0$ in the order $V,Y,U,Z$ are $1,2,4,4$. For $M=Z$ the two spin shifts give dimensions two each. Each nonzero orbit has eight members. Consequently
```math
W_Z|_K\simeq P_V\oplus 2P_Y\oplus4P_U\oplus36P_Z .
```

## Adding four copies

Use the rational modules
```math
H=W_Z\oplus4 W_V,\qquad E=W_U\oplus(W_V\otimes\sigma).
```
Give $H$ the orthogonal sum form. We have $H|_K\simeq P_V\oplus 2E|_K$. The two injections $i,j:E\to H$ below are rational for $C$ and have mutually orthogonal images. Since $E|_K$ is projective, injective and self-dual, first split the surjection from $H$ onto $`i(E)^*`$ over $K$. Then split $j(E)$ out of its kernel. Cancellation shows that the rational module
```math
i(E)^\perp/j(E)
```
restricts to $P_V$. Its dimension is $4096(816-2\cdot288)=983040$.

### Coordinates of the two maps

For a $K$-map $W_L\to W_T$ use the coefficient $y\in L\otimes T$ of $s_+$ in the first output of the adjoint map
```math
S\longrightarrow S\otimes L\otimes T
```
at $s_+$. We normalize the lowest and highest vectors of $S$ to pair to one. The coordinate calculation in <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/contraction.md> applies verbatim on $D_1$. It uses the Steinberg module for the same positive roots. The permissible weights of $y$ are those in $2X(D_4)$.

Under the $C$-action on this Hom space, the positive simple groups corresponding to $e_i-e_{i+1}$ act in these coordinates by the even coefficients of their ordinary actions on $L\otimes T$. The group for $2e_4$ acts by its full ordinary action. Indeed the first three strings on $S$ from $\delta$ have length one and the last has length zero. For the last assertion $\delta\pm2e_4$ and every further step on this line lie outside the convex hull of the $D$ Weyl orbit of $\delta$. This also shows that $s_+$ is a highest vector for $C$.

Each of the two lists `left` and `right` at the end of the script specifies six parameters in order.

| Parameter | Input | Output | Weight |
| --- | --- | --- | --- |
| $r$ | $W_V$ | $W_Z$ | $\tau$ |
| $h$ | $W_U$ | $W_Z$ | $0$ |
| $d_1,d_2,d_3,d_4$ | $W_U$ | the four $W_V$ | $0$ |

For a given input and output, `basis` lists the basis pairs of the indicated total weight in lexicographic order. Bit zero of a parameter selects the first pair, bit one the next, and so on. The function `parameter` checks vanishing of every positive-degree coefficient required by the four simple root groups. The resulting highest vectors in the Hom space define maps from $k$ and $\sigma$ by the Weyl module property for the quotient $C/K$. The spin module there is minuscule. This constructs the two maps $E\to H$. On $W_V\otimes\sigma$ only the component into $W_Z$ is used.

### Injectivity

The top tensors $v\in M\otimes L$ found by `highest` at weight $\delta$ give every map $M\to W_L$ for $L=U,V$. Compose with a map of parameter $y$ as above. The adjoint $S\to M\otimes T$ has bottom tensor
```math
F_{\rm all}\,\mathrm{contr}_L(v,y).
```
Here $F_{\rm all}$ is the product of all twelve negative root operators, one each, in the script's order. As in the exceptional case, transfer the first output of the map of parameter $y$ by the form. The resulting bottom coordinate is the same $y$, so the whole bottom tensor is $F_{\rm all}(s_+\otimes y)$. Applying the map with top tensor $v$ and contracting gives the formula.

The script retains the entire resulting tensor in every output component. For $W_U$ it checks ranks $1,2,4$ for $M=Y,U,Z$ respectively, for each of the two maps. For the other summand it checks a nonzero tensor for $M=Z$ at the highest parameter of $\sigma$. This gives injectivity on that multiplicity space by simplicity of $\sigma$. The two sources of $Z$ in the socle are independent because the first has only weight zero in the multiplicity space, whereas $\sigma$ has no such weight. Thus each map is injective on the entire socle, hence injective.

### Orthogonality

Let $w$ denote opposition. For parameters $y,z$ with a common output $W_T$ put
```math
B(y,z)=\sum_{I,J}\langle w E_{I^c}s_-,E_{J^c}s_-\rangle\,
              \mathrm{contr}_T(wE_I y,E_J z).
```
The sums run over subsets of the positive roots with induced order. This is the endpoint pairing for the lowest member of the left family and highest member of the right, by expansion of the coproduct as in the exceptional calculation. The matrix in angle brackets is computed directly on $S\subset A\otimes X$ by `check_contraction.py`. The code `pairing` contracts only the second output slots, leaving both free inputs. The two input types may differ.

Denote the parameters of $j$ by primes. The four tests are
```math
B(r,r')=B(r,h')=B(h,r')=0,\qquad
B(h,h')+\sum_{a=1}^4 B(d_a,d'_a)=0 .
```
For the last equality the four additional components in $H$ enter because the form is an orthogonal sum. Endpoints detect the full $K$-pairing by the injectivity of the coordinate map after adjunction. The lowest and highest parameters suffice by generation of the tensor product of the two simple parameter modules from the lowest times the highest vector, as proved in the exceptional argument. This proves the required orthogonality.

## Consequences

The construction of $P_V$ completes the vector sector. Triality gives the other two nontrivial central characters for $D_1$. The transfer in <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/rank-four.md> supplies the trivial cover. Thus all sixteen indecomposable projectives lift in type $D_4$. For $K$ the four covers of trivial central character and the four of vector character exhaust the possibilities. Paired with the two projectives of the orthogonal special kernel as in the vector-sector argument, these give all sixteen for each of $B_4,C_4$.

**Corollary.** In characteristic two, if every simple factor of a connected semisimple simply connected group has rank at most four, then every projective indecomposable for every Frobenius kernel lifts to the group.

For the first kernel the new cases above, the rank-three proof and the exceptional proof give $B_3,C_3,B_4,C_4,D_4,F_4$. Use Theorems 3.1.2 and 5.1.1 of <https://arxiv.org/pdf/2609.13483#page=8> for type $A$ through $A_4$ and Theorem 7.4 of <https://arxiv.org/pdf/2606.23954#page=14> and the earlier cases there for rank two. For higher kernels apply the tensor argument in <https://github.com/1337isnot1337/solved-conjectures/blob/cba683ac666265fd3334ad649f4018e5a7ada5e9/research/humphreys-verma/rank-three-char-two.md> with normal subgroup $G_1$ in $G_r$ and quotient the Frobenius twist of $G_{r-1}$. The restricted simples lift by highest weight theory. Induction gives every cover. Finally for a direct product use external tensor products of the covers. These are projective with simple heads, and every simple is an external tensor product over the algebraically closed field.
