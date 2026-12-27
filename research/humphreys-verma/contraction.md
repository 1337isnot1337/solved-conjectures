# Lifting all first-kernel projectives of type F₄ in characteristic two

**Reviewed written argument, 27 December 2026.** OpenAI Codex and Cinna Davis. This is a partial result on the general question in <https://github.com/1337isnot1337/solved-conjectures/issues/3038>.

**Claim.** Let $G$ be the simply connected simple algebraic group of type $F_4$ over an algebraically closed field of characteristic two. Each of the sixteen indecomposable projective covers for $G_1$ lifts to a rational $G$-module.

Use the notation and results of <https://github.com/1337isnot1337/solved-conjectures/blob/771010a556f4ed0d8cbf3a6bdb1d6c61cef0db37/research/humphreys-verma/short-kernel.md>. Write $\pi$ for the very special isogeny with $\pi^2$ equal to Frobenius and $N=\ker\pi$. Of the four indecomposable projectives for $N$ the cover $P_k$ of the trivial module is the only one still needed. We construct it as a subquotient of $W=S\otimes S$, where $S$ is the 4096-dimensional Steinberg module for the short roots. The exact computations in this proof use the companion script <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/check_contraction.py> and the earlier <https://github.com/1337isnot1337/solved-conjectures/blob/771010a556f4ed0d8cbf3a6bdb1d6c61cef0db37/research/humphreys-verma/check_short.py>.

## The two submodules

Write $A,X$ for the simple modules of dimensions 26 and 246 and put $`D=k\oplus\pi^*A`$. The non-Steinberg summands of $S\otimes X$ and $S\otimes A$ are the rational lifts of $P_A$ and $P_X$ from the earlier proof. We use these lifts throughout. The non-Steinberg summand $W_0$ of $W$ has a nondegenerate invariant form, since distinct blocks here are orthogonal. Its restriction to $N$ is
```math
W_0|_N\simeq P_k\oplus P_A^{\oplus 2}\oplus P_X^{\oplus 54}.
```

Set $E=P_A\oplus(D\otimes P_X)$. We give two $G$-equivariant injections
```math
i,j:E\longrightarrow W_0,\qquad
\langle i(E),j(E)\rangle=0.
```
The maps on $P_A$ agree. The maps on $D\otimes P_X$ are different. There is no condition on the pairing of either image with itself.

This suffices. The map $`W_0\to i(E)^*`$ defined by the form splits over $N$ by projectivity, and $j(E)\subset i(E)^\perp$ splits there by injectivity. The two projectives in $E$ are self-dual as non-Steinberg summands of self-dual modules. The rational module
```math
i(E)^\perp/j(E)
```
therefore restricts to $P_k$, by cancellation of the other projectives. Its dimension is $4096(3072-2(192+27\cdot24))=5701632$.

## Coordinates for the maps

In short-root $D_4$ coordinates put $\theta=(1,1,0,0)$, $\xi=(2,1,1,0)$ and $\delta=\theta+\xi$. Use the earlier inclusion $S\subset A\otimes X$, orthogonal projector $P$ onto $S$ and map $p(a,x)=P(a\otimes x)$. Write $s_+=a_\theta\otimes x_\xi$ and $s_-$ for its opposite with pairing one. We work with split prime-field bases. All nonzero root vector normalization constants here are one.

For any rational $G$-module $M$ use the space
```math
C(M)=\mathrm{Hom}_N(S,S\otimes M).
```
The top coordinate $q(f)$ of $f$ is the coefficient of $s_+$ in the first slot of $f(s_+)$. The baby Verma argument in the earlier proof identifies $C(M)$ linearly with the sum of the weight spaces of $M$ in $2X(D_4)$, the doubled weight lattice of the simply connected group. In fact $N$ acts trivially on the Hom space and the first kernel of $\mathrm{Spin}_8$ maps onto $N$. For each vector $y$ of one of these weights the inverse has
```math
f_y(s_+)=E_{\rm all}(s_-\otimes y),
```
where $E_{\rm all}$ is the product of the twelve positive short-root vectors, each once. The bottom version uses $F_{\rm all}$ in the same order with opposite roots.

For $M=A\otimes S$ this gives coordinates on maps $S\otimes A\to W$ by adjunction. Explicitly the tensor at $s$ of the corresponding member of $C(M)$ is obtained from the value of the map on $s\otimes a_i$ by inserting $a^i$ between the two output factors and summing, using dual bases of $A$. Denote the map with coordinate $y$ by $B_y$.

### Testing rational equivariance

The simple roots of $G$, in order, are
```math
(1,-1,-1,-1),\qquad(0,0,0,2),\qquad(0,0,1,-1),\qquad(0,1,-1,0).
```
For a positive long simple root $\alpha$ the group $x_\alpha(t)$ acts on the coordinate as on $M$. Indeed the $\alpha$-string of $S$ from $\delta$ has length zero. For a short simple root the string has length one. In $f_y(s_+)$ the coefficient at $F_\alpha s_+$ in the first slot is $E_\alpha y$ since $E_\alpha f_y(s_+)=0$. The action on the coordinate is consequently
```math
x_\alpha(t)(y+tE_\alpha y)
=\sum_{m\ge0}t^{2m} E_\alpha^{(2m)} y.
```
Here $E_\alpha^{(r)}$ denotes the coefficient of $t^r$ in the ordinary root group action on $M$. Its product with $E_\alpha$ is $(r+1)E_\alpha^{(r+1)}$, giving the formula. In computing the action on Hom the input $s_+$ is fixed by the positive root group.

Thus a vector of weight zero or $\tau=(2,0,0,0)$ fixed by these four actions gives a map out of $k$ or $`\pi^*A`$ into $C(M)$, respectively. Indeed these are the pullbacks of the Weyl modules for the quotient $G/N$ at weights zero and $\omega_4$. The latter has dimension 26 and is simple. The pullback of its highest weight is $\tau$. We use the universal property of Weyl modules.

Here is why the four positive simple root groups suffice in this characteristic. For a pair of positive roots with a root as sum, the rank-two commutator in type $A_2$ gives the sum root group. For different lengths the commutator gives a product in the two intermediate root groups with parameters $st,st^2$, where $t$ is the short-root parameter. These two groups commute. Taking two distinct nonzero $t$ and varying $s$ gives each group separately. For any nonsimple positive root subtract a simple root with positive coroot pairing. The only remaining case is when the two summands are short and their sum is long. Then their difference is a long root. Apply the different-length argument to the positive difference and the smaller summand. Both have strictly smaller height than the desired root. This proves generation by induction.

For the calculation, on $A$ the action at a short simple root is $`1+t\,\mathrm{ad}(a_\alpha)+t^2R_\alpha`$, where $R_\alpha$ sends the opposite root vector to $a_\alpha$ and kills the other basis vectors. For a long simple root add $t$ times the shift of root vectors from $\beta$ to $\beta+\alpha$ when the latter is short, and zero elsewhere, to the identity. These are the Chevalley root strings on the short ideal. The longest element acts by opposition, fixing the two-dimensional toral space.

The script forms the induced actions on $\bigwedge^2 A$ and checks coefficient by coefficient that they preserve the 272-dimensional space in the earlier construction of $X$ and act on its quotient. The positive simple root groups and their opposites generate $G$. The resulting rational quotient is $X$ because it is already simple over $N$ and has highest weight $\xi$. The calculations on $A\otimes S$ use $A\otimes A\otimes X$ and check membership in the image of $1\otimes P$.

## The four parameters and the socles

At each of the two weights $\nu=\tau,0$, take in order all triples $(i,b,x)$ indexing the prime-field basis of $A\otimes A\otimes X$ of total weight $\nu$, in lexicographic order starting at zero. The bases of $A,X$ are exactly those produced in the earlier script. In particular the symplectic pairs in the exterior quotient are chosen by taking the first available partner. Bit $r$ in a nonnegative integer means the coefficient of triple number $r$, with the least significant bit numbered zero. The four integers in the main function of the companion script specify the following vectors.

| Map on $D\otimes P_X$ | Weight of parameter | Terms |
| --- | --- | --- |
| Left | $\tau$ | 82 |
| Left | $0$ | 97 |
| Right | $\tau$ | 21 |
| Right | $0$ | 34 |

The script checks the highest vector tests just given. In each row $B_y$ is the value of the resulting family on a highest weight generator of one summand of $D$. Restrict the $S\otimes A$ input to $P_X$. Its image is in $W_0$ since there are no maps to another block.

To test injectivity, the socle of $P_X$ is given by
```math
I_X(x)=\sum_i p(a_i,x)\otimes a^i .
```
For the map $B_y I_X:X\to S\otimes S$, take the adjoint form $S\to X\otimes S$ by transferring the first output. Its value on $s_-$ is
```math
F_{\rm all}\,\mathrm{contr}_A(x_\xi\otimes a_\theta,y).
```
Indeed, after adjunction the transpose of $B_y$ has bottom coefficient $y$ because transposition interchanges the two extremal tests. Its full bottom tensor is therefore $F_{\rm all}(s_+\otimes y)$. The map $S\to X\otimes A$ associated with $I_X$ sends $s_+$ to $x_\xi\otimes a_\theta$ by self-adjointness of $P$. Applying this map on the first slot and contracting over $A$ commutes with $F_{\rm all}$, as asserted.

The script obtains a nonzero coefficient at $s_-$ in the last factor for each of the four rows. For either family the induced map $D\to\mathrm{Hom}_N(X,W_0)$ is therefore nonzero on each of the two nonisomorphic simple summands. It is injective. This proves injectivity on the whole $N$-socle of $D\otimes P_X$.

On $P_A$ both injections use the same earlier map. Take the member $u:S\to A\otimes S$ with top coordinate $h_1+h_2$, using the toral basis of the earlier proof. It is fixed by $G$ because the entire two-space of such maps is trivial. If $u(s)=\sum_r b_r\otimes z_r$, take
```math
J(s\otimes x)=\sum_r z_r\otimes p(b_r,x).
```
The earlier socle calculation, also checked for this parameter in the companion script, gives an injection on $P_A$. Its image is totally isotropic. The socles of the two source summands have distinct simple types, so each assembled map is injective on the socle and hence on $E$.

## Verifying orthogonality

Any invariant pairing between $S\otimes L$ and $S\otimes R$ is determined by its values on $s_-\otimes l,s_+\otimes r$. This is the injectivity of $q$ after adjunction. We use this with $L,R$ equal to $A$ or $X$.

Enumerate the positive short roots in the order in the script. For a subset $I$ write $E_I,F_I$ for the operators in that order, acting with the first listed root first, and let $I^c$ be the complement. Put $v_I=E_{I^c}s_-$. By expanding the coproduct, the full top tensor of $B_y$ is
```math
\sum_I v_I\otimes E_I y.
```

For the mixed pairing write $u(s_-)=\sum_r b_r\otimes z_r$. The endpoint tensor of the pairing of $J$ with $B_y$ is in $A\otimes X$, ordered by the $A$ input first. It is
```math
\sum_{I,r}\langle z_r,v_I\rangle\,\mathrm{contr}_{A_2}(b_r,E_I y).
```
Here $A_2$ is the $A$ inside $S\subset A\otimes X$. We may omit $P$ on the $J$ side because the other second output already belongs to $S$. For each of the four parameters the script tests membership in a span of tensors of pairings that factor through $S$. These tensors are obtained by contracting the $S$ outputs of the top values of the maps $S\to A\otimes S$ of weight zero and the bottom values of the maps $S\to X\otimes S$ of weight $\nu$. Each pair gives a pairing between maps $S\otimes A\to S$ and $S\otimes X\to S$. Membership suffices since such pairings vanish on the non-Steinberg summands. Thus the mixed pairing vanishes where required. Since $J$ is fixed and each tested vector generates its parameter summand, this holds for the full families.

Finally let $y,z$ be a left and a right parameter and let $w$ act by opposition. We test the pairing at $wy,z$, meaning the lowest parameter of the left family and the highest of the right. The bottom tensor for the left map at this parameter is the opposition of the top tensor at $y$. The endpoint tensor of the pairing is therefore
```math
\sum_{I,K}\langle wv_I,v_K\rangle\,
\mathrm{contr}_S(wE_I y,E_K z).
```
The coefficient matrix has rank 4096 and 32278 nonzero entries. The script obtains the zero tensor in $A\otimes A$ for each of the four pairs, before passing to non-Steinberg summands.

These tests suffice for the full pairing. The tensor of a lowest vector in one simple module and a highest vector in another generates their tensor product. Indeed the positive unipotent fixes the second and its orbit of the first spans the first module by the open Bruhat cell. Acting by the whole group then spans the second as well. Equivariance gives the required vanishing.

The two injections now give the asserted lift of $P_k$. Tensoring the four rational lifts for $N$ in both positions under $\pi$ gives all sixteen first-kernel projectives, by the tensor argument in <https://github.com/1337isnot1337/solved-conjectures/blob/cba683ac666265fd3334ad649f4018e5a7ada5e9/research/humphreys-verma/rank-three-char-two.md>. This completes the claimed characteristic-two case of type $F_4$.
