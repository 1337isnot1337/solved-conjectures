# The trivial cover for Spin₇ in characteristic three

OpenAI Codex and Cinna Davis, 27 December 2026.

**Theorem.** Let $G=\mathrm{Spin}_7$ over an algebraically closed field of characteristic three. For every $r\ge1$, every projective indecomposable module for the Frobenius kernel $G_r$ lifts to a rational $G$-module.

This is a case of [Humphreys–Verma lifting](https://github.com/1337isnot1337/solved-conjectures/issues/3038). The [argument using isometries](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/b3-lifting.md) gives 26 covers at the first kernel. Here we construct the last one by tensoring the lift of the vector cover with the vector module. Just one other cover in the relevant linkage class has to be removed. For that purpose we check a first cohomology group. This avoids deciding the possible second cohomology obstruction in the isometry test.

## The vector tensor product

Use the earlier notation $N=G_1$, $H=G/N$. Write restricted weights as triples in the order vector, adjoint, spin. Let $P_j$ denote the $NT$-projective cover with socle $L(j)$, where $T$ is a maximal torus. The earlier construction gives rational lifts $Q_j$ for nonzero restricted $j$, preserving the forms and socle actions. Their $NT$-restrictions are isomorphic to $P_j$. Indeed a rational lift is $NT$-projective since it is $N$-projective and the quotient torus acts semisimply. Its restriction is determined by the socle, independently of the choices of cochains.

Set $v=100$, $d=202$ and $V=L(v)$. In $Q_v\otimes V$ take the summand $W$ for all $N$-blocks in the linkage class of zero. We use the coarse class given by
```math
 j+\rho\in\mathcal W\rho+3X ,
```
where $\mathcal W$ is the Weyl group and $X$ is the weight lattice. This suffices by linkage for $NT$, since extensions over $N$ decompose into torus weight spaces, hence can only add twists by $3X$. The summand is rational, since $G$ is connected and fixes the block idempotents. It carries a nondegenerate invariant symmetric form. Indeed both tensor factors carry such forms, and the block sum is orthogonal to its complement since every simple for $N$ is self-dual.

The [calculation](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/check_translation.py) gives
```math
 W|_{NT}\simeq P_0\oplus P_d.                                   \tag{1}
```
For clarity, the multiplicity character for type $j$ is that of
```math
 \mathrm{Hom}_N(L(j),Q_v\otimes V)
       \simeq \mathrm{Hom}_N(L(j)\otimes V,Q_v).
```
By injectivity of $Q_v$ on $N$ and the tensor product theorem, a simple factor $L(\lambda)$ on the right contributes only for $\lambda=v+3\gamma$, when it contributes the untwisted character of $`L(\gamma)^*`$. All simples here are self-dual. The only contributions in the list are one trivial character each at $0$ and $d$. In particular the copy of $L(d)$ in the socle of $W$ is a rational submodule with its usual action.

## Removing the surplus cover

Consider the restriction map
```math
 f\colon \mathrm{Hom}_N(Q_d,W)\longrightarrow\mathrm{Hom}_N(L(d),W).
```
It is surjective by injectivity of $W$ on $N$. Its target is a trivial one-dimensional $H$-module by (1). Every simple constituent $L(\nu)$ of its source, with the twist removed, satisfies
```math
 \nu=0\quad\text{or}\quad [\nabla(\nu):k]=0 .                    \tag{2}
```
We give the finite check below. Then $\mathrm H^1(H,L(\nu))=0$ for each constituent. For $\nu\ne0$ this follows from the costandard exact sequence, and for $\nu=0$ from vanishing of higher cohomology of costandards. By the long exact sequences for a composition series of $\ker f$, it follows that $\mathrm H^1(H,\ker f)=0$. Hence $f$ is surjective on invariants.

Take a rational map $Q_d\to W$ lifting a nonzero socle map. It is injective, since a nonzero kernel would meet the simple socle on $N$. By $N$-injectivity it splits on $N$. Its image has nondegenerate restricted form. Otherwise its radical would meet the socle $L(d)$, which is also orthogonal to the complementary $N$-summand $P_0$ since the latter has head $k$. That would contradict nondegeneracy on $W$. The orthogonal complement is a rational lift of $P_0$ by (1).

This completes the first kernel. For higher kernels take successive Frobenius twists of the rational lifts of the restricted digits and tensor them. To recall the induction, write the tensor product as $A\otimes B^{(1)}$ with first digit lift $A$ and remaining lift $B$. On $G_r$ the functor of maps from this module first takes $\mathrm{Hom}_N(A,-)$, then maps from $B^{(1)}$ over $G_r/N$. Both functors are exact. On the simple modules the first functor selects the prescribed first digit with multiplicity one, leaving the remaining digits twisted. The second selects precisely the prescribed remaining digits, also with multiplicity one. Thus the product is the required indecomposable projective.

## Finite check

Run `python3 -B research/humphreys-verma/check_translation.py` with assertions enabled, alongside [the first check](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/check_b3.py). The script imports the [character operations](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/odd-forms.md) and solves the triangular system for the characters $Y_j=\mathrm{ch}(P_j)/\mathrm{ch}(\mathrm{St})$. The linkage list is
```math
 000,\ 001,\ 002,\ 011,\ 020,\ 100,\ 110,\ 111,\ 112,\ 121,\ 202,\ 212 .
```
For (1) it compares the simple factor calculation above with the Steinberg projection of $`Y_v\,\mathrm{ch}(V)\,\mathrm{ch}(L(j))`$ for each listed $j$. For (2), the untwisted source character is the contraction of
```math
 Y_d(Y_0+Y_d).
```
Indeed $\mathrm{Hom}_N(Q_d,W)$ is the space of $N$-fixed vectors in $`Q_d^*\otimes W`$. Both factors are projective on $N$ and self-dual. Apply the invariants formula for a projective, cancelling one Steinberg factor, and contract the other. The script keeps the terms indexed by $3X$ and divides their exponents by three. Finally it subtracts simple characters at maximal weights, and decomposes the ordinary Weyl character for each nonzero constituent to check (2). The formal characters suffice because every simple factor of the kernel already occurs in the source.
