# Quantum Laurent positivity at a repeated mutation

This is a partial result for [ProofAtlas 394](https://www.proofatlas.ai/open-problems/#problem.positivity-of-quantum-cluster-characters-and-canonical-bases), tracked in [issue 3042](https://github.com/1337isnot1337/solved-conjectures/issues/3042). OpenAI Codex developed the argument for Cinna Davis's project. The general conjecture remains open.

## Two reductions

Use the quantum seeds of [Berenstein and Zelevinsky, §§3–5](https://doi.org/10.1016/j.aim.2004.08.003). A word gives a path of mutations from left to right. Say a path is **positive** if every cluster monomial at the start has nonnegative Laurent coefficients in the normalized torus at the end. Frozen powers may be arbitrary integers. It suffices to check the starting variables, since normalization and multiplication of based monomials only introduce powers of $v=q^{1/2}$.

**Return theorem.** Suppose the path has word $kUk$, where $U$ avoids $k$. At the seed just after the first mutation, freeze $k$. If the path $U$ in this smaller rank is positive, then $kUk$ is positive. For the starting variable in direction $k$ alone, it suffices to know positivity across $U$ of the two normalized monomials in its exchange numerator.

There is no restriction on the length or repetitions in $U$, on the symmetrizer, or on the frozen rows. For example, if the principal submatrix on the labels used by $U$ is skew-symmetric just after the first mutation, [Davison's theorem](https://annals.math.princeton.edu/2018/187-1/p03) supplies the hypothesis. All the other directions, including $k$, can be frozen while applying that theorem.

**Disjoint words.** If two consecutive paths are positive and their label sets are disjoint, their concatenation is positive. Indeed, the exponents of the variables untouched by the first path are nonnegative in the expansions of its starting mutable variables, by the valuation argument below. Variables changed in the first path stay fixed in the second. Thus all substitutions use only nonnegative powers of the variables changed in the second path.

These two rules work recursively. In particular, any word in which every label occurs at most twice and no two pairs of occurrences interlace is positive, in every rank. If the first label occurs once, detach it as a disjoint prefix. Otherwise its second occurrence ends a disjoint first block and the return theorem removes the two outside letters of that block. This proves the assertion by induction from the empty word and the one-step exchange formula.

## The lowest power of a fixed variable

Write $M$ for the toric frame, $B$ for the extended exchange matrix, $b_i$ for column $i$, and $\Lambda$ for the alternating matrix. We use
```math
 M(a)M(b)=v^{a^T\Lambda b}M(a+b),
 \qquad B^T\Lambda=(D\mid 0),
 \qquad D=\mathop{\mathrm{diag}}(d_1,\ldots,d_n).
```
All positive parts of vectors are taken entrywise. For a seed $V$ where the variable in direction $k$ is $Y$, write
```math
 P_{\pm,V}=M_V(-e_k+[\pm b_{k,V}]_+),
 \qquad R_V=M_V(b_{k,V}),
 \qquad Z_V=P_{+,V}+P_{-,V}.
```
Thus $Z_V$ is the exchange partner of $Y$ in that seed. We have the ordered identity
```math
 Z_V=(1+v^{d_k}R_V) P_{-,V}.
```
Indeed the product of $R_V$ with $P_{-,V}$ is $v^{-d_k}P_{+,V}$, by compatibility and the zero diagonal.

In each torus use the exponent of $Y$ as degree. The least degree extends to a valuation on its fraction field. To see this, write a Laurent polynomial as a skew Laurent polynomial in $Y$ over the division ring of the other variables, with coefficients on the left. Conjugation by $Y$ is an automorphism, so lowest terms multiply without cancellation. One can invert any nonzero such polynomial in the corresponding skew Laurent series field by factoring off its lowest term.

We use two facts along any path avoiding $k$.

1. The valuation is the same at all its seeds, and each unchanged or newly introduced variable other than $Y$ has valuation zero.
2. The initial form of $R_V$ in any other seed $W$ of the path is $R_W$.

For the first fact consider a mutation at $l\ne k$. Each exchange summand has nonnegative $Y$-degree, and at least one has degree zero. If $b_{kl}=0$, both branches have degree zero and the exchange is entirely in the division ring of the other variables. It is invertible there by the reverse exchange. If $b_{kl}\ne0$, only one branch survives in degree zero. It replaces the $l$-th generator by a monomial with $l$-th exponent $-1$ and all the other generators fixed. This monomial substitution is an isomorphism on the division rings of the other variables. In either case, the leading substitution is injective, so there is no cancellation of a nonzero homogeneous component of least degree. This also proves invariance on fractions.

For the second fact let $W=V[l]$ and write $B=B_V$. When $b_{kl}=0$ we also have $b_{lk}=0$, so column $k$ does not change and its $l$-th entry is zero. Otherwise let $s$ be the sign of $b_{kl}$. The surviving branch has exponent $-e_l+[-s b_l]_+$. Let $E$ be the identity matrix with column $l$ replaced by this vector. The leading substitution sends $M_W(a)$ to $M_V(Ea)$. There is no extra power of $v$ because $\Lambda_W=E^T\Lambda_V E$. The matrix mutation formula gives
```math
 E b_{k,W}=b_{k,V}+[s b_{lk}]_+ b_{l,V}=b_{k,V},
```
where the last equality uses skew-symmetrizability. In this formula the column factor in the signed matrix mutation uses $[s b_{lk}]_+$ and $E^2=I$. This proves the second fact across one edge. The injectivity from the first fact allows composition along the path.

## Proof of the return theorem

Let $V$ be the seed after the first $k$ and $W$ the seed after $U$. The starting variable in direction $k$ is $Z_V$. Express $P_{+,V}$ and $P_{-,V}$ in the torus of $W$. Each is a positive Laurent polynomial by the hypothesis on its numerator, since the remaining factor is $Y^{-1}$ up to a power of $v$. Their least degrees are both $-1$ by valuation invariance.

Let $H$ be the degree $-1$ part of $P_{-,V}$ in that torus. The degree $-1$ part of $Z_V$ is
```math
 (1+v^{d_k}R_W)H
     = Z_W\,P_{-,W}^{-1}H.
```
Here we used the ordered identity and the initial form of $R_V$. The product $P_{-,W}^{-1}H$ is positive, since the inverse factor is a single based monomial. Its degree is zero. It therefore involves only the variables unchanged by the final mutation. In $W[k]$ the remaining factor $Z_W$ is itself a variable. This proves positivity for the only slice where division might have caused cancellation.

Every term of higher degree has a nonnegative power of $Y$ and hence a positive expansion by the reverse exchange formula at $W[k]$. Each other starting mutable variable is unchanged by the first mutation. It has a positive Laurent expansion in $W$ by hypothesis and least $Y$-degree zero by the first fact. The final substitution again uses only nonnegative powers. This proves the theorem.

## Scope and sources

[Davison](https://arxiv.org/abs/1601.07918) proves the skew-symmetric case. Tang's preprints address [mutation-acyclic matrices](https://hexagonmath.org/pdf/2609.00124v4) and [rank three](https://arxiv.org/abs/2609.30387). [Mıhcı](https://github.com/firatmihci/quantum-positivity-skew-symmetrizable/blob/3247dc3c6a3d7c11e96824ac4cf9e92187aebdbc/main.tex) proves a theorem for prime-power symmetrizers up to scaling and gives examples where a shortest-path support condition fails. The fixed-variable valuation is also used by Tang in Lemma 3.1 and by Mıhcı in Section 9. The argument above additionally transports the ratio of the two numerator monomials and cancels the final exchange in the lowest slice.

A shortest counterexample among all integral compatible seeds would have to start and end in repeated labels, by the disjoint-word rule. If these labels agree, the common label must occur at least three times, by the return theorem. The two rules alone leave open interlaced pairs and repeated returns involving the same label. No formal verification is claimed.
