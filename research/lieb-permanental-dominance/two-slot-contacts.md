# A two-slot variational comparison for symmetric tensors

Research note by OpenAI Codex and Cinna Davis, 27 December 2026. Partial work on <https://github.com/1337isnot1337/solved-conjectures/issues/351>.

Let $`T`$ be a unit tensor of order $`k\ge2`$ on a finite-dimensional complex Hilbert space. Assume that exchanging its first two slots preserves it. For a Hermitian operator $`H`$ set

```math
 q_T(H)=\langle T,(H\otimes H\otimes I)T\rangle .
```

The identity acts on all remaining slots. Let $`\mathcal A_T`$ consist of the positive definite $`C`$ such that

```math
 q_T(H)\le \operatorname{tr}(H C H C)\qquad (H\succeq0).
 \tag{1}
```

**Proposition.** If $`T,U`$ both have the stated symmetry and $`C\in\mathcal A_T`$, $`D\in\mathcal A_U`$, then

```math
 |\langle T,U\rangle|\le\operatorname{tr}(C D).
 \tag{2}
```

The sets in this assertion are nonempty. For every positive semidefinite $`S`$ the exposure $`\Psi_T(S)=\inf_{C\in\mathcal A_T}\operatorname{tr}(CS)`$ satisfies

```math
 \Psi_T(S)^2=\inf_{H\succ0}
    q_T(H)\operatorname{tr}(S H^{-1} S H^{-1}).
 \tag{3}
```

In particular, if $`\rho_T`$ is the one-slot density on the first slot, then

```math
 \Psi_T(S)\le \operatorname{tr}(\sqrt{\rho_T}\,S),\qquad
 \Psi_T(S)^2\le (\operatorname{rank} S)q_T(S).
 \tag{4}
```

Thus one may optimize the two-slot estimate separately at each tensor before applying a common covariance argument. The resulting comparison of a pair holds for every choice in the two sets. The density choice in the first bound of (4) recovers the affinity comparison of Peng and Wu, [Block order three](https://github.com/zxcipo753/lieb-1966-marcus-1965-permanental-dominance-resolution/blob/27d8653d18ee0d3676b2149f5a321a8caf1596c9/sec_a3_cubic.tex). The second bound can vanish even when the first is positive. For example, for the normalized symmetric product of three orthonormal vectors, take $`S`$ to project onto just one of them.

## Comparing two tensors

There is a positive definite $`H`$ with $`H C H=D`$. Take

```math
 H=C^{-1/2}(C^{1/2}D C^{1/2})^{1/2}C^{-1/2}.
```

Apply Cauchy–Schwarz after acting on the two slots of $`T`$ by $`H^{1/2}`$ and on the two slots of $`U`$ by its inverse. Then

```math
 |\langle T,U\rangle|^2\le q_T(H)q_U(H^{-1})
 \le \operatorname{tr}(H C H C)\operatorname{tr}(H^{-1}D H^{-1}D)
 =\operatorname{tr}(CD)^2 .
```

This proves (2).

## A density estimate

For any tensor $`V`$ symmetric in the first two slots, without a normalization assumption, let $`\rho`$ denote its reduced density on the first slot, of trace $`\|V\|^2`$. We show that

```math
 q_V(K)\le \operatorname{tr}(K\sqrt\rho\,K\sqrt\rho)
 \qquad (K=K^*).
 \tag{5}
```

It suffices to work on the range of $`\rho`$, compressing $`K`$ there, since both of the first two slots are supported on that range. Assume $`V\ne0`$. On the real Hilbert space of Hermitian matrices with trace inner product, define $`L`$ by

```math
 \operatorname{tr}(Y L(X))=\langle V,(Y\otimes X\otimes I)V\rangle .
```

Then $`L`$ is self-adjoint by symmetry, preserves the positive semidefinite cone, and $`L(I)=\rho`$. Consequently the self-adjoint map

```math
 M(X)=\rho^{-1/4} L(\rho^{-1/4} X\rho^{-1/4})\rho^{-1/4}
```

preserves the cone and fixes $`\sqrt\rho`$. Each eigenvalue has modulus at most one. Indeed for any Hermitian $`X`$ choose $`b`$ with $`-b\sqrt\rho\preceq X\preceq b\sqrt\rho`$. Every iterate $`M^j(X)`$ satisfies the same bounds, so no eigenvector can have eigenvalue of modulus greater than one. Thus $`\operatorname{tr}(X M(X))\le\operatorname{tr}(X^2)`$. Set $`X=\rho^{1/4}K\rho^{1/4}`$ to get (5).

## Optimizing the exposure

For any positive definite $`H`$ put $`V=(H^{1/2}\otimes H^{1/2}\otimes I)T`$ and let $`\rho`$ be the density of this $`V`$. In (5) use $`K=H^{-1/2} X H^{-1/2}`$. It follows that (1) holds with the possibly singular matrix

```math
 C_H=H^{-1/2}\sqrt\rho\,H^{-1/2}.
```

Adding any positive multiple of the identity makes it positive definite and preserves (1), as $`\operatorname{tr}((X^{1/2} C X^{1/2})^2)`$ is nondecreasing in $`C\succeq0`$ for $`X\succeq0`$. Now Cauchy–Schwarz gives

```math
 \Psi_T(S)^2\le \operatorname{tr}(S C_H)^2
 \le \operatorname{tr}(\rho)\operatorname{tr}(S H^{-1} S H^{-1})
 =q_T(H)\operatorname{tr}(S H^{-1} S H^{-1}) .
```

Conversely take $`C\in\mathcal A_T`$. For $`S\succ0`$ choose $`H\succ0`$ with $`H C H=S`$. Then $`q_T(H)\le\operatorname{tr}(SC)`$ and $`\operatorname{tr}(S H^{-1} S H^{-1})=\operatorname{tr}(SC)`$, proving the other direction of (3). The same argument for $`S+\epsilon I`$ bounds the infimum on the right of (3) for $`S`$ by $`\operatorname{tr}((S+\epsilon I)C)^2`$, by monotonicity at each fixed $`H`$. Let $`\epsilon`$ decrease to zero.

The first bound of (4) follows by taking $`H=I`$ in $`C_H`$. For the second take $`H=S+\epsilon I`$ in (3) and pass to the limit. The variational formula gives pair comparisons, leaving the estimate of the logarithmic integral of a general cubic at this exposure unresolved.
