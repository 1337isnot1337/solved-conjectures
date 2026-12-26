# Polynomial lemniscates and weighted area

Let $P\in\mathbb C[X]$. Its **lemniscate** is the closed sublevel set

```math
L(P)=\{z\in\mathbb C\mid |P(z)|\le 1\}.
```

For $`n\in\{0,1,2,\ldots\}`$, the polynomial $P$ is **admissible in degree $n$** if and only if it is monic, has degree exactly $n$, and $L(P)$ is nonempty and connected in the usual topology of $\mathbb C$.

Write $dA$ for planar Lebesgue measure on $\mathbb C$. The polynomial $P$ **has integrable weight** if the function $z\mapsto |P(z)|$ is integrable on $L(P)$ with respect to $dA$. This condition is separate from admissibility.

The **weighted area** of $P$ is the real number

```math
W(P)=\int_{L(P)} |P(z)|\,dA(z).
```

The integral is defined to be zero if the weight is not integrable on $L(P)$.

For each nonnegative integer $n$, the **set of weighted areas** is

```math
S_n=\{W(P)\mid P\in\mathbb C[X]\text{ is admissible in degree }n\}\subseteq\mathbb R.
```

Every admissible polynomial contributes its value to $S_n$, with no additional integrability requirement.
