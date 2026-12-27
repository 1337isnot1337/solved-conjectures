# Maximum weighted area and all equality cases

For $P\in\mathbb C[X]$, let

```math
L(P)=\{z\in\mathbb C\mid |P(z)|\le 1\},
\qquad
W(P)=\int_{L(P)} |P(z)|\,dA(z),
```

where $dA$ is planar Lebesgue measure. The weight of $P$ is integrable if $z\mapsto |P(z)|$ is integrable on $L(P)$ with respect to $dA$.

Fix any integer $n\ge 2$. For each real $t$, set $Q_t(X)=X^n+t$. There exists a real number $a$ with $0<a<1$ satisfying all the following assertions.

The polynomial $Q_a$ is monic of degree $n$, its lemniscate $L(Q_a)$ is nonempty and connected, and its weight is integrable. For every real $t\ge 0$ with $t\ne a$,

```math
W(Q_t)\lt W(Q_a).
```

For every monic polynomial $P\in\mathbb C[X]$ of degree exactly $n$, with no assumption on the connectedness of $L(P)$, the weight of $P$ is integrable and

```math
W(P)\le W(Q_a).
```

If equality holds, then $L(P)$ is nonempty and connected. For every such monic polynomial of degree $n$, equality is characterized by

```math
W(P)=W(Q_a)
\quad\Longleftrightarrow\quad
\exists\, c,b\in\mathbb C\quad
\bigl(|b|=a\ \text{ and }\ P(X)=(X-c)^n+b\bigr).
```
