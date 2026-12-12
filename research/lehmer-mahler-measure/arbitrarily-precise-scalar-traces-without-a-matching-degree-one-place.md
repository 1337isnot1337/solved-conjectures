# Arbitrarily precise scalar traces without a matching degree-one place

Fix the prime $17$ and the primitive ninth-root trace polynomial $\Psi(T)=T^3-3T+1$. For every $e\ge1$ there is a monic irreducible noncyclotomic reciprocal polynomial $H$ with trace polynomial $R$ such that

```math
\mathbb Z_{17}[T]/(R,\Psi)\simeq\mathbb Z/17^e\mathbb Z,
\qquad R\text{ has no root in }\mathbb Q_{17}.
```

Here $H(X)=X^{\deg R}R(X+X^{-1})$ is a factor of a reciprocal quadrinomial with coprime exponents. For even $e$, every place of the trace field above $17$ has residue degree at least two. For odd $e$, the scalar class comes from a ramified quadratic place. This distinguishes evaluation modulo an integer from realizing the same trace in the local field. See the [primitive-section and Smith-invariant calculations](smith-invariants-and-primitive-sections-of-reciprocal-quadrinomials.md).

## A quartic example

Take $H=X^4+241X^3+241X+1$ with $R=T^2+241T-2$. The discriminant $17^2\cdot201$ has nonsquare unit part modulo $17$. Thus $R$ is an irreducible quadratic and its local field at $17$ is unramified quadratic. One real root belongs to $(0,1)$, so $T^2-4$ is negative at a real embedding and cannot be a square in the trace field. This proves that $H$ is irreducible. The other trace root is below $-2$, which excludes roots of unity.

The roots of $\Psi$ modulo $17$ are $7,13,14$, all simple. Only the first is a root of $R$ modulo $17$. Both polynomials vanish at $75$ modulo $17^2$, and $|\mathrm{Res}(R,\Psi)|=17^2\cdot73\cdot647$. Splitting $\Psi$ over $\mathbb Z_{17}$ gives the displayed scalar quotient with $e=2$.

## A construction for every precision

Let $t_0\in\mathbb Z_{17}$ be the root of $\Psi$ reducing to $7$. Its reciprocal lift $z_0$ has order nine. The residue of $t_0^2-4$ is $11$, a nonsquare, so $z_0$ lies in the unramified quadratic extension. Set $c=1$ for odd $e$ and $c=3$ for even $e$. Choose an integer $B>1$ and a positive multiple $N$ of $144$ satisfying

```math
t_0^2+Bt_0-2\equiv c17^e\pmod {17^{e+1}},
\qquad (t_0-B)N+2t_0+B\equiv0\pmod {17^e}.
```

The coefficient of $B$ in the first congruence is a unit. It gives $B\equiv3\pmod {17}$, making the coefficient of $N$ in the second congruence a unit as well. The solution has $17\mid N$. Define

```math
F=X^{2N+4}+BX^{2N+1}+BX^3+1,
\qquad Q_N(T)=C_{N+2}(T)+BC_{N-1}(T),
\qquad C_k(z+z^{-1})=z^k+z^{-k}.
```

The exponents of $F$ have gcd one, and $F=X^{N+2}Q_N(X+X^{-1})$. Every $t\in\mathbb F_{17}$ lifts to $z+z^{-1}$ for $z$ of order dividing $16$ or $18$. Hence $Q_N(t)=(t-7)^2$ at every such $t$. At $t_0$, the value $Q_N(t_0)$ equals $t_0^2+Bt_0-2$. Differentiating the trace identity and using $z_0^N=1$ gives $Q_N'(t_0)=(N+2)t_0-B(N-1)$. In the residue field, $z^N-1$ has a zero of order at least $17$ at the reduction of $z_0$, since $9\cdot17\mid N$. As $z\mapsto z+z^{-1}$ is étale there, the coefficient of $(T-t_0)^2$ in $Q_N$ is $1$ modulo $17$.

By Hensel factorization the residue class $7$ supports a single monic quadratic factor over $\mathbb Z_{17}$, counting multiplicities. For each of its roots $\theta$ the normalized valuation satisfies $v_{17}(\theta-t_0)=e/2$. Indeed, in the expansion at $t_0$ the constant term has valuation $e$, the linear coefficient has valuation at least $e$, and the quadratic coefficient is a unit. The two least terms must cancel. For odd $e$ this proves quadratic ramification. For $e=2j$ the reduction of $(\theta-t_0)/17^j$ squares to $-3$, a nonsquare in $\mathbb F_{17}$. The local quadratic factor is therefore irreducible and unramified in this case.

Let $R$ be the irreducible rational factor of $Q_N$ containing this local factor. It occurs once. Every $17$-adic rational root of $R$ would reduce to $7$ and would belong to the irreducible local quadratic. More generally any place of residue degree one would send $\theta$ to the same residue class, so even $e$ excludes all such places. All other rational factors of $Q_N$ are units at $t_0$, giving $v_{17}(R(t_0))=e$. At the other two roots of $\Psi$ the value of $R$ is a unit. This proves the scalar quotient formula.

## The reciprocal lift is irreducible and nontorsion

Write $\alpha+\alpha^{-1}=\theta$. For odd $e$ the distinguished trace place has residue field $\mathbb F_{17}$. The reciprocal quadratic has nonsquare residue discriminant $11$ there and stays irreducible over the trace field.

For even $e$ the distinguished completion is unramified quadratic. Both reciprocal roots belong to this completion by Hensel's lemma and each generates it over $\mathbb Q_{17}$ because it contains the trace. Suppose the global reciprocal lift of $R$ splits. The two distinct monic unit factors are reciprocal to each other and have no unit-circle root, since complex conjugation of any such root supplies its inverse in the same factor. On $|X|=1$ one has $|X^3+B|=|BX^3+1|>0$. By Rouché's theorem, $X^{2N+1}(X^3+B)+s(BX^3+1)$ has exactly three exterior roots for $0\le s<1$. At $s=1$ at most three exterior roots remain. Reciprocity bounds the total off-circle roots of $F$ by six, counting multiplicity. Each of the two global factors must therefore have degree at most three.

The distinguished completion supplies a quadratic local factor, so a global factor has degree at least two. In degree two its constant term must be $-1$, since a monic unit quadratic with constant term $1$ is reciprocal. This contradicts the residue norm of the primitive ninth root, which equals its eighteenth power, hence $1$. In degree three the remaining local factor would be linear. Its root would reduce to an element of $\mathbb F_{17}^\times$ of trace $7$, impossible since $X^2-7X+1$ has nonsquare discriminant. This proves irreducibility also for even $e$.

Finally, if $\alpha$ were torsion, its order would be $9\cdot17^k$ by reduction at the distinguished place. A primitive seventeenth root generates a local extension of ramification index $16$ whereas the constructed field has ramification index at most two there. Thus $k=0$, forcing $\theta=t_0$ by the simple-root lifting for $\Psi$, in contradiction with $Q_N(t_0)\ne0$. The [exact verifier](verify_scalar_precision_without_local_embedding.py) checks the quartic example, the two local jets in the construction, and the local obstructions at the first twelve precisions.
