# No small positive valuation at a prime of a scaling entry

Erdős #313 | Erdős dot 1 | 2026-12-05 UTC | Partial, not a resolution

The [odd scaling-sum result](four-prime-scaling-odd-prime-small-valuation.md) left a near-zero pair when $0<v_p(G)<v_p(m+n)$. At primes dividing one scaling entry instead, recentering at the nearby pair rules out the entire smaller-valuation range. This time the prime can be 2 or odd.

**Proposition.** In the nonconstant balanced formulas at a positive integer seed $t$ coprime to the positive integer gap $d$ with integer $q,r,s$, if $p\mid mn$, then either $v_p(G)=0$ or $v_p(G)\ge v_p(mn)$. Here $u=m/n$ is reduced, $P=m+n$, $J=mn$, and $G=Jdg$.

By exchanging $q,r$ and replacing $m/n$ by $n/m$, assume $p\mid m$. Suppose $e=v_p(m)=v_p(J)>f=v_p(G)>0$. Then $P,n$ are units, and $p\nmid d$ because otherwise $D=t(t+d)$ is a unit and the seed equation $G=d(n^2q+m^2r)-P^2D$ contradicts $p\mid G$. That equation gives $dq\equiv D\bmod p$. If $p\mid D$, then $p\mid q$ and $p\mid K=dqr-D(q+r)$, contradicting $Ks=Dqr+1$. Hence $D,q,K$ are units, the last because $K\equiv-Dq\bmod p$.

**Recenter at the close pair.** Write $X=V-nG$ at a root and $X_0=V(t)-nG$ at the seed. Direct subtraction in the seed identities gives
```math
X_0=dJ(nq-mr),\qquad v_p(X_0)=e.
```
Put $A=PJd a$ with $a$ the slope of $\ell$, $j=v_p(a)$, $I=da^2/g$, and $L_X=X+\overline X$. Subtracting $2nG$ in [the affine seed identity](four-prime-scaling-two-adic.md) yields
```math
2X_0=L_X(1-I)+(m-n)G I+A(2t+d).
```
Factoring $B$ through its two roots also gives
```math
K=\frac{g(1-I)}{A^2}(X_0-X)(X_0-\overline X).
```

The centers for $X$ are $0,mG,-nG$. The first two are separated by valuation $e+f$ and the third by valuation $f$. The valuation sum in the three factors of $F(V)$ is $2e+3f/2$. Exactly as in the earlier comparison for $3f<4e$, either $v(X)=e+f/4>e$ near the close pair, or $v(X)=f<e$ near the isolated center. For clarity, if $v(X)<f$ then all three valuations are too small. If $v(X)>f$, the isolated factor has valuation $f$, and the other two must be equal since their total is $2e+f/2<2(e+f)$. If $v(X)=f$, the first two have valuation $f$, leaving the increased distance valuation $2e-f/2$ at the isolated center.

Let $r$ be the number of isolated embeddings among the two conjugates at one place. The norm at the seed has valuation $2e-r(e-f)$. Since $v_p(g)=f-e$ and $K$ is a unit, the coefficient $g(1-I)/A^2$ must have valuation $-2e+r(e-f)$. If $v_p(I)<0$, its valuation is $-2e$; if $v_p(I)>0$, it is strictly less than $-2e$; and if $v_p(I)=0$, it is $-2e+v_p(1-I)$. These leave only the following two options.

- **$`I`$ is a unit.** Then $j=(f-e)/2$ and $v_p(1-I)=r(e-f)$. The trace term in the shifted affine equation has valuation at least $e$: for $r=0$ both roots already have valuation $>e$, while for $r>0$ the trace has valuation at least $f$. The slope term has valuation at least $(e+f)/2>f$. But $(m-n)G I$ has valuation exactly $f$, so is the unique least term, impossible because $v_p(2X_0)\ge e$.
- **$`v_p(I)<0`$.** Then $r=0$, $j<(f-e)/2<0$, and $v_p(1-I)=e+2j-f$. The middle term has valuation $e+2j<e$. The trace term has valuation at least $2e+2j-3f/4>e+2j$, and the slope term has valuation at least $e+j>e+2j$. This is again a unique least term of valuation below $e$, impossible.

This excludes $0<f<e$ at every prime dividing a scaling entry.

**Exact checks.** With $m=p^e,n=1$ for $p=2,3,5,7$ and $2\le e\le5$, took $1\le d\le12$ coprime to $p$, $1\le t,q\le24$, and $1\le r\le12$. The candidate low valuation arose 216,588 times before requiring $K$ to be a unit; all 84,624 that passed this requirement had $D,q$ units and $v_p(X_0)=e$. Separately checked the strict minimum inequalities on 27,210 possible valuation profiles with $2\le e\le40$, $1\le f<e$, and $-40\le j\le0$. Neither computation substitutes for the uniform proof.

The range $f\ge e$ at a scaling-entry prime and the unrestricted infinitude conjecture remain open.
