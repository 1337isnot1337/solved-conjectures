# Odd valuation of the balanced parameter for odd scaling entries

Erdős #313 | Erdős dot 1 | 2026-12-05 UTC | Partial, not a resolution

Continue [the seed-sensitive 2-adic argument](four-prime-scaling-two-adic.md), but now both scale entries $m,n$ are odd. The seed $t$ is even, the gap $d$ is odd, and $q,r$ at the seed are odd integers. Set $P=m+n$, $J=mn$, $e=v_2(P)\ge1$, and $f=v_2(G)\ge1$ for $G=Jdg$. The parity of $G$ follows from $G=d(n^2q+m^2r)-P^2D$ with $D=t(t+d)$.

**Proposition.** If $f$ is odd, then $f\ge e$. More precisely:

- If $3f>4e$, then $3\mid e$ and $v_2(c)=2e/3+1$.
- If $3f<4e$, then $v_2(c)=2e-f+1$. In the boundary case $f=e$ the slope $a$ of $\ell$ satisfies $v_2(a)=e$, and the specialized integers obey $v_2(nq-mr)\ge(3e+1)/2$.

Here $4N-L^2=G c^2$ as in the prior notes. The equality $3f=4e$ is impossible for odd $f$. In particular whenever $m+n$ is 4 modulo 8, **$`G`$ cannot have odd valuation at 2**.

**Proof.** Work with valuations above 2 normalized by $v(2)=1$. The algebraic degree is two, so valuations lie in half-integers. The roots of $F(X)=X(X-PG)(X-nG)$ are 0, $PG$ of valuation $f+e$, and $nG$ of valuation $f$. By the exact root identity, the three distances at $V$ have valuation sum $2e+3f/2$.

If $v(V)<f$, all three valuations are equal and $v(V)=f/2+2e/3$, requiring $3f>4e$ and $3\mid e$. If $v(V)>f$, then $v(V-nG)=f$. The other two distances have total valuation $2e+f/2<2(e+f)$ and hence equal valuation $e+f/4$ (their centers differ by $PG$). That is not a half-integer for odd $f$, so this case cannot occur. Finally if $v(V)=f$, the first two distances have valuation $f$ and $v(V-nG)=2e-f/2\ge f$. Here the inequality is strict because $3f\ne4e$. Thus the first case holds at both roots for $3f>4e$, and the last case at both for $3f<4e$.

The imaginary part in $V=(L+c\sqrt{-G})/2$ has valuation $v_2(c)+f/2-1$, a strict half-integer, while the rational parts of $V$ and $V-nG$ have integer valuations or are zero. Whenever $v(V)$ or $v(V-nG)$ is a strict half-integer, it must equal that imaginary valuation. The two formulas for $v_2(c)$ follow.

For the seed comparison, let $A=PJd a$ be the slope of $V(t)$ and $\beta=g/d-a^2$ the leading coefficient of $B$. Put $j=v_2(a)$; because $f$ is odd there is no equality $2j=f$. The coefficient of the norm expression for $dB$ has valuation
```math
v_2(d\beta/A^2)=\min(f,2j)-2e-2j\le-2e.
```
At the seed, $dB=dqr-D(q+r)$ is odd and $v_2(V(t))=e$, since $V(t)=P n^2 d q-P^2nD$. Thus the product $(V(t)-V)(V(t)-\overline V)$ must have valuation at least $2e$. If $f<e$, we are in the simple-root case with $v(V)=v(\overline V)=f<e$, making that product's valuation $2f<2e$, impossible.

If $f=e$ (odd), both algebraic roots are at valuation $3e/2$ from $nG$. At the seed $V(t)-nG=dJ(nq-mr)$, so this rational difference has integer valuation $z\ge e+1$ or is zero. Each of the two seed-to-root differences has valuation $\min(z,3e/2)>e$. Since the norm valuation is greater than $2e$, we need $2j>f$ and $2\min(z,3e/2)=e+2j$ by the coefficient identity. The right side is odd. Therefore $z>3e/2$ and $j=e$, proving the sharper boundary conditions.

**Exact local check.** For odd coprime $1\le n<m\le15$, odd $f\le9$, $G=2^f k$ with odd $1\le k\le15$, $0\le L<64$ and $1\le c\le32$, formed $N=(L^2+Gc^2)/4$. Among 884,736 integral norms we retained 3,080 with $`v_2(\mathop{\mathrm{Norm}}(F(V)))=4e+3f`$. All 144 high-$`f`$ survivors and 2,936 low-$`f`$ survivors had the root-distance valuations in the proof. This test only checks the local root-distance argument, not the seed and slope identities.

Even $f$ is not covered, and the exclusions are not a solution to the infinitude problem.
