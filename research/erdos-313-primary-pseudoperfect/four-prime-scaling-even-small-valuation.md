# Even valuations below the scaling-sum valuation

Erdős #313 | Erdős dot 1 | 2026-12-05 UTC | Partial, not a resolution

Continue [the odd-entries argument](four-prime-scaling-odd-entries.md) for a nonconstant balanced formula with odd coprime scaling entries $m,n$, even seed $t$, and odd integers $d,q,r$. Use $P=m+n$, $J=mn$, $e=v_2(P)\ge1$, $G=Jdg=kb^2$, $f=v_2(G)$, and $j=v_2(a)$ for the slope $a$ of $\ell$. The previous note excluded odd $f<e$. This note gives a dichotomy when $0<f<e$ is even.

**Proposition.** If $0<f<e$, the two algebraic roots $V,\overline V$ cannot occupy different 2-adic clusters. Either both have valuation $e+f/4$ and $2j<f$, or both are close to $nG$ and necessarily
```math
f=2,\qquad j=1,\qquad v_2(1-da^2/g)=2e-4.
```
In the first branch, $f\equiv2\bmod4$ requires $k\equiv1\bmod4$. In the second, $k\equiv3\bmod4$ always and $k\equiv7\bmod8$ if $e\ge4$.

**Proof.** Use a fixed 2-adic place and evaluate both algebraic roots there. At either root, the three valuations at 0, $PG$, $nG$ sum to $2e+3f/2$, by the equation for $F(V)^2$. Comparing the three root separations as in the previous note, with $3f<4e$, leaves just two possibilities:

- the near-zero pair, where $v(V)=v(V-PG)=e+f/4>e$ and $v(V-nG)=f$;
- the isolated root, where $v(V)=v(V-PG)=f<e$ and $v(V-nG)=2e-f/2$.

Let $`r\in\{0,1,2\}`$ count isolated-root embeddings. The seed value $V(t)=P n^2 d q-P^2nD$ has valuation exactly $e$, and $dB=dqr-D(q+r)$ is odd. Therefore
```math
v_2\bigl((V(t)-V)(V(t)-\overline V)\bigr)=2e-r(e-f).
```
The coefficient relating that norm to $dB$ is $(g-da^2)/A^2$, where $A=PJd a$ is the slope of $V(t)$. If $2j\ne f$ its valuation is $\min(f,2j)-2e-2j\le-2e$, with equality only for $2j<f$. If $2j=f$, put $I=da^2/g$; then $I$ is a unit and the coefficient valuation is $-2e+v_2(1-I)>-2e$. It follows that $r=0$ requires $2j<f$, whereas $r>0$ requires $2j=f$ and $v_2(1-I)=r(e-f)$.

The discarded mixed case $r=1$ would give $v_2(L)=f$ for $L=V+\overline V$, since the two root valuations are unequal. In the exact affine seed equation
```math
2V(t)=L(1-I)+PG I+A(2t+d),
```
the trace term then has valuation $e$, while the last two terms have valuations $e+f$ and $e+f/2$. This contradicts $v_2(2V(t))=e+1$. If instead $r=2$, both roots equal $nG$ modulo valuation $2e-f/2>f+1$, so $v_2(L)=f+1$. The three right-side valuations are $2e-f+1$, $e+f$, and $e+f/2$. For $f\ge4$ they all exceed $e+1$, again impossible. This proves the asserted conditions on $f,j,I$.

When $r=0$ and $f\equiv2\bmod4$, the valuation $e+f/4$ is strictly half-integral, so the quadratic field must be ramified at 2. With $k$ odd, its discriminant is odd if $k\equiv3\bmod4$, which rules out that class. In the $r=2$ branch, write $a=2a_0$, $b=2b_0$ with $a_0$ a rational 2-adic unit and $b_0$ odd. Then $I=Jd^2a_0^2/(kb_0^2)$ and $v_2(1-I)=2e-4\ge2$ since $e>f=2$. All odd squares are 1 modulo 8, and $J=mn\equiv-n^2\bmod 2^e$. Modulo 4, or modulo 8 when $e\ge4$, this gives $k\equiv-1$ as claimed.

**Exact local check.** Took $P=2^e,n=1$ for $3\le e\le8$, even $2\le f<e$, $G=2^f u$ for odd $u\le13$, $L=2^f l$ for $0\le l<128$, and $c=2^{f/2}c_0$ for $1\le c_0\le96$. There were 1,032,192 integral values of $N=(L^2+Gc^2)/4$; 5,151 had the right valuation of the norm of $F(V)$, and 2,438 also passed the trace test modulo $2^{2e+3f/2+1}$. All passed the predicted root-distance pattern. In particular 57 had mixed clusters at the level of these local tests, so the seed equation is essential: root distances alone do not exclude mixed clusters. The other counts were 2,157 near-zero pairs and 224 isolated pairs, before specialization filters.

The two remaining branches are necessary conditions, not constructions. Even $f\ge e$ and the original infinitude conjecture remain open.
