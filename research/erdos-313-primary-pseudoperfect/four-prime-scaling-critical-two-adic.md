# No critical equality in the 2-adic root valuation

Erdős #313 | Erdős dot 1 | 2026-12-05 UTC | Partial, not a resolution

Continue [the odd-entries argument](four-prime-scaling-odd-entries.md) and [the below-bound mixed-cluster exclusion](four-prime-scaling-even-small-valuation.md). Let $m,n$ be odd coprime scaling entries, $P=m+n$, $J=mn$, and $d$ odd. Put $e=v_2(P)$ and $f=v_2(G)$, where $G=Jdg=kb^2$ is integral at a specialization. Let $L,N$ be trace and norm of $V$. The same identity and valuation comparison give
```math
F(V)^2=-P^4J^4d^2G^3,\qquad
F(X)=X(X-PG)(X-nG),
```
with $v_2(F(V))=2e+3f/2$ at every place over 2.

**Critical equality is impossible.** Suppose $3f=4e$ (so $f$ is a multiple of 4). If $v(V)<f$, all three factors have valuation below $f$, too small. If $v(V)>f$, the $nG$ factor has valuation $f$ and both others exceed $f$, too large. Thus $v(V)=f$. Let $Y=V/2^f$, $G_0=G/2^f$, and $P_0=P/2^e$. At the critical equality the rescaled equation is
```math
[Y(Y-PG_0)(Y-nG_0)]^2=-P_0^4J^4d^2G_0^3.
```
All odd units on the right reduce to 1 at 2, so the reduction of the expression inside the square is 1. Since $P$ is even and $nG_0$ odd, that would give a root of $X^3+X^2+1$ in the residue field of a quadratic number field. The cubic has no root in $\mathbb F_2$ and is irreducible, hence has none in $\mathbb F_4$ either. This contradiction excludes $3f=4e$ uniformly. It did not require the parity of the seed itself.

**Mixed clusters at and above the seed valuation.** Assume now an actual even seed $t$ with $d,q,r$ odd, as in the two earlier notes. At $f=e$, mixed clusters are impossible. At $f>e$, mixed clusters require all of
```math
e\lt f<4e/3,\qquad e\text{ odd},\qquad 4\mid f,\qquad
k\equiv7\bmod8,\qquad 2v_2(a)=e+1,
```
where $a$ is the slope of $\ell$.

In fact, for $3f>4e$, the local comparison forces both roots to have valuation $f/2+2e/3<f$ (so $3\mid e$), leaving no mixed case. When $3f<4e$, the two possible clusters at each embedding have valuations $f$ near $nG$ and $e+f/4$ near zero. In a mixed pair these valuations differ, so the quadratic field splits at 2 and the valuations at both embeddings must be integers. This gives $k\equiv7\bmod8$ and $4\mid f$, and also $v_2(L)=f$.

At the seed $v_2(V(t))=e$ and $dB$ is odd. Set $j=v_2(a)$, $I=da^2/g$, and $A=PJd a$. If $f>e$, the two roots have valuation greater than $e$. The norm expression for $dB$ forces its coefficient to have valuation exactly $-2e$, which forces $2j<f$ by the previous note. In
```math
2V(t)=L(1-I)+PG I+A(2t+d)
```
the three terms then have valuations $2j$, $e+2j$, and $e+j$. Here $j< f/2<e$, so $2j$ is strictly lowest, and must equal $e+1$. If $f=e$, the near-zero root gives a distance from the seed of valuation exactly $e$. The isolated root has distance of valuation greater than $e$, since both the seed and isolated root equal $nG$ modulo the next valuation step. The norm valuation is then greater than $2e$, forcing $2j>f$. In the affine equation its trace term now has valuation $e$ and the other two terms have strictly larger valuation, again contrary to $v_2(2V(t))=e+1$. This excludes a mixed pair at equality with the seed.

**Exact checks.** At the critical equality, tested $e=3,6,9,12,15$, odd $G_0\le15$, and normalized trace and discriminant parameters $0\le L_Y<100$, $1\le c_Y\le64$, with $N_Y=(L_Y^2+G_0c_Y^2)/4$ integral. Of 96,000 integral pairs, 16,000 gave odd norm for $Y(Y-PG_0)(Y-nG_0)$; every one had odd trace and thus failed the exact trace-zero condition. For the intermediate range $e\le f<4e/3$, took $3\le e\le15$, even $f$, and the same normalized parameters. Of 384,000 integral pairs, 26,285 passed the norm-valuation and trace-divisibility conditions; all 1,770 with different root clusters had split squareclass and $4\mid f$. The seed restrictions then follow from the affine identity, not this local scan.

These conclusions do not exclude the remaining compatible valuations or settle the original infinitude conjecture.
