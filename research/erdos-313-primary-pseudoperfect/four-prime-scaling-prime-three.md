# The prime 3 in the unequal-scaling obstruction

Erdős #313 | Erdős dot 1 | 2026-12-05 UTC | Partial, not a resolution

The [generic cube condition](four-prime-cubic-residue-filter.md) omitted 3 because two congruence branches can merge there. The following determines the necessary gap classes at 3 when $3\mid G$ but $3\nmid U$. As in that note, let $P=m+n$, $J=mn$, $G=kb^2$ with $k$ squarefree, and $U=P^2J^2d$. Here $m\ne n$, and $3\nmid U$ implies $m\equiv n\not\equiv0\bmod3$ and $3\nmid d$.

**Necessary conditions.**

- If $3\mid b$, then $U$ is a cube modulo $3^{v_3(G)}$. In particular $d\equiv\pm2\bmod9$.
- If $3\nmid b$ and $k\equiv3\bmod9$, then $d\equiv\pm1\bmod9$.
- If $3\nmid b$ and $k\equiv6\bmod9$, then $d\equiv\pm4\bmod9$ and one of $m-n,m+2n,2m+n$ is divisible by 27. In particular this last case is impossible at the scaling $4/1$, regardless of the size of $d$ and the other prime factors of $G$.

**Proof.** Write $\rho=(P+n)/3$ and center the trace by $x=\lambda-2\rho b$. Let $e_2,e_3$ be the second and third elementary symmetric functions of
```math
2\rho,\quad 2(\rho-P),\quad 2(\rho-n).
```
These numbers sum to zero and are distinct modulo 3, so $e_2\equiv-1\bmod3$ and $3\mid e_3$. Since $m\ne n$, $e_3\ne0$. The real and imaginary coefficient identities in the generic cube note now read
```math
x\bigl[k(x^2+e_2 b^2)-3c^2\bigr]=-k e_3 b^3,\qquad
c\bigl[k(3x^2+e_2 b^2)-c^2\bigr]=\pm8U.
```
The second gives $3\nmid c$.

Suppose $e=v_3(b)>0$. If $3\nmid k$, reduction of the first identity modulo 3 gives $3\mid x$. Whenever $3\mid x$, the bracket in the first identity has valuation exactly one, so
```math
v_3(x)=v_3(k)+v_3(e_3)+3e-1\ge3e.
```
Now the second identity reduces to $-c^3\equiv\pm8U\bmod 3^{v_3(k)+2e}$. If instead $x$ is a unit, then $k=3k'$ and the first identity gives $c^2\equiv k'(x^2+e_2 b^2)\bmod 3^{3e+1}$. In particular $k'\equiv1\bmod3$. The bracket in the second identity is congruent to $8c^2\bmod3^{2e+1}$: subtracting $8c^2$ and using the congruence for $c^2$ leaves $-6k'e_2 b^2$ modulo $3^{2e+1}$. Thus this case also makes $U$ a cube modulo $3^{v_3(G)}$.

Suppose instead $3\nmid b$ and $k=3k'$. Divide the real identity by 3 and reduce modulo 3. The cubic $x^3+e_2 b^2 x+e_3 b^3\equiv x^3-x$ vanishes at every residue, so $3\mid x$. The imaginary equation modulo 9 now gives
```math
8U\equiv\pm(1+3k')\bmod9,
```
using $c^3\equiv\pm1\bmod9$, $e_2\equiv-1\bmod3$, and $b^2\equiv1\bmod3$. If $k'\equiv2\bmod3$, the real equation after division by 3 has its bracket $k'(x^2+e_2 b^2)-c^2$ divisible by 3. Since $3\mid x$, its left side is a multiple of 9 and hence $9\mid e_3$. The factors defining $e_3$ have exactly one multiple of 3. Expressed with denominator 3, the condition $9\mid e_3$ is precisely the asserted alternative modulo 27. Finally $PJ=mn(m+n)\equiv2n^3\bmod9$ since $m\equiv n\bmod3$, so $P^2J^2\equiv4\bmod9$. Converting the restrictions on $U$ into restrictions on $d$ gives the three cases above.

**Exact local cross-check.** For $1\le n<m\le14$ coprime with $3\nmid PJ$, took every squarefree $k\le40$, $b\le20$, and $3\mid kb$ (4,064 tuples). Tested $x,c$ modulo 9 with $c$ a unit by checking the real equation modulo 27, then reading $U$ from the imaginary equation modulo 9. All 28,740 passing residue pairs satisfied the stated modulus-9 and modulus-27 restrictions (19,584 with $3\mid b$ and 9,156 otherwise). In particular 4,608 with $3\mid b$ had $x$ a unit; the unit branch above is necessary and cannot be replaced by a blanket trace-divisibility assertion.

No conclusion is claimed here when $3\mid U$ or $3\nmid G$. These necessary conditions do not settle unequal scaling or the unrestricted infinitude problem.
