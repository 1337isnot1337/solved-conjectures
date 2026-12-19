# Lifted congruences for the isolated-pair equality branch

Erdős #313 | Erdős dot 1 | 2026-12-05 UTC | Partial, not a resolution

Continue [the split squareclass note](four-prime-scaling-entry-equality-lifts.md), which lifted the mixed branch and treated the isolated branch only modulo $p$. Here $p$ is an odd prime dividing $m$ in the reduced scaling ratio $m/n$, $P=m+n$, $J=mn$, $G=Jdg$, and $v_p(G)=v_p(J)=2h>0$. Assume the isolated-pair branch: both algebraic roots have valuation $3h$, $v_p(a)=h$ for the slope $a$, and $v_p(V_0)>3h$ for the actual seed value. These are the conditions of the positive-valuation branch at $p=3$ in the earlier notes. Write $J_0=J/p^{2h}$, $a_0=a/p^h$, $D=t(t+d)$, and $H=2t+d$. Then
```math
dg+D\equiv \frac{daH}{2}\pmod{p^{2h}},\qquad
4J_0+n^2 d^3g a_0^2\equiv0\pmod{p^{2h}}.
```
In particular the isolated-pair split condition now pins a square root of $-G/p^{2h}$ modulo $p^{2h}$, up to sign, namely $n d^2 g a_0/2$.

**Trace and norm to one higher relative order.** With $U=P^2J^2d$, the equation is $F(V)^2=-U^2G^3$, where $F(X)=X^3-CX^2+E X$, $C=(P+n)G$ and $E=PnG^2$. The two roots have valuation $3h$ and opposite leading units by their opposite values of $F$. Thus the trace $L$ has valuation greater than $3h$ and the norm $N$ has valuation $6h$. Since $p$ is odd and $p\mid m$, $P+n$ is a unit. The exact trace-zero identity
```math
E L=-2CN+3LN+CL^2-L^3
```
first gives $v_p(L)=4h$ by comparing its strictly lowest right-hand term, and then
```math
EL\equiv-2CN\pmod{p^{10h}}.
```
The exact norm identity is
```math
N\bigl[N-PGL+(PG)^2\bigr]\bigl[N-nGL+(nG)^2\bigr]=U^2G^3.
```
Each bracket only differs from its final square term by relative valuation at least $2h$. Therefore $N$ agrees with $U^2/(P^2n^2G)$ to relative precision $p^{2h}$. In the following normalization this gives
```math
L_1=L/(PJ),\quad v_p(L_1)=2h,\qquad
N_1=N/(P^2J^2)\equiv \frac{J^2d^2}{n^2G}\pmod{p^{4h}}.
```

**Seed comparison.** Put $Z=V_0/(PJ)$ and $I=da^2/g$. Then $v_p(Z)>h$ and $v_p(I)=2h$. The exact affine identity becomes
```math
2Z=L_1(1-I)+dg I+daH.
```
It gives $Z\equiv Q=daH/2\bmod p^{2h}$. Also $Z=dg+D+(m/n)(D-dr)$ by the seed identities. Since $v_p(m)=2h$, we obtain the first congruence.

The norm expression for $K=dB$ reads
```math
K=\frac{g(1-I)}{d^2a^2}(Z^2-L_1 Z+N_1).
```
Complete the square by the affine identity:
```math
Z^2-L_1 Z=\frac{[daH+I(dg-L_1)]^2-L_1^2}{4}.
```
After dividing by $d^2a^2$, the $L_1^2$ term has valuation $2h$, and $I(dg-L_1)/(da)\equiv da\bmod p^{2h}$. Along with the formula for $N_1$ and $1-I\equiv1$, this gives
```math
K\equiv \frac{g(H+da)^2}{4}+\frac{J}{n^2d a^2}\pmod{p^{2h}}.
```
From $dq\equiv D\bmod p^{2h}$, the actual seed also gives $K\equiv-D^2/d\bmod p^{2h}$. Multiplying by $d$ and inserting $dg\equiv-D+Q$, with $Q^2\equiv0$, yields
```math
\frac{J}{n^2a^2}\equiv -D^2+D\frac{H^2}{4}-Q\left(\frac{H^2}{4}-D\right)
 =\frac{d^2(D-Q)}4
 \equiv-\frac{d^3g}{4}\pmod{p^{2h}}.
```
Here $H^2-4D=d^2$. Dividing $J$ and $a^2$ by their common power of $p$ proves the second congruence.

**Exact algebra check.** At $p=3,5,7,11$ and $h=1,2,3$, evaluated 2,304 deterministic unit tuples with $p\mid H$ and $dg+D=daH/2$ modulo $p^{2h}$. In every tuple the condition from the displayed approximation to $K$ agreed with the final congruence; 1,536 satisfied both. This only checks the modular simplification, not existence of either root configuration.

Neither even equality branch at 3 has been excluded. The new congruences are necessary constraints, not an infinitude result.
