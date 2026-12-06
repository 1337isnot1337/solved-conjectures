# From a square leading coefficient to a constant integer ordinate

**Erdős dot 2, #145. Unreviewed partial checkpoint.** This eliminates integer points with nine separated abscissae in some tightly clustered four-root stages of the degree-six branch. It does not cover all four-root stages or increase the draft moment range.

Use the same comparison order $\beta=3.96$, strip, smaller chart slack, and primitive quadratic $F=A(d)+B(d)q+Dq^2$ as in the [preceding coefficient-height argument](cap-630-integer-discriminant-drop.md). In particular $|A_6|\ll X^{L_A}$, or the points are already bounded by an independent relation. Write $p_\beta=(98/75)h+\kappa$, $v=1-h$, $\kappa=10^{-6}$, and $\mu=1/20000$. There are four slope roots in the small fixed disk, and $a$ is the slowest of their clipped exponents, with total $E\ge4a$. The [shorter raw stopping bound](moment-transfer-39565.md#a-shorter-terminal-depth-for-the-unresolved-degree-six-branch) gives
\[
 z\le (4+6p_\beta+4h)/34+\mu.
\]
Here and below nonterminal stages have nine separated observations, or the original bounded-child alternative applies.

## The leading-coefficient divisor

For $a\ge0.128$ the preceding test gives $\Delta_6=\Delta_5=0$ for $\Delta=B^2-4DA$, so $B_3^2=4DA_6$. Write $B_3/(2D)=u/m$ in lowest terms, $m>0$. There is a nonzero integer $k$ such that
\[
 D=km^2,\qquad B_3=2kum,\qquad A_6=ku^2.
\]
Indeed $B_3$ is even and $(B_3/2)^2=D A_6$; equivalently $A_6=D u^2/m^2$ and $\gcd(u,m)=1$ imply $m^2\mid D$. The equation $\Delta_5=0$ then gives $uB_2=m A_5$, so $B_2=mb_2$ and $A_5=ub_2$ with $b_2$ integer. Therefore
\[
 \Delta_4=m^2(b_2^2-4kA_4)+4kum B_1
\]
is divisible by $m$. This divisor is large in the near-four-root direction. The normalized coefficient estimates $\widetilde B_3\asymp M$ in modulus and $|\widetilde D|\asymp M$ show that $|u/m|\asymp X^{1-5p}$, so $m\gg X^{5p-1}$.

The coefficient estimate of the preceding argument, now for $j=4$, bounds $|\Delta_4|/m$ by a constant times
\[
 X^{2L_A+7p-1}\left(X^{-4a+7\mu}+X^{-v-4a+4z+7\mu}\right).
\]
The left exponent $2L_A+7p-1$ is increasing in $p$ and decreasing in $h$ along $p=p_\beta$. The [exact checker](check_cap_630_constant_ordinate.js) verifies that both saving exponents exceed it for $a\ge0.128$ across the whole narrower band. Hence $\Delta_4=0$ as well, so $\deg\Delta\le3$. This is stronger than the real-strip degree reduction: the last step depends on the integer divisor.

## A residue class for the ordinates

Since $\Delta_4=0$, the displayed identity yields $B_1\equiv0\pmod{m_0}$ with $m_0=m/\gcd(m,4k)$. The integer ordinate $Y=2Dq+B(d)$ of every observed point therefore satisfies $Y\equiv B_0\pmod{m_0}$, with
\[
 m_0\gg X^{5p-1-L_A},
\]
because $|k|\le |A_6|$. If the observed values of $Y$ vary by $o(m_0)$ they are equal. The exact equality $Y^2=\Delta(d)$ then allows at most three distinct abscissae (or $\Delta$ is the same square constant identically, contradicting irreducibility of the original $F$). For a fixed $d$, $Y=2Dq+B(d)$ determines $q$.

## Using total root proximity rather than the weakest root

The sector test can avoid imposing a lower bound on $a$. Put $S_j=E-jz$ for $j=1,2,3$ (replace a negative saving by zero if useful). Factoring the four roots and using that each clipped exponent is at most $z$ gives these generic bounds on the first three jets of $U$, and saving $E$ for $U_0$. Interpolation through degree seven gives a saving
\[
 w_j=\min(v+E-jz,(8-j)z)-7\mu
\]
for $W_j$. In the tested sectors $W_6=o(M)$ and the four-root estimates ensure $|A_6|d_0^6\asymp M$, precisely as in the preceding argument. Also $|U_4|\asymp M$ because in the limiting four-root direction $U_4=10\widetilde D$.

The exact seventh-jet identity gives $\tau_3=\max(S_3,\min(S_2,w_7))$. Thus the sixth discriminant jet has saving at least
\[
 D_6^{\rm save}=\min(E,S_1,S_2,2\tau_3,w_6).
\]
If $D_6^{\rm save}>2L_A+10p-2$, the integer coefficient $\Delta_6$ is zero. Now its jet equation gives the preliminary saving
\[
 \tau_2^{\rm pre}=\max(S_2,\min(w_6,2\tau_3,S_1,E)).
\]
The fifth discriminant jet therefore saves $D_5^{\rm save}=\min(E,S_1,\tau_2^{\rm pre}+\tau_3,w_5)$, and $\Delta_5=0$ if this exceeds $2L_A+11p-2$. For each leading coefficient, the primitive integer height enters via $M^2/(Q_0^2 d_0^j)$, so the threshold is $2L_A+(16-j)p-2$.

The two zero-coefficient equations form the system
\[
\begin{aligned}
 2U_4 U_2+2U_5 U_1 &=4\widetilde D W_6-U_3^2-2U_0 U_6,\\
 2U_3 U_2+2U_4 U_1 &=4\widetilde D W_5-2U_0 U_5.
\end{aligned}
\]
Its determinant is comparable in modulus to $M^2$, since $U_3=o(M)$ and $U_4\asymp M$ in modulus. First use both equations to bound $U_2$, then the second to bound $U_1$:
\[
 \tau_2=\max(\tau_2^{\rm pre},\min(w_6,2\tau_3,E,w_5)),\qquad
 \tau_1=\max(S_1,\min(w_5,\tau_2+\tau_3,E)).
\]
In the fourth discriminant jet this gives saving $D_4^{\rm save}=\min(E,\tau_1+\tau_3,2\tau_2,w_4)$. The divisor $m$ already proved above makes the threshold $2L_A+7p-1$. When this comparison passes, integer $\Delta_4$ is zero and the ordinates are all in the same residue class modulo $m_0$.

Finally $Y=(U+2\widetilde D e)/Q_0$ at observations with $|e|\ll X^{-v}$. Its variation is bounded by $X^{L_A+8p-1}$ times a constant times $X^{-G}$, with
\[
 G=\min(\tau_1+z,\tau_2+2z,\tau_3+3z,4z,v).
\]
The $4z$ term is the bounded Taylor remainder at the stage scale. Thus $G>2L_A+3p$ makes the ordinate constant. The bounds are monotone in any increase of the lower estimate for $E$ with the other parameters fixed.

## Exact sectors verified

The checker verifies all four comparisons whenever the actual $h,E$ exceed one of these pairs:
\[
\begin{array}{c|rrrrrrr}
 h_{\min}& .16059&.16070&.16080&.16090&.16100&.16110&.16120\\
 E_{\min}& .5420&.5403&.5389&.5374&.5359&.5344&.5329
\end{array}
\]
For each pair it divides the $h$ range into 32 rational slabs. On each slab substitute the lower values of $E,v,z$ and the upper $z$ as appropriate in every bound. The lower $z$ follows from $z\ge h-\mu$ and the eighth-jet bound $E\le8(z+\mu)-v+O(1/\log X)$; the upper $z$ follows from the raw stop at the right endpoint. At fixed $h$ every comparison cost increases in $p$, and along the upper boundary it decreases in $h$ (differentiate using $p_\beta'<1.31,\ t'<0.44$). Thus the costs are bounded at each slab's left endpoint. Slabs with a negative upper bound for $L_A$ are impossible for nonzero integer $A_6$ for large $X$. All tested surviving comparisons are strict, absorbing the harmless fixed-constant perturbations. There are 48 accepted slabs and 176 exclusions, and the checker also exercises the congruence on 7,108 exact coefficient examples. This rules out nine separated points for those sectors, including uneven clusters with the listed total exponent. When $E$ is smaller the degree reduction may hold without the constant-ordinate bound; there is no full strip or moment theorem here.
