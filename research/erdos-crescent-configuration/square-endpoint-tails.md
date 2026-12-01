# Diagonal rank capacity rigidifies the endpoint tails of square profiles

**Erdős #217, issue #1188. Partial obstruction.** In the square-cloud model of [diagonal transport](square-diagonal-transport.md), suppose both diagonal pairs are two-sided degree-one capped and their tight projected limits have compact, absolutely continuous, nontrivial laws. If the densities have power-law asymptotics at their two support endpoints, then the spans must agree and all four endpoint densities must tend to the same finite positive constant. In particular triangular, beta-type endpoint-decaying, and endpoint-singular power profiles fail. This does not exclude densities with matching flat endpoints.

## The extreme-tail test

Let \(\sigma_i\) be the common translated projected law in diagonal pair \(i\), with support endpoints \(0,W_i\) after translating. Write \(f_i\) for its density. Assume for \(x\downarrow0\)
~~~math
 f_i(x)\sim A_i x^{a_i},\qquad
 f_i(W_i-x)\sim B_i x^{b_i},\qquad
 A_i,B_i>0,\quad a_i,b_i>-1 .
~~~
The asymptotics can be in the essential, rather than pointwise, sense. They are only assumptions near the ends of the support.

Set \(W=\max_i W_i\). For \(S_\epsilon=[-W,-W+\epsilon]\cup[W-\epsilon,W]\), let \(T_i(\epsilon)=\nu_i(S_\epsilon)\) be the signed difference tail from two independent samples. Let \(M_i(\epsilon)=\sup_{d\in S_\epsilon}C_i(d)\), where \(C_i(d)\) is the overlap of \(\sigma_i\) and its translate by \(d\). The rank-prefix bound gives the necessary condition
~~~math
 T_1(\epsilon)+T_2(\epsilon)\le \tfrac12(M_1(\epsilon)+M_2(\epsilon))^2 .
~~~
If \(W_i<W\), both terms for that pair vanish for small \(\epsilon\). Otherwise, with \(A,B,a,b\) for that pair, the tail and the overlap at shift \(W-s\) are computed from opposite endpoints:
~~~math
 T_i(\epsilon)=2\int_{x+y\le\epsilon} f_i(x)f_i(W-y)\,dx\,dy,
 \qquad
 C_i(W-s)=\int_0^s\min\{f_i(x),f_i(W-s+x)\}\,dx .
~~~
The first integral has \(x,y\ge0\). The laws of signed differences and the translate overlaps are symmetric even when the density itself is not.

## The one-pair ratios

In each span-maximizing pair, eventually \(M_i>0\). We show that the liminf of \(T_i/M_i^2\) is at least one. It is strictly above one except when \(a=b=0\) and \(A=B\).

* **Different exponents.** The tail is asymptotic to a positive constant times \(\epsilon^{a+b+2}\), by scaling the triangle in the integral. Bounding the overlap by the smaller of its two marginal end masses gives \(M_i=O(\epsilon^{1+\max(a,b)})\). The ratio tends to infinity.
* **Equal negative exponent \(a=b=t<0\).** Let \(J_t=\int_0^1 u^t(1-u)^t\,du\). Then \(T_i\sim AB\,J_t\,\epsilon^{2t+2}/(t+1)\), by changing variables to \(x+y\) and \(x/(x+y)\). The same smaller-mass bound yields \(M_i\le(\min(A,B)/(t+1)+o(1))\epsilon^{t+1}\). Thus the liminf is at least \((t+1)J_t>1\), since \((1-u)^t>1\) in the interior.
* **Equal positive exponent \(a=b=t>0\).** For two powers \(A x^t\) and \(B(s-x)^t\), their crossing is at \(x=sv\), \(v=B^{1/t}/(A^{1/t}+B^{1/t})\). The integral of their minimum is
  ~~~math
   \frac{s^{t+1}}{t+1}\sqrt{AB}\,[v(1-v)]^{t/2}
   \le \frac{s^{t+1}}{t+1}\sqrt{AB}\,2^{-t}.
  ~~~
  This also bounds \(M_i\) up to a \(1+o(1)\) factor: the endpoint power asymptotics give a uniform relative bound for \(0<s\le\epsilon\). The tail is the same as in the negative-exponent case. The ratio liminf is therefore at least
  ~~~math
   (t+1)2^{2t}J_t=(t+1)\int_0^1(1-u^2)^t\,du >1,
  ~~~
  since \(1-u^2>1-u\) in the interior.
* **Both exponents zero.** Here \(T_i\sim AB\,\epsilon^2\), \(M_i\sim\min(A,B)\epsilon\). The ratio tends to \(AB/\min(A,B)^2\), equal to one precisely when \(A=B\).

## Consequence for the two diagonals

If only one span is maximal, its tail already exceeds the rank-prefix bound for small \(\epsilon\). If both spans agree, the one-pair estimates say \(T_1+T_2\ge(1-o(1))(M_1^2+M_2^2)\). Dividing by \((M_1+M_2)^2\) and using the necessary inequality forces \(M_1/(M_1+M_2)\to1/2\), by equality in the two-term Cauchy bound. In particular neither pair can absorb a strict asymptotic factor above one in its one-pair ratio. Both must therefore have \(a_i=b_i=0\), \(A_i=B_i\). The overlap asymptotics then give \(A_1=A_2\). The equal flat endpoints of two uniform intervals pass this tail test at equality, as previously observed.

The endpoint assumptions and diagonal degree caps are substantial. The inequality does not settle general diffuse measures, side compatibility, or the unrestricted [Erdős #217](https://www.erdosproblems.com/217).
