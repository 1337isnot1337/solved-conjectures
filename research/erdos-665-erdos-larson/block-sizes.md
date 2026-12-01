# Three block sizes must each occur often at most point counts

Fix $C>0$. Consider designs in the full Erdős–Larson question whose minimum block size is at least $\sqrt v-C$. For $0\le\varepsilon\le1$, the number of $v\le X$ admitting such a design with all but $\varepsilon v$ blocks of two sizes is

```math
O_C(\sqrt X+\sqrt\varepsilon\,X).
```

The two sizes may depend on the design, and one may be absent. In particular, at most $O_C(\sqrt X)$ point counts admit two sizes alone. For any $\eta>0$, there is a $c(C,\eta)>0$ such that, outside a set of point counts of upper density at most $\eta$, every such design has at least three distinct sizes each occurring in at least $c(C,\eta)v$ blocks. The quantifier allows any fixed small exceptional density; the constant is allowed to depend on it.

Erdős and Larson asked about reducing the number of block sizes in their power-saving construction. The bound here uses the near-square-root embedding range. It applies without transitivity or uniform replication numbers. [Original question, p. 132](https://users.renyi.hu/~p_erdos/1982-13.pdf) · [embedding theorem](https://doi.org/10.1007/BF02579251)

## Two incidence moments

Write $n=\lfloor\sqrt v\rfloor$. The embedding theorem places the design in a plane of order $q=n+O_C(1)$. Write $V(q)=q^2+q+1$ and $H=V(q)-v$ for the number of holes. We have $0\le H=O_C(q)$. For each ambient line $L$, put $j_L=|L\cap H_{\rm pts}|$, where $H_{\rm pts}$ denotes the hole set. A line with at least two retained points is ordinary and traces one design block. On all such lines $0\le j_L\le K_C$ for a constant $K_C$, since $j_L=q+1-|B_L|$. The other lines are exceptional and carry $q$ or $q+1$ holes. Their number $h$ is bounded solely in terms of $C$: any fixed $s$ exceptional lines require at least $sq-\binom s2$ holes. Choose $s$ larger than the constant in $H=O_C(q)$, and then $q$ sufficiently large. Write $E\le h$ for the number of lines with $q+1$ holes.

Take any $a,b$ in the possible ordinary intersection range. By counting incidences with holes and ordered pairs of distinct holes, the sums of $j_L$ and $j_L(j_L-1)$ over all lines are $(q+1)H$ and $H(H-1)$. Therefore
```math
\begin{aligned}
P(H)&=\sum_{L\ {\rm ordinary}}(j_L-a)(j_L-b)
\\ &= H^2+((1-a-b)q-a-b)H+abV(q)
\\ &\quad-h(q-a)(q-b)-E(2q+1-a-b).
\end{aligned}
```
This is a monic quadratic in $H$ for each fixed tuple $(q,a,b,h,E)$. If all but $T$ blocks have sizes $q+1-a$ or $q+1-b$, then $|P(H)|\le K_C^2 T$. This estimate allows the contributions from other sizes to have either sign.

For any real monic quadratic $P$, the number of integer inputs with $|P(x)|\le A$ is $O(1+\sqrt A)$ uniformly in its coefficients. Completing the square reduces this to intervals where a square lies between $u-A$ and $u+A$. Each of the two half-lines contributes an interval of length at most $\sqrt{2A}$, including intervals containing the vertex. In particular $P(H)=0$ permits at most two values of $v=V(q)-H$.

For each shell $n^2\le v<(n+1)^2$, the number of tuples $(q,a,b,h,E)$ is bounded in terms of $C$. With $T\le\varepsilon(n+1)^2$, the shell contributes $`O_C(1+\sqrt\varepsilon\,n)`$ sizes. Summation proves the count. There are at most $K_C+1$ possible ordinary block sizes, and at least $v$ blocks by de Bruijn and Erdős. If the third most frequent size occurs fewer than $c v$ times, at most $(K_C+1)cv$ blocks lie outside the two most frequent sizes. Taking $c$ small enough in terms of $C,\eta$ proves the frequency assertion. [de Bruijn and Erdős](https://www.renyi.hu/~p_erdos/1948-01.pdf)

## A growing deficit and two sizes

The same identity gives a power-scale obstruction for two sizes alone. Let $0<\alpha<1/30$. The number of $v\le X$ admitting a design with at most two block sizes and minimum at least $\sqrt v-v^\alpha$ is
```math
O_\alpha(X^{1/2+5\alpha}).
```
For large $v$ the degree-at-most-30 threshold in Shrikhande and Singhi's Theorem 1.1 applies with $c=\lceil v^\alpha\rceil$. In one shell set $A=(n+1)^{2\alpha}+2$. Since $V(n-1)<n^2$, the ambient order satisfies $q\ge n$. The order upper bound gives $q\le n+O(A)$, whence $H=O(Aq)$ and $a,b=O(A)$. There are $O(A)$ exceptional lines: if there were $s=\lceil c_0 A\rceil$ for a sufficiently large absolute $c_0$, they would require $sq-\binom{s}{2}>H$ since $A=o(q)$. Thus $q,a,b,h,E$ have $O(A^5)$ possible tuples in the shell. For each tuple there are at most two sizes $v$, even for repeated $a=b$. Summing over $n\le\sqrt X$ proves the result. [Degree bound, Theorem 1.1](https://www.academia.edu/28761914/On_a_problem_of_Erd%C5%91s_and_Larson)

For comparison, affine planes on $p^2$ points give one-size examples of minimum $p$ for every prime $p$, hence at least order $\sqrt X/\log X$ point counts. The exponent $1/2$ in the fixed-deficit upper bound is sharp. Constructions with three or more frequent sizes remain possible under the full conjecture.
