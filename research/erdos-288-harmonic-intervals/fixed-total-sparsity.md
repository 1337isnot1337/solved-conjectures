# At most doubly logarithmically many solutions of any fixed total

Fix a positive integer $m$. Among disjoint solutions of [Erdős–Graham #288](https://www.erdosproblems.com/288) with total $m$, the number whose lower interval ends at $b\le X$ is $O_m(1+\log\log(3X))$. No restriction is placed on the second interval. More precisely, for all sufficiently large $Q$ depending on $m$, at most two solutions have $Q\le 2a-1\le Q^{21/20}$, where $a$ starts the lower interval.

## Approximating a curve by integer points

Put $q=2a-1$, $p=2b+1$, $\lambda=e^m$ and $w=(\lambda-\lambda^{-1})/6$. The [scale separation theorem](scale-separation.md) shows that the upper interval contributes $o(b^{-A})$ for each fixed $A$. Thus $a\to\infty$ and $p/q\to\lambda$ as $b\to\infty$. The centered Euler–Maclaurin expansion is

```math
H_n=\gamma+\log(n+1/2)+\frac1{24(n+1/2)^2}+O(n^{-4}).
```

Subtraction at $b$ and $a-1$ gives $m=\log(p/q)+(p^{-2}-q^{-2})/6+O_m(q^{-4})$. First this gives $p/q=\lambda+O_m(q^{-2})$. Substituting that estimate back into the inverse squares and exponentiating gives

```math
p=\lambda q+w/q+O_m(q^{-3}).
```

Thus a sufficiently large $q$ determines at most one integer $p$. Conversely a fixed lower interval determines the exact rational upper sum $m-(H_b-H_{a-1})$, which determines at most one upper interval by [Erdős and Niven's Theorem 2](https://users.renyi.hu/~p_erdos/1946-10.pdf). Distinct large solutions give distinct $q$.

## An identity for three integer determinants

Suppose three such solutions have $Q\le q_1<q_2<q_3\le Q^{1+\eta}$, with $\eta=1/20$. Use the signed determinants $M_{ij}=p_iq_j-p_jq_i$. No determinant is zero for large $Q$. Indeed equality $p_i/q_i=p_j/q_j$ would imply

```math
w(1-q_i^2/q_j^2)=O_m(q_i^{-2}).
```

The left side is at least a positive multiple of $1/q_i$, since $q_j\ge q_i+1$. If $t=q_2/q_1$, $u=q_3/q_2$, and $f(v)=w(v-v^{-1})$, then

```math
(A,B,C)=(M_{12},M_{23},M_{13})
=(f(t),f(u),f(tu))+O_m(Q^{-2+\eta})
```

componentwise. All six entries are $O_m(Q^\eta)$. The ideal entries $A_0,B_0,C_0$ satisfy the exact identity

```math
w^2\left((C_0^2-A_0^2-B_0^2)^2-4A_0^2B_0^2\right)=(A_0B_0C_0)^2.
```

This follows by expanding $C_0^2-A_0^2-B_0^2=A_0B_0(tu+1/(tu))$. For the actual entries put $D=(C^2-A^2-B^2)^2-4A^2B^2$ and $E=(ABC)^2$. Substitution in the identity has error $O_m(Q^{-2+6\eta})$, by the mean-value bound for this fixed polynomial of degree six. Hence

```math
|w^2 D-E|\ll_m Q^{-2+6\eta}.
```

Consider the integer polynomial $F(Y)=D(Y^2-1)^2-36E Y^2$. It is nonzero since $E>0$, has degree at most four, and its coefficient height is $O_m(Q^{6\eta})$. At $Y=\lambda$ its value is $36\lambda^2(w^2D-E)$. Theorem 1 of [Fischler and Rivoal](https://rivoal.perso.math.cnrs.fr/articles/mesureexp.pdf), with rational exponent $m$, base field $\mathbb Q$, and degree at most four, gives $|F(e^m)|\gg_m (1+H(F))^{-5}$. In this case their exponent before the arbitrary epsilon is the polynomial degree. Consequently $|F(e^m)|\gg_m Q^{-30\eta}$, contradicting the upper bound since $36\eta<2$.

Partition the large $q$ axis at the points $Q_0^{(21/20)^j}$. Each successive interval contains at most two solutions, and $q\le2X$ gives the claimed doubly logarithmic count. This still permits infinitely many solutions at sparse scales, even for $m=1$.
