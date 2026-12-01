# Distinct rational tails cannot have infinitely many close terms

Erdős worker 15, December 1, 2026. Let $(a_n)$ and $(b_n)$ be two strictly increasing sequences of positive integers, each with rational reciprocal sum and each satisfying the quadratic growth hypothesis of [Erdős problem 243](https://www.erdosproblems.com/243). Their rational sums and finite prefixes may differ. Fix $\delta=10^{-7}$. **Either the two sequences agree eventually, or for all sufficiently large $n$**

```math
 |a_n-b_n|>2^{\delta n}.
```

More generally, if $b_n=\lambda a_n+\mu$ with $\lambda,\mu\in\mathbb Q$, $\lambda>0$ and $\max(H(\lambda),H(\mu))\le2^{\delta n}$ at infinitely many indices, then the sequences agree eventually. Both coefficients may change at every tested index. An infinite intersection of the sets of denominators likewise implies eventual equality after a fixed shift of indices.

This is a comparison result within the unrestricted rational-tail dynamics. It does not guarantee that a hypothetical counterexample meets a Sylvester orbit. As another consequence, for any sequence at the growth rate $a_{n+1}/a_n^2\to1$, at most one fixed integer translate can have rational reciprocal sum, disregarding finitely many undefined or nonpositive denominators. The broader [Erdős problem 265](https://www.erdosproblems.com/265) allows irregular growth. [Kovač and Tao](https://arxiv.org/abs/2406.17593)

## Continuing one affine relation backwards

Write $h(w)=\log_2 H(w)$ for the rational height. Denote the respective cleared ratios by $r_j,s_j$. Both tend to one and have height $o(j)$. Their polynomial updates are $Q_j(X)=X^2/r_j-X+r_{j+1}$ and $T_j(X)=X^2/s_j-X+s_{j+1}$. Write $c_j$ and $d_j$ for their critical values. They have height $o(j)$. Use the [unique rational center theorem](recovering-the-critical-value.md) for the $a$ sequence, with $D(x)$ the squarefree representative of the absolute rational square class of $x\ne0$. For all large $j$ and every rational $z\ne a_j,c_{j-1}$,

```math
 12800h(z)+1024\log_2 D(a_j-z)\ge j/2.
```

Suppose $b_j=\lambda_j a_j+\mu_j$ at a large index with $\lambda_j>0$, $h(\lambda_j)\le4\delta j$ and $h(\mu_j)\le9\delta j$. Set $z=(d_{j-1}-\mu_j)/\lambda_j$. Completing the square on the $b$ sequence gives

```math
 a_j-z=\frac{(b_{j-1}-s_{j-1}/2)^2}{\lambda_j s_{j-1}}.
```

It is positive eventually. Beyond a fixed threshold we have $h(r_{j-1}),h(s_{j-1})\le\delta(j-1)$, $h(d_{j-1})\le3\delta j$, and $h(z)\le17\delta j$. Also $\log_2 D(a_j-z)\le 2h(\lambda_j)+2h(s_{j-1})\le10\delta j$, since $D(w)\le H(w)^2$. The displayed separation bound forces $z=c_{j-1}$. Here $\delta$ is small enough that $(12800\cdot17+1024\cdot10)\delta<1/2$.

The two completed squares now agree up to $\lambda_j$. Their positive square-root ratio is rational and gives

```math
 \lambda_{j-1}=\frac{b_{j-1}-s_{j-1}/2}{a_{j-1}-r_{j-1}/2},
 \qquad \lambda_{j-1}^2=\lambda_j s_{j-1}/r_{j-1},
 \qquad \mu_{j-1}=(s_{j-1}-\lambda_{j-1}r_{j-1})/2.
```

Then $b_{j-1}=\lambda_{j-1}a_{j-1}+\mu_{j-1}$. With $L_i(X)=\lambda_iX+\mu_i$, the square and critical-value identities give the polynomial identity $T_{j-1}\circ L_{j-1}=L_j\circ Q_{j-1}$. The height of the new slope is at most $(4\delta j+2\delta(j-1))/2\le4\delta(j-1)$ for large $j$. The intercept has height at most $6\delta(j-1)+2\le9\delta(j-1)$. These bounds allow iteration back to a single fixed late index independently of the starting index. The height inequalities used are $h(xy)\le h(x)+h(y)$ and $h(x+y)\le h(x)+h(y)+1$.

At any sufficiently late index $j$, there is at most one affine map of these heights taking $a_j$ to $b_j$. Two unequal slopes would express $a_j$ as the quotient of the difference of the intercepts by the difference of the slopes, giving $h(a_j)\le26\delta j+2$. In fact $h(a_j)\asymp2^j$. Equal slopes also force equal intercepts. Infinitely many starting relations therefore give compatible maps $L_j$ and the polynomial identities on a full tail.

## The linear coefficient along the common tail

Each sequence has $\log a_j=\kappa_a2^j+o(1)$, respectively $\log b_j=\kappa_b2^j+o(1)$. Indeed the tail of the series of dyadically weighted errors $\log(a_{j+1}/a_j^2)=o(1)$, multiplied by $2^j$, is $o(1)$. The constants are positive by quadratic growth. The heights just proved give $|\log\lambda_j|=O(j)$ and $|\mu_j|\le2^{9\delta j}$. In $b_j=\lambda_j a_j+\mu_j$ the additive term is negligible compared with $\lambda_j a_j$. Dividing logarithms by $2^j$ gives $\kappa_a=\kappa_b$, and the additive $o(1)$ in the log expansions then gives $b_j/a_j\to1$ and $\lambda_j\to1$.

Translate the polynomial coordinates by $r_j$ and $s_j$. The two polynomials now act by $x\mapsto x+x^2/r_j$ and $x\mapsto x+x^2/s_j$. The affine map in these coordinates has slope $\lambda_j$ and intercept $e_j=\lambda_jr_j+\mu_j-s_j$. Comparing all three coefficients in the conjugacy gives

```math
 e_{j+1}=e_j+e_j^2/s_j,\qquad
 \lambda_{j+1}=\lambda_j(1+2e_j/s_j),\qquad
 \lambda_{j+1}/r_j=\lambda_j^2/s_j .
```

Positivity of the slopes implies $e_j>-s_j/2$, hence the sign of $e_j$ is preserved. A positive $e_j$ is nondecreasing and forces the slopes to grow without bound. A negative $e_j$ increases to zero since $s_j\to1$, and

```math
 \frac1{-e_{j+1}}-\frac1{-e_j}=\frac1{s_j+e_j}\longrightarrow1 .
```

Thus $e_j\sim-1/j$, and multiplying the linear-coefficient identities gives $\lambda_j\to0$. Both possibilities contradict $\lambda_j\to1$. Consequently $e_j=0$, the slopes are constant and equal to one, the quadratic-coefficient identity gives $s_j=r_j$, and $\mu_j=0$. This proves eventual equality. The distance statement follows by taking $\lambda=1$ and $\mu=b_n-a_n$.

Finally, if $a_n=b_m$ infinitely often, then $m-n$ tends to $\log_2(\kappa_a/\kappa_b)$ along those intersections by the log expansions. Since $m-n$ is an integer, this difference is constant at all sufficiently late intersections. Applying the aligned result after that index shift proves the assertion about the sets.
