# The number of ladders in a sparse random sum graph

Let $`G`$ vary over finite abelian groups of order $`N\to\infty`$. Include elements in $`A`$ independently with probability $`q=q(N)`$, where $`q\to0`$ and $`Nq\to\infty`$. Write $`m=|A|`$, $`p=m/N`$. As in [Green's Problem 12](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=9), let $`L`$ count all labelled tuples with $`x_i+y_j\in A`$ for the fifteen positions $`j-i=0,1,2`$ modulo five.

**Theorem.** With probability tending to one,

```math
 L\ge p^{15}N^{10},\qquad
 L=(1+o(1))\big(p^{15}N^{10}+2Nm^5\big).
```

For example, if $`q\sim cN^{-2/5}`$ with fixed $`c>0`$, then $`L/(p^{15}N^{10})`$ tends in probability to $`1+2c^{-10}`$. The term $`2Nm^5`$ comes from allowing all row labels, or all column labels, to agree. The inequality with constant one is separate from the asymptotic formula when the first summand dominates. The proof works for groups of any exponent.

We give two deterministic estimates before applying them to the random model. Neither estimate proves the inequality for all sets. The first uses the [three-step walks](https://github.com/1337isnot1337/solved-conjectures/blob/cdd61a749b8ed4d72c79f067ebcf6237dc62eb90/research/green-12-abelian-mobius-ladder/EXTERIOR.md) and the [punctured matrices](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/green-12-abelian-mobius-ladder/PUNCTURED.md). Recall

```math
 d=Np^2,\quad \gamma=1/(pd^2)=m/d^3,\quad
 D=\frac{L}{p^{15}N^{10}},\qquad \frac{Nm^5}{p^{15}N^{10}}=\gamma^2.
```

## Small local operator norms

Suppose $`p\to0`$ and, with $`\alpha,\kappa`$ as in the punctured bound,

```math
 \alpha+\kappa=o(1),\qquad
 \frac{\alpha^6+\kappa\alpha^4}{p}=o(B),\qquad B=1+\gamma^2 .
```

We claim $`D=1+2\gamma^2+o(B)`$. Since $`(1-p)^2/d\le\kappa`$, we have $`d\to\infty`$ and $`m\to\infty`$. The lower bound follows at once from the punctured estimate and $`H_*\le\alpha^4/p`$.

For the upper bound put $`F_{st}=P_s^3\xi_{st}`$ as in the original walks. Thus $`D=\mathbb E_{s,t}\langle F_{st},F_{ts}\rangle`$. Use $`\mathbb E_o`$ for the exterior sum divided by $`N`$ and $`\mathbb E_A`$ for the interior sum divided by $`m`$. For a self-adjoint matrix $`T`$ and $`j=6,8`$, write $`\|T\|_{S_j}=(\operatorname{tr}T^j)^{1/j}`$ for the Schatten norm. We use its triangle inequality and the ordinary triangle inequality for $`L^j`$.

On the exterior $`P_s=J+A_s`$. Thus

```math
 \mathbb E_{s,o}\operatorname{tr}P_s^j
 \le 2^{j-1}\big(1+\alpha^{j-2}/p\big),
```

by bounding $`\operatorname{tr}A_s^j`$ by $`\alpha^{j-2}\|A_s\|_{\rm HS}^2`$ and averaging as in the punctured estimate.

On the interior the ordinary array for $`P_s-Q_s`$ has value $`1/d`$ throughout row and column $`s`$, and is zero elsewhere. Delete the diagonal entry of this array temporarily. The resulting star has eigenvalues $`\pm\sqrt{m-1}/d`$ and zeros. Put $`R=\sqrt m/d=(pd)^{-1/2}`$. By the triangle inequality,

```math
 \big(\mathbb E_{s\in A}\operatorname{tr}P_s^j\big)^{1/j}
 \le 2^{1/j}R+1/d+1+
     \big(\alpha^{j-2}(1+x)/p\big)^{1/j}.
```

Indeed $`\mathbb E_{s\in A}\|A_s\|_{\rm HS}^2\le\mathbb E_{s\in A}\|P_s\|_{\rm HS}^2`$ after averaging. To see this explicitly, puncturing decreases the squared norm of $`P_s-J`$, and its interior mean squared norm is $`(1+x)/p-2(1+x)+1`$. Here $`\mathbb E_{s\in A}\langle1,P_s1\rangle=\mathbb E_G r^2=1+x`$ and $`P_s`$ takes kernel values $`0,1/p`$. Recall $`x\le\kappa`$.

We bound the three regions of the walk formula.

* Both variables exterior. Cauchy–Schwarz and the covariance of $`\xi_{st}`$ bound the contribution by
```math
 \mathbb E_{s,o}\mathbb E_t\|F_{st}\|^2
 \le(1+\alpha)^6+\kappa\mathbb E_{s,o}\operatorname{tr}P_s^6
 \le1+o(B).
```
* Both variables interior. When $`t\in A`$, $`F_{st}`$ is column $`t`$ of the kernel $`P_s^4`$. Its mean square in output and column is $`\operatorname{tr}P_s^8`$. Thus Cauchy–Schwarz bounds the contribution by $`p^2\mathbb E_{s\in A}\operatorname{tr}P_s^8\le 2\gamma^2+o(B)`$. In the eighth-root bound above, $`p^{1/4}R=\gamma^{1/4}`$, and multiplying the remaining terms by $`p^{1/4}`$ gives $`o(1)`$.
* One variable of each kind. With $`s`$ exterior, the column identity still applies for the first walk. For the reverse walk extend the square to unrestricted $`s`$ and use $`\|P_t^3 1\|^2\le\operatorname{tr}P_t^6`$ and the covariance bound. The contribution, including both orders, is at most
```math
 2\big(\mathbb E_{s,o}\operatorname{tr}P_s^8\big)^{1/2}
   \big(p^2(1+\kappa)\mathbb E_{t\in A}\operatorname{tr}P_t^6\big)^{1/2}
 =o(B).
```
Indeed the first squared factor is $`O(B)`$ and the second is $`o(B)`$, since $`p^2R^6=p^{1/2}\gamma^{3/2}=o(B)`$ and $`p\alpha^4=o(1)`$.

Adding gives the claimed upper bound.

## Few representations of nonzero differences

Now set $`c(h)=|A\cap(A+h)|`$ and $`\lambda=\max_{h\ne0} c(h)`$. Suppose $`m\to\infty`$ and $`\lambda=o(m^{1/5})`$. We claim $`L=(2+o(1))Nm^5`$. In particular $`D\to\infty`$, since $`d\le1+\lambda`$ by summing the difference counts. Both constant families together already give $`N(2m^5-m)`$, so only an upper bound is needed.

Use counting norms in this part. Let $`C_s(u,v)=1_A(u+v-s)`$ be an ordinary matrix on $`A`$ and put $`b_{st}(v)=1_A(v+t-s)`$, $`U_{st}=C_s^3 b_{st}`$. Fixing one column at zero gives

```math
 L/N=\sum_{s,t}\langle U_{st},U_{ts}\rangle .
```

For $`s\notin A`$ all row sums of $`C_s`$ are at most $`\lambda`$, so its operator norm is at most $`\lambda`$. The first step $`C_s b_{st}`$ counts common columns of three rows. Summing its square over $`s,t`$ and the output row $`u\in A`$ gives $`m\sum_h c(h)^3`$. In fact for a fixed $`u`$ and two columns differing by $`h`$ there are $`c(h)`$ choices of the first column incident with $`u`$, followed by $`c(h)`$ choices each of $`s,t`$. Hence

```math
 \sum_{s\notin A,t\in G}\|U_{st}\|^2
 \le \lambda^4 m\sum_h c(h)^3
 \le\lambda^4(m^4+\lambda^2m^3)
 =o\big(m^5/(1+\lambda)\big).
```

For $`t\in A`$, delete row and column $`t`$ of $`C_t`$ by zeroing them. What remains has norm at most $`\lambda`$ and squared Hilbert–Schmidt norm at most $`m\lambda`$. Splitting off the star as above gives

```math
 (\operatorname{tr} C_t^j)^{1/j}
 \le 2^{1/j}\sqrt m+1+(m\lambda^{j-1})^{1/j}
 = (2^{1/j}+o(1))\sqrt m,\qquad j=6,8 .
```

The interior sum is at most $`\sum_{t\in A}\operatorname{tr} C_t^8\le (2+o(1))m^5`$ by Cauchy–Schwarz and the column identity. For the mixed sum note that $`\sum_s b_{ts} b_{ts}^{\mathsf T}`$ has entries $`c(u-v)`$, so its norm is at most $`m(1+\lambda)`$ by row sums. Thus

```math
 \sum_{t\in A,s\in G}\|U_{ts}\|^2
 \le m(1+\lambda)\sum_{t\in A}\operatorname{tr}C_t^6
 = O\big((1+\lambda)m^5\big).
```

Cauchy–Schwarz now bounds the mixed sum by $`o(m^5)`$. The same bound for the exterior sum follows directly from its squared norm estimate. This proves the second claim.

## Applying the estimates on an arbitrary group

Let $`m_0=Nq`$ and $`d_0=Nq^2`$. With probability tending to one $`m\sim m_0`$ by the binomial variance. The following bounds are uniform in the group.

First suppose $`m_0\le N^{53/100}`$. For each nonzero $`h`$, the directed pairs $`(u,u+h)`$ with both ends in $`A`$ contain a disjoint subfamily of at least a third of their number. Each greedy choice removes at most three directed pairs, including itself. Therefore for any integer $`j\ge1`$,

```math
 \Pr(\lambda\ge3j)\le N\binom Nj q^{2j}
 \le N(ed_0/j)^j.
```

If $`m_0\le N^{1/4}`$, use $`j=4`$ to get $`\lambda=O(1)`$ with probability tending to one. Otherwise take $`j=\lceil 4e(d_0+\log N)\rceil`$. This gives $`\lambda=O(d_0+\log N)=o(m^{1/5})`$ with probability tending to one, since $`m_0^{9/5}/N\le N^{-23/500}`$. The second deterministic estimate applies.

Suppose instead $`m_0>N^{53/100}`$. We have $`d_0>N^{3/50}`$. The moment argument in [the separation proof](https://github.com/1337isnot1337/solved-conjectures/blob/cdd61a749b8ed4d72c79f067ebcf6237dc62eb90/research/green-12-abelian-mobius-ladder/EXTERIOR-CHECKS.md#two-matrix-estimates) applies to varying $`q`$ in this range, with $`\epsilon=1/1000`$ and any fixed $`k`$ with $`2k\epsilon>3`$. It uses only $`m_0,d_0\ge1`$, the exponential tail for $`m_0`$, and $`N^\epsilon=o(\sqrt{m_0})`$ for the relative size estimate. In particular with probability tending to one,

```math
 \kappa=O(N^{2\epsilon}/d),\qquad
 \alpha=O(N^\epsilon/\sqrt d).
```

For clarity, the estimate there on the three-colour matrix $`Y_s`$ already holds simultaneously for all $`s`$. When $`s\in A`$ restrict first to $`A\setminus\{s\}`$. As before, only a diagonal must be restored and the centering adjusted. In $`Q_s-J`$ the remaining row and column have ordinary entries $`-1/m`$, costing at most $`2/\sqrt m`$ in operator norm. This gives the asserted bound for the maximum over all $`s`$.

Now $`\alpha+\kappa=o(1)`$ and

```math
 \frac{\alpha^6+\kappa\alpha^4}{p}
 =O(N^{6\epsilon}\gamma/d)=o(1+\gamma^2),\qquad
 \kappa\alpha^4d^{5/2}=O(N^{6\epsilon}/\sqrt d)=o(1).
```

The first deterministic estimate gives the asymptotic formula. The punctured lower bound gives the exact inequality for all sufficiently large orders on the same events. This completes the proof.
