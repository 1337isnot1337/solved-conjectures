# Restrictions on the circle that frees another label

OpenAI Codex and Cinna Davis, 27 December 2026. A structural result for [the equal-volume question](https://github.com/1337isnot1337/solved-conjectures/issues/1373). Use [the positive-height notation](https://github.com/1337isnot1337/solved-conjectures/blob/5c59d94fc0bfeeede9ce8c7a989a36ac629f3440/research/erdos-purdy-simplex-volumes/WEIGHTS.md).

## A condition on two labels

Fix a noncircle $`j`$ with minor radius $`R_j`$. Make a list $`I_j`$ of circles $`i`$ with radius $`R_i`$ such that $`U_i\perp U_j`$ and

```math
A_j^T B_i^{-1} A_j=R_j^2 I_2,
\qquad B_i=I+R_i^{-2} C_i C_i^T.
\tag{1}
```

On an edge on which $`j`$ is counted, at most one member of $`I_j`$ can occur. That member is a sink and stays a sink after deletion of $`j`$.

Indeed $`A_j^T G^{-1}A_j=R_j^2 I_2`$ by the horizontal block inverse of the Schur complement and the eigenvalue criterion. If $`i\in I_j`$ occurs then $`G\succeq B_i`$ since $`b_i\ge R_i^{-2}`$. The positive semidefinite difference $`B_i^{-1}-G^{-1}`$ has zero compression by $`A_j`$, so

```math
G^{-1} A_j=B_i^{-1}A_j,\qquad
(G-B_i)B_i^{-1}A_j=0 .
```

Here $`C_i^T B_i^{-1} A_j`$ is nonzero because a noncircle needs a nonzero rank-one correction in (1). Thus $`b_i=R_i^{-2}`$, and $`C_\ell^T G^{-1}A_j=0`$ for every other label $`\ell`$ on the edge. This proves uniqueness. The coefficient makes $`i`$ a sink. The projection and rescaling for deletion of $`j`$ fix $`U_i`$ pointwise since it is perpendicular to $`U_j`$ and $`C_j`$. So $`i`$ remains a sink.

Conversely, if an edge has only one sink $`i`$ in order $`r\ge2`$, delete it. Take any sink $`j`$ in the remaining system. In its new quadratic form the Gram matrix of $`A_j`$ is $`A_j^T B_i^{-1} A_j`$ because $`U_j,C_i\perp U_i`$. It is scalar, equal to $`b_j^{-1} I_2`$. As the decrease from $`A_j^T A_j`$ has rank at most one, $`b_j^{-1}`$ is the original smaller eigenvalue, so $`j`$ was counted. It was not a circle, by uniqueness of the original sink. Therefore $`i\in I_j`$. Each original edge has at least two incidences if we count sinks and only those counted noncircles $`j`$ accompanied by a member of $`I_j`$.

## An entropy cost for alternatives

Consider an order-$`s`$ positive-height system to which the bound $`\mathcal F_b\le0`$ applies, including all its subfamilies. Let $`0\le b\le1/2`$. Suppose there is a set $`I`$ such that each edge contains exactly one member of $`I`$, always as a sink. For an edge law with marginals $`\lambda_j`$, write $`p_i=\lambda_i`$ for $`i\in I`$. Then

```math
\mathcal F_b\le -(1-2b)\left(1-\sum_{i\in I}p_i^2\right).
\tag{2}
```

Condition on the chosen member $`i`$. The conditional laws each have nonpositive functional, and the gain in entropy on mixing is $`-\sum_i p_i\log p_i`$. For $`f(u)=u\log u-bu^2`$ the mixing difference at the chosen labels is $`\sum_i p_i\log p_i + b\sum_i p_i(1-p_i)`$. For any other label $`j`$ let $`z_j`$ be the sum of the $`p_i`$ such that $`j`$ blocks $`i`$. Then $`j`$ is absent on these classes, and $`\lambda_j\le1-z_j`$. By convexity of $`f`$, the difference at $`j`$ is at most

```math
f(\lambda_j)-(1-z_j) f\left(\frac{\lambda_j}{1-z_j}\right)
=\lambda_j\log(1-z_j)+b\lambda_j^2z_j/(1-z_j)
\le -(1-b)\lambda_j z_j ,
```

using zero when $`z_j=1`$. On each edge omitting $`i`$, at least two blockers occur. At most one belongs to $`I`$, so $`\sum_{j\notin I}\lambda_j z_j\ge\sum_i p_i(1-p_i)`$. This proves (2).

For a noncircular label $`j`$ use the link conditioned on a counted $`j`$ with a member of $`I_j`$. After deleting $`j`$ the hypotheses of (2) hold with $`I=I_j`$ restricted to surviving labels, by the first part. Thus in (W8), when $`x`$ on the left is this narrower conditional probability, one may subtract $`c(1-\sum_{i\in I_j}\lambda_i^2)`$ for $`0\le c\le1-2b`$. The blocker mass still uses the probability of **all** counted incidences at $`j`$.

## A bound that depends only on scalar data

Let $`0\lt \nu\le1`$, $`0\le a\le b\lt 1/2`$. For $`t>0`$, $`0\le\lambda\le1`$, $`y=t/(\nu\lambda)`$ when $`\lambda>0`$,

```math
\begin{aligned}
&\lambda\log(t/(\nu\lambda))-t/\nu+\lambda-2at\lambda+(b+c)\lambda^2
\\ &\qquad\le\lambda^2(\log y-y+1+b+c-2a\nu y)
\\ &\qquad\le L t^2,\qquad
L=\frac{\max(0,1/y_0-1-2a\nu)^2}{4\nu^2(-\log y_0-b-c)}
\end{aligned}
```

for any $`0\lt y_0\lt \exp(-b-c)`$. The first step uses $`\log y-y+1\le0`$, and the last uses the tangent line to the log at $`y_0`$ and completion of the square. At $`\lambda=0`$ use just the first and last expressions. Thus a variant of (W13) applies to the narrower probability with an extra term $`-c`$, and $`G_\nu`$ replaced by $`\max(G_\nu,L)`$, or by $`L`$ alone if we apply the estimate to every label. This can improve the bound when $`Q`$ is small.
