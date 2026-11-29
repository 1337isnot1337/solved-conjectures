# Binary trinomial bases give complete sequences for every multiplier

Suppose $1<\alpha<\sqrt2$ and $\alpha^d=\alpha^j+1$ for integers $0<j<d$. For **every** $t>0$, every sufficiently large integer is a sum of distinct values of $\lfloor t\alpha^n\rfloor$. The same assertion holds after deleting any finite initial segment. In particular it applies to the plastic number, the real root of $X^3-X-1$, and to the positive roots of $X^d-X-1$ for every $d\ge3$. The bound is a structural family result for [Erdős–Graham #349](https://www.erdosproblems.com/349). Kitamura previously obtained the square root of the golden ratio, which satisfies $X^4=X^2+1$. [Earlier results and statements](https://erdosproblems.ai/wiki/problems/additive_bases/E0349).

## Producing arbitrarily many disjoint unit differences

Write $s_n=\lfloor t\alpha^n\rfloor$, $u_n=t\alpha^n-s_n$. The integer $s_{n+d}-s_{n+j}-s_n$ is either zero or one. It equals one infinitely often. Otherwise the bounded nonnegative fractional parts eventually satisfy $u_{n+d}=u_{n+j}+u_n$. Sum this identity from a fixed sufficiently large $N$ through $M$. Replacing a translated sum by the untranslated one costs $O(d)$, so $\sum_{n=N}^M u_n=O(d)$ uniformly in $M$. Thus $u_n\to0$. Yet $u_{n+d}\ge u_n$ throughout the tail, forcing every such $u_n=0$. The successive positive integers $t\alpha^n$ would then have rational ratio $\alpha$, impossible by the rational root theorem for $X^d-X^j-1$.

Select infinitely many such starting indices $n_1<n_2<\cdots$ with $n_{i+1}-n_i\to\infty$, and with all triples of indices $n_i,n_i+j,n_i+d$ disjoint. Each triple has two subset sums differing by one. Using the first $h$ triples gives an interval of $h+1$ consecutive subset sums, at a location which may depend on $h$.

## Keeping the unused indices dense enough

Delete the selected triples and call the other indices the retained ones. At any retained index $m$ let $n_i$ be the latest selected start below $m$. The total of the powers deleted in earlier triples is $o(\alpha^m)$ as $i\to\infty$, by geometric summation and the growing spacing. In the latest triple the mass before $m$, divided by $\alpha^m$, is at most $2/\alpha$. Before or just after the first deletion it is at most $1/\alpha$. After the second it is at most $(1+\alpha^j)/\alpha^{j+1}\le2/\alpha$, and after the last it is at most $(1+\alpha^j+\alpha^d)/\alpha^{d+1}=2/\alpha$.

The original total of terms before $m$, divided by $t\alpha^m$, tends to $1/(\alpha-1)$, since all floor errors together are $O(m)$. Therefore along indices in the retained set $R$

```math
\liminf\frac{\sum_{n\in R, n\lt m}s_n}{t\alpha^m}
\ge \frac1{\alpha-1}-\frac2\alpha>1 .
```

The last strict inequality is exactly $\alpha^2<2$. Every sufficiently late retained term is at most the sum of the previous retained terms, even after a fixed finite prefix is dropped.

It follows that the subset sums of the retained sequence have bounded gaps. Indeed if a finite prefix has subset sums from zero to $S$ with successive gaps at most $G$, adding a term $u\le S$ takes the union with their translate by $u$. The support intervals overlap, so the gaps still have size at most $G$. Start sufficiently late for the displayed condition and take $G$ to bound the finitely many initial gaps. The finite-prefix maxima tend to infinity, proving the assertion on the whole ray.

Choose $h\ge G$ of the reserved triples. Their consecutive interval added to the retained subset sums covers an entire terminal interval of integers, using disjoint indices. All indices can be taken beyond the point where $s_n$ is strictly increasing, so every representation also uses distinct numerical values. The argument works for each fixed $t$ individually, including exceptional multipliers for which a metric equidistribution argument would not apply.
