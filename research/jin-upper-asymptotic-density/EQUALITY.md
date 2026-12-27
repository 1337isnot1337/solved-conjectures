# Equality examples of order two

For every $`0\lt\alpha\lt1`$ there are $`A,B\subseteq\mathbb N=\{0,1,\ldots\}`$ with

```math
 2B=\mathbb N,\qquad \bar d(A)=\alpha,\qquad
 \bar d(A+B)=\sqrt{\alpha}.
```

Thus no larger function of $`\bar d(A)`$ can hold universally at order two in [Jin’s Question 7.1](https://jinr.people.charleston.edu/research/plunnecke.pdf#page=16). The examples attain the [terminal interval bound](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/jin-upper-asymptotic-density/INTERVALS.md). Whether every starting set satisfies the square-root lower bound is a separate question.

## Construction

All intervals below are half-open integer intervals. Write $`b=1/\sqrt\alpha\gt1`$. Start with a large integer $`q_1`$ and take $`q_{i+1}=q_i^6`$. Use the lengths

```math
 f_i=q_i^2,\qquad m_i=q_i^3,\qquad
 L_i=q_i\left\lceil\frac{b m_i}{q_i}\right\rceil,\qquad
 a_i=\lfloor(b^2-1)m_i\rfloor.
```

The set $`A`$ is the union of the intervals $`A_i=[a_i,a_i+m_i)`$. The set $`B`$ consists of $`[0,f_1)`$ and all the sets

```math
 B_i=\{0,q_i,2q_i,\ldots,L_i-q_i\}
 \ \cup\
 \bigcup_{\substack{j\ge0\\ f_i+jL_i\lt f_{i+1}}}
 [f_i+jL_i,f_i+jL_i+q_i).
```

Each short interval of $`B_i`$ adds to its progression to give an interval of length $`L_i`$ beginning at the same point. Hence $`2B_i`$ contains $`[f_i,f_{i+1})`$, so $`2B=\mathbb N`$. Since $`m_{i-1}=o(m_i)`$, the density of $`A`$ at its successive right endpoints tends to $`1/b^2`$, and these are the prefix maxima on the successive blocks. This gives $`\bar d(A)=\alpha`$. The set $`A_i+B_i`$ contains $`[a_i,a_i+m_i+L_i-q_i)`$, so already $`\bar d(A+B)\ge(1+b)/(b^2-1+1+b)=1/b`$.

## Upper bound on every prefix

Include the initial interval of $`B`$ when writing $`B_{\le i}`$ or $`B_{\lt i}`$, and use the analogous index notation for $`A`$. Let $`D_i=A_i+B_{\le i}`$. Write $`E(x)=|E\cap[0,x)|`$ for a counting function.

First bound $`D_i`$. Older summands are below $`f_i+q_i`$ for large $`i`$. The progression and short intervals with $`j=0,1`$, together with the older summands, contribute within

```math
 [a_i,a_i+H_i),\qquad H_i=m_i+L_i+f_i+q_i.
```

The remaining contributions lie in intervals of length $`m_i+q_i`$ with right endpoints $`a_i+H_i+(j-1)L_i`$ for $`j\ge2`$. These intervals are disjoint for large $`i`$ because $`L_i/m_i\to b\gt1`$. Extend the list indefinitely. Its union with the first interval has maximum prefix ratios at the successive right endpoints, where the ratios are

```math
 \frac{H_i+t(m_i+q_i)}{a_i+H_i+tL_i}
 \ \le\ \max\left\{\frac{H_i}{a_i+H_i},\frac{m_i+q_i}{L_i}\right\}
 =\frac1b+o(1),\qquad t\ge0.
```

Thus $`D_i(x)\le(1/b+o(1))x`$ uniformly in $`x`$.

Now let $`f_i\le x\lt f_{i+1}`$. We account for every pair of indices.

* The older sumset $`A_{\lt i}+B_{\lt i}`$ is contained in $`[0,f_i+O(m_{i-1}))`$. Its cardinality is $`\le(1/b+o(1))f_i`$. Indeed its portion from $`A_{i-1}`$ has that bound by the estimate for $`D_{i-1}`$. The part with both indices at most $`i-2`$ lies below $`f_{i-1}+O(m_{i-2})`$, and the part $`A_{\lt i-1}+B_{i-1}`$ has size $`o(f_i)`$ by the next estimate at the preceding scale for points below $`f_i`$, with at most $`O(m_{i-1})`$ further points in the overshoot.
* For $`f_i\le y\le f_{i+1}`$, $`(A_{\lt i}+B_i)(y)`$ is at most
  $`O((1+y/q_i)m_{i-1}+(1+y/L_i)(q_i+m_{i-1}))=o(y)`$ uniformly. Each progression point translates a set in an interval of length $`O(m_{i-1})`$. Each short interval translates it into one of length $`q_i+O(m_{i-1})`$. Here $`m_{i-1}/q_i\to0`$ and $`q_i/f_i\to0`$.
* Future summands below $`x`$, other than zero, can only be positive multiples of $`q_{i+1}`$ from the next progression. Translating $`A_{\le i}`$ by these contributes $`O(xm_i/q_{i+1})=o(x)`$. The future starting intervals lie above $`x`$.

If $`x\le a_i`$ there is no contribution from $`D_i`$, so the older sumset bound and the error estimates suffice. If $`x\gt a_i`$ the older sumset has size $`O(f_i)=o(x)`$, so use the bound for $`D_i`$ instead. In both cases $`(A+B)(x)\le(1/b+o(1))x`$ as required.
