# Three parts and two jumps

With [the notation for single vertices](CORE.md), put

```math
 \lambda=\log_2 3,\qquad \beta=2-\lambda,\qquad
 h=\frac2{1+\lambda}=\frac2{\log_2 6}.
```

For $`t\in[0,3]`$ let

```math
 F(t)=
 \begin{cases}
 t&0\le t\le1+\beta,
 \\ (2+(\lambda-1)(t-1))/\lambda&1+\beta\le t\le1+h,
 \\ 2h&1+h\le t\le2,
 \\ 2h+t-2&2\le t\le2+h,
 \\ 3h&2+h\le t\le3.
 \end{cases}
```

**Theorem.** For fixed $`0\le c\le h`$, let $`t_c`$ be the **largest** $`t`$ in this interval with $`F(t)\le3c`$. Then

```math
                T_3(n,c)=(1-t_c/3)n+O_c(n/\log n).
```

In particular the limiting fraction of single vertices jumps at $`2h/3`$ and at $`h`$. At $`h`$ one has $`T_3(n,h)=0`$ for all sufficiently large $`n`$.

Here is the lower bound on the twin count. See [the constructions](EXAMPLES.md) for sharpness, including both jump points.

## Two ways to pay for triples

Use the profiles on the full core parts from [the common estimates](CORE.md), with no conditioning. For each part $`i`$ the family $`\mathcal H_i`$ consists of pairs and triples. Write $`p_i`$ for the minimum size of a cover of its pairs alone and $`\tau_i`$ for the minimum size of a cover of the whole family.

Choose a minimum pair cover in each part. Give each available vertex in part $`i`$ one mark for each unit of $`b_z`$ and one for each occurrence of that vertex in the chosen pair cover of a different part. As a vertex is available in at most two parts, **each occurrence can supply just one other part**. Similarly each unit of $`B`$ supplies at most one mark. If $`m_i`$ counts the marks, we may therefore assign each individual mark to a distinct unit of $`B`$ or of $`p_j`$ for some $`j\ne i`$.

Every triple has a mark. Otherwise each of its vertices would be unavailable in a unique part. Two would share an unavailable part. Their pair is seen here by minimality of the triple, so the pair is unseen in the third part, where both are available. The pair cover there would have given a mark here.

Set $`x_i=\min(m_i,\tau_i-p_i)`$. We claim

```math
                    W(\mathcal H_i;1/2)\le(3/2)^{x_i}.         \tag{1}
```

Use the [elementary branching operations](https://github.com/1337isnot1337/solved-conjectures/blob/f88295be75745c75d8817dff9e40e5f7991a7632/research/tyomkyn-uzzell-twins/COVERS.md) for minimal covers. Testing a vertex, taking it into the cover or omitting it, has combined weight $`3/2`$. Once only pairs and smaller edges remain, branching on any edge costs at most one. Testing the marked vertices proves the bound with exponent $`m_i`$.

For the other bound, fix a minimum cover $`C`$ of the full family. Track all original pairs still unhit. They still have two endpoints because we will force **all** remaining pair neighbors whenever we omit a tested vertex. The remaining vertices of $`C`$ meet every tracked pair and every unshrunk triple. Suppose there are $`v`$ such remaining vertices of $`C`$ and the tracked pairs have cover number $`p`$. The weight is at most $`(3/2)^{v-p}`$, by the following induction.

* With no tracked pairs, test the remaining members of $`C`$ first, leaving only edges of size at most two.
* Otherwise test an endpoint belonging to $`C`$ of a tracked pair. Taking it costs $`1/2`$, decreases $`v`$ by one and decreases $`p`$ by at most one. Omitting it forces all $`b\ge1`$ of its distinct remaining pair neighbors into the cover. That costs $`2^{-b}`$, decreases $`v`$ by at least one and decreases $`p`$ by at most $`b`$. The latter follows since adding these neighbors back to a cover of the remaining tracked pairs covers all currently tracked pairs. Edges obtained by shrinking triples are never tracked. The combined ratio to our bound is at most

```math
          \frac12+2^{-b}(3/2)^{b-1}
             =\frac12+\frac12(3/4)^{b-1}\le1.
```

Initially $`v=\tau_i`$ and $`p=p_i`$. This proves (1).

## A bound with freely chosen weights

Take any real $`w_i`$ satisfying

```math
     0\le w_i\le a_i,\qquad \lambda w_i+w_j\le2
                    \quad\text{for every }i\ne j .              \tag{2}
```

We claim

```math
      \frac{3D}{n}\ge(\log_2 n)\sum_i w_i-O(1).                \tag{3}
```

If $`w_i>0`$, sample a uniform single vertex in part $`i`$. It has entropy $`\log_2(a_i u_i)`$ on the missed sets. The entropy inequality using the **original** family with (1) gives mean size at least $`\log_2(a_i u_i)-(\lambda-1)x_i`$. Each missed set, including those of all other vertices, has size at least $`\tau_i\ge p_i+x_i`$. Give weight $`w_i`$ to the single-vertex estimate and the remaining weight to this universal estimate. This is allowed since $`w_i\le a_i`$. Thus the full mean cost in part $`i`$ is at least

```math
    w_i\log_2 n+(1-w_i)p_i+(1-\lambda w_i)x_i-O(1).
```

The constant is uniform because $`w_i|\log_2 a_i|`$ is bounded for $`0<w_i\le a_i\le1`$. The inequality also holds at zero weight. Use a different mark for each of the $`x_i`$ units. Each takes at most the credit from one unit of $`B`$ or one unit of $`p_j`$ in another part. Indeed $`1-\lambda w_i+1-w_j\ge0`$. Summing and using (1) of [the common estimates](CORE.md) proves (3).

## Optimizing the weights

The maximum sum in (2) is concave as a function of $`(a_1,a_2,a_3)`$. Convex combinations of feasible weights remain feasible at the corresponding convex combination of capacities. At fixed sum $`t`$ of the capacities the minimum is therefore attained at a vertex of the cube slice. At most one coordinate there is strictly between zero and one.

* At $`(t,0,0)`$, $`0\le t\le1`$, take $`(t,0,0)`$.
* At $`(1,b,0)`$, $`0\le b\le1`$, take $`w_2=\min(b,h)`$, $`w_1=\min(1,(2-w_2)/\lambda)`$, $`w_3=0`$. These satisfy (2) since $`w_1\ge w_2`$. The sum attains the least of $`1+b`$, $`2/\lambda+(1-1/\lambda)b`$ and $`2h`$, each an upper bound by (2).
* At $`(1,1,b)`$, $`0\le b\le1`$, take $`(h,h,\min(b,h))`$. Combining both orders of a pair in (2) shows that two weights sum to at most $`2h`$. This gives both upper bounds $`2h+b`$ and $`3h`$.

The values are exactly $`F(t)`$. It follows that $`F(\sum_i a_i)\le3c+O(1/\log n)`$. Since $`c`$ is fixed and we chose the right endpoint at a flat interval, this implies $`\sum_i a_i\le t_c+O_c(1/\log n)`$. This is the desired bound.
