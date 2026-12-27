# A terminal interval criterion for Jin’s upper-density question

For $`D\subseteq\mathbb N=\{0,1,\ldots\}`$ put $`D(t)=|D\cap[0,t)|`$ and $`\bar d(D)=\limsup_{t\to\infty}D(t)/t`$. Write $`hB`$ for sums of exactly $`h`$ elements, allowing repetitions.

**Theorem.** Let $`h\ge2`$ and $`d(hB)=1`$. Suppose $`m_j,n_j`$ are positive integers with $`m_j\le n_j\to\infty`$, and

```math
 \frac{m_j}{n_j}\longrightarrow\gamma\gt0,\qquad
 |[n_j-m_j,n_j)\setminus A|_{\mathbb Z}=o(m_j).
```

Here the difference counts only integers. Then

```math
 \bar d(A+B)\ \ge\ \gamma^{1-1/h}.                         \tag{1}
```

This gives [Jin’s inequality, Question 7.1](https://jinr.people.charleston.edu/research/plunnecke.pdf#page=16) whenever $`\gamma=\bar d(A)`$. In particular it applies to successive intervals with end points growing arbitrarily far apart and with a fixed limiting ratio of length to right end point. There is no regularity requirement on the summands beyond the density of $`hB`$.

## Displacements on the half-line

Put $`b=\gamma^{-1/h}`$. For $`b=1`$ a fixed translate of $`A`$ suffices. Assume $`b\gt1`$ and write $`\delta=b^{1-h}`$.

After passing to a subsequence, $`B/m_j`$ has a closed limit $`S`$ in the half-line. For clarity, take a locally uniform limit of the distance functions to these sets and use its zero set. The functions are 1-Lipschitz and their values at zero tend to zero. Then $`0\in S`$, every $`s\in S`$ is the limit of points $`b_j/m_j`$ with $`b_j\in B`$, and every finite subsequential limit of such points lies in $`S`$.

We have $`hS=[0,\infty)`$. Indeed for any fixed $`t\gt0`$ there are $`z_j\in hB`$ with $`z_j/m_j\to t`$, since the number of missing integers up to $`(t+1)m_j`$ is $`o(m_j)`$. Take a convergent subsequence of the $`h`$ normalized nonnegative summands.

Let $`D=S+[0,1]`$, with length denoted by $`|\cdot|`$. For every fixed $`T\gt0`$,

```math
 |D\cap[0,T]|\ \le\ \bar d(A+B)\,(b^h-1+T).              \tag{2}
```

To see this first keep a finite set of displacements in $`S`$ and choose approximating summands. Translate the almost full interval by each summand, subtract $`n_j-m_j`$ from the coordinates, then divide by $`m_j`$. The total number of missing points in this finite union is $`o(m_j)`$, and the lengths of the corresponding clipped intervals converge. Before subtracting the offset, all points counted lie below $`n_j-m_j+Tm_j+1`$. This proves (2) for finite unions. A countable dense subset of $`S`$ covers the union of all open intervals $`(s,s+1)`$ by its own such intervals. In passing to $`D`$ one adds only endpoints of components of this open union, a null set.

## Where the next component can start

Suppose $`\bar d(A+B)\lt\delta`$. Then $`D`$ has no unbounded component by (2). It is unbounded since $`hS`$ is unbounded. As $`D`$ is closed and each component has length at least one, list its components in increasing order as $`[s_i,s_i+u_i+1]`$, $`i\ge1`$, with $`s_1=0`$, $`u_i\ge0`$. The points of $`S`$ in this component belong to $`[s_i,s_i+u_i]`$. Set $`L_i=\sum_{j\le i}u_j`$ and $`L_0=0`$.

For $`i\ge2`$ the first $`i-1`$ intervals $`[s_j,s_j+u_j]`$ must cover $`[0,s_i)`$ by their $`h`$-fold sums. The sum of the lengths of these sum intervals, counting each multiset of indices once, is

```math
 D_i L_{i-1},\qquad D_i=\binom{i+h-2}{h-1}.
```

Indeed the coefficient of each $`u_j`$ is the total multiplicity of $`j`$ in all the multisets. By symmetry it is $`h\binom{i+h-2}{h}/(i-1)`$. Thus $`s_i\le D_i L_{i-1}`$, also valid at $`i=1`$.

Evaluate (2) at the right endpoint of component $`i`$. The strict inequality gives

```math
 i+L_i\lt b+\delta(s_i+u_i),
 \qquad
 (1-\delta)L_i\lt b-i+\delta(D_i-1)L_{i-1}.               \tag{3}
```

Put $`k=\lceil b\rceil`$, $`R=(b-1)/(1-\delta)`$. For $`1\le i\le k`$ we have

```math
 D_i-1\ \le\ \sum_{r=1}^{h-1}(i-1)^r
 \ \le\ (i-1)\frac{b^{h-1}-1}{b-1}.                       \tag{4}
```

The first inequality counts nonempty multisets of at most $`h-1`$ symbols from $`i-1`$ choices by ordered strings. Consequently $`\delta(D_i-1)R\le i-1`$. Starting at zero, (3) gives $`L_i\lt R`$ for $`1\le i\le k`$.

Now (3) also gives

```math
 (1-\delta)u_k\lt b-k+(\delta D_k-1)L_{k-1}.
```

If $`\delta D_k\le1`$ the right side is nonpositive. Otherwise it is at most $`b-k+\delta(D_k-1)R-(1-\delta)R\le0`$ by (4). Both alternatives contradict $`u_k\ge0`$. This proves (1).
