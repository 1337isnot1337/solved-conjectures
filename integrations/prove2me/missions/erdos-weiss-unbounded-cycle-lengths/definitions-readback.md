# Sequences, permutation cost and selected products

Write $`\mathbb N=\{0,1,2,\ldots\}`$. Let $`a=(a_i)_{i\in\mathbb N}`$ and $`x=(x_i)_{i\in\mathbb N}`$ be arbitrary sequences in $[0,\infty)$. Products are formed in the finite nonnegative reals. Each sum below takes its terms in the extended nonnegative reals $[0,+\infty]$ and equals the supremum of the finite subsums.

## Strict pairs

The pair $(a,x)$ is strict if and only if all three conditions hold.

* For every $i\in\mathbb N$, both $a_i>0$ and $x_i>0$.
* For all $i,j\in\mathbb N$ with $i<j$, one has $`a_i<a_j`$ and $`x_i>x_j`$.
* As $i\to\infty$, one has $a_i\to+\infty$ and $x_i\to 0$.

## Cost

For every permutation $\sigma$ of $\mathbb N$ (a bijection of $\mathbb N$ onto itself), define

```math
C_{a,x}(\sigma)=\sum_{i=0}^{\infty} a_i x_{\sigma(i)}.
```

## Divergent sum of products tending to zero

The pair $(a,x)$ has this property if and only if there exist two maps $n,m\colon\mathbb N\to\mathbb N$ such that $n(k)<n(\ell)$ and $m(k)<m(\ell)$ for every $k<\ell$ in $\mathbb N$, and

```math
\lim_{k\to\infty} a_{n(k)}x_{m(k)}=0
\qquad\text{and}\qquad
\sum_{k=0}^{\infty} a_{n(k)}x_{m(k)}=+\infty.
```

Both the cost and the last property are defined for every pair of sequences as above, whether or not the pair is strict.
