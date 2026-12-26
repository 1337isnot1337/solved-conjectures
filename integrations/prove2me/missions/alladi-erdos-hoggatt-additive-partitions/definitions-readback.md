# Two-colorings and sums of distinct positive integers

Write $`\mathbb{N}=\{0,1,2,\ldots\}`$ and $`\mathbb{N}_{+}=\{1,2,3,\ldots\}`$. Let $S$ be any subset of $\mathbb{N}_{+}$. A coloring is a function $`c\colon\mathbb{N}_{+}\to\{0,1\}`$. It may use just one color.

A coloring $c$ **avoids** $S$ if, for every pair of distinct positive integers $x,y$ with $x+y\in S$, one has $c(x)\ne c(y)$.

The set $S$ is **avoidable** if there exists a coloring that avoids it.

The set $S$ is **saturated for sums** if it is avoidable and, for every positive integer $m>2$ with $m\notin S$, no coloring avoids $`S\cup\{m\}`$.

The set $S$ **has a unique partition** if there exists a coloring $c$ that avoids $S$ such that every coloring $d$ that avoids $S$ satisfies one of the following two conditions.

- For every $n\in\mathbb{N}_{+}$, $d(n)=c(n)$.
- For every $n\in\mathbb{N}_{+}$, $d(n)=1-c(n)$.

Thus the colors may be interchanged globally.

The **closed lengths** of $S$ are the natural numbers $n$ that belong to every set $T\subseteq\mathbb{N}$ satisfying all three conditions below.

1. Both $0$ and $1$ belong to $T$.
2. For every $s\in S$, the number $s-1$ belongs to $T$.
3. For all $a,b\in T$ with $a<b<2a$, the number $2a-b$ belongs to $T$.
