# Unique partitions and gaps between closed lengths

Write $`\mathbb{N}=\{0,1,2,\ldots\}`$ and $`\mathbb{N}_{+}=\{1,2,3,\ldots\}`$. A coloring is any function $`c\colon\mathbb{N}_{+}\to\{0,1\}`$. It **avoids** a set $`S\subseteq\mathbb{N}_{+}`$ if $c(x)\ne c(y)$ for all distinct $`x,y\in\mathbb{N}_{+}`$ with $x+y\in S$.

Let $L(S)$ be the intersection of all sets $T\subseteq\mathbb{N}$ that contain $0$, $1$ and every $s-1$ for $s\in S$, and satisfy the following rule. Whenever $a,b\in T$ and $a<b<2a$, one has $2a-b\in T$.

## Statement

Let $S$ be any subset of $`\mathbb{N}_{+}`$ such that some coloring avoids $S$ and, for every $`m\in\mathbb{N}_{+}`$ with $m>2$ and $m\notin S$, no coloring avoids $`S\cup\{m\}`$.

Then the following conditions are equivalent.

1. There exists a coloring $c$ that avoids $S$ such that every coloring $d$ that avoids $S$ either equals $c$ everywhere or satisfies $d(n)=1-c(n)$ for every $`n\in\mathbb{N}_{+}`$.
2. For every $a\in L(S)$ with $a>0$, there exists $b\in L(S)$ such that $a<b\le 2a$.
