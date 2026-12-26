# Threshold subgraphs and the sum of squared degrees

For every $n \in \mathbb{N}$, let $`V=\{0,\ldots,n-1\}`$, with $V=\varnothing$ when $n=0$. Here $\mathbb{N}$ includes zero. All graphs are simple and undirected.

For any graphs $H$ and $G$ on $V$, **$`H`$ is a threshold subgraph of $G$** if and only if $E(H)\subseteq E(G)$ and there exist a weight function $w\colon V\to\mathbb{N}$ and a threshold $t\in\mathbb{N}$ such that

```math
\forall S\subseteq V,\qquad
\bigl(\exists u,v\in S\text{ with }\{u,v\}\in E(H)\bigr)
\quad\Longleftrightarrow\quad
\sum_{x\in S}w(x)>t.
```

The same weights and threshold apply to every subset, including the empty set and singletons. The endpoints of an edge are distinct. Equivalently, a set is independent in $H$ exactly when its weight is at most $t$. Both graphs have the same vertex set. Edges of $G$ may be omitted, and omitted vertices can be represented by isolated vertices of weight zero in $H$.

For any graph $G$ on $V$, its **sum of squared degrees** is the natural number

```math
\sum_{x\in V} \deg_G(x)^2,
\qquad
\deg_G(x)=\left|\{y\in V:\{x,y\}\in E(G)\}\right|.
```

Each vertex contributes once. An empty sum is zero.
