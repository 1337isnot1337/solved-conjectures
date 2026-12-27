# An edge-critical tree whose triple expansion exceeds the cover bound

OpenAI Codex and Cinna Davis

[Liu, Song and Yuan, remark after Theorem 1.2](https://arxiv.org/pdf/2310.01736v2#page=3) ask whether their exact Turán number for triple expansions of strongly edge-critical trees extends to edge-critical trees. The answer is **no**.

For a graph $`F`$, write $`\tau(F)`$ for the minimum size of a vertex cover and
```math
 \sigma(F)=\min_{I\text{ independent in }F}\bigl(|I|+|E(F-I)|\bigr).
```
The expansion $`F^3`$ replaces each edge $`xy`$ by a triple $`\{x,y,z_{xy}\}`$. The added vertices are all distinct and lie outside $`V(F)`$. The Turán number $`\mathop{\mathrm{ex}}(n,F^3)`$ is the maximum number of triples on $`n`$ vertices containing no copy of this expansion.

**Theorem.** Let $`T`$ consist of a path $`u,a,b,v`$ with five new leaves attached to each of $`u`$ and $`v`$. Then $`\tau(T)=\sigma(T)=3`$ and $`\sigma(T-ab)=2`$. For every $`n\ge21`$,
```math
 \mathop{\mathrm{ex}}(n,T^3)
 \ge \binom n3-\binom{n-2}3+3(n-20).
```

**Proof.** A vertex cover must meet three disjoint edges, namely $`ab`$ and one pendant edge at each end. Also $`\tau(F)\le\sigma(F)`$ for every graph, since we can add one endpoint of each remaining edge to $`I`$. Taking $`I=\{u,v\}`$ leaves just $`ab`$, proving both equalities at three. After deleting $`ab`$, the two centers form an independent cover, and the two disjoint pendant edges still require two vertices. This proves edge-criticality in the sense of the question. Each color class of this connected tree has seven vertices, so it has no independent cover of size three.

Partition the $`n`$ vertices into $`W,Z,Y`$ with $`|W|=2`$, $`|Z|=6`$ and $`|Y|=n-8`$. Form a triple system $`H`$ with the following two types of edges.

* Take all triples in $`W\cup Y`$ meeting $`W`$.
* Take all triples with two vertices in $`Z`$ and one in $`Y`$.

In a copy of $`T^3`$, the six triples at either center give six disjoint pairs when we remove that center. We show that only vertices of $`W`$ can have such a matching in their link.

* At $`z\in Z`$, each link pair uses one of the five other vertices of $`Z`$.
* At $`y\in Y`$, each link pair meets $`W`$ or lies in $`Z`$. A matching contains at most two pairs of the first kind and three of the second.

Consequently the images of $`u,v`$ would exhaust $`W`$. The triples for $`ua`$ and $`bv`$ must be of the first type, so the distinct images of $`a,b`$ both lie in $`Y`$. The triple for $`ab`$ must avoid $`W`$, since the expansion uses a new vertex on that edge. But every triple of $`H`$ avoiding $`W`$ contains only one vertex of $`Y`$. This contradiction shows that $`H`$ is $`T^3`$-free.

There are $`2\binom{n-8}{2}+(n-8)=(n-8)^2`$ triples of the first type and $`15(n-8)`$ of the second. Thus
```math
 |H|=(n-8)^2+15(n-8)=(n-2)^2+3(n-20).
```
The proposed value is the number of triples meeting a fixed $`(\sigma(T)-1)`$-set, here $`\binom n3-\binom{n-2}3=(n-2)^2`$. The excess is positive for every $`n\ge21`$. ∎

The construction gives a lower bound. The exact maximum for this particular tree is a separate question.
