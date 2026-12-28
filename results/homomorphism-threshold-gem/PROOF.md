# The homomorphism threshold of the gem is 2/5

Graphs are finite and simple. A graph is $`H`$-free if it has no subgraph isomorphic to $`H`$. The path on four vertices is $`P_4`$, and the *gem* $`P_4^+`$ is $`P_4`$ with one more vertex joined to all four. The homomorphism threshold $`\delta_{\hom}(H)`$ is the infimum of all $`\alpha\ge0`$ for which there is an $`H`$-free graph $`F`$ such that every $`H`$-free graph $`G`$ with $`\delta(G)\ge\alpha|G|`$ has a homomorphism to $`F`$. In the VC-bounded version $`\delta^{VC}_{\hom}(H)`$ the graph $`F`$ may depend on a number $`d`$, and only graphs $`G`$ of VC-dimension at most $`d`$ are considered. The number $`\alpha`$ has to work for every $`d`$. So $`\delta^{VC}_{\hom}(H)\le\delta_{\hom}(H)`$.

[Gishboliner, Huang and Liu](https://arxiv.org/pdf/2608.24623#page=28) call the gem a basic test case and expect $`\delta_{\hom}(P_4^+)=1/3`$. This value is not correct.

**Theorem.** $`\delta_{\hom}(P_4^+)=\delta^{VC}_{\hom}(P_4^+)=\dfrac25`$.

The second equality is one case of the second part of [Problem 3.5 of Huang and Liu](https://arxiv.org/pdf/2610.39759#page=12), which asks for $`\delta^{VC}_{\hom}(H)`$ for graphs beyond cliques. The chromatic threshold of the gem is $`1/3`$ by the [theorem of Allen, Böttcher, Griffiths, Kohayakawa and Morris](https://arxiv.org/abs/1108.1746): it is near-bipartite and not near-acyclic. So the gem separates the two thresholds.

A graph $`G`$ is gem-free if and only if no neighbourhood $`N(v)`$ contains a $`P_4`$. This is used all the time, together with the following fact.

**Lemma 1.** Every component of a $`P_4`$-free graph is a star (possibly a single vertex or a single edge) or a triangle. So a $`P_4`$-free graph has at most as many edges as vertices, and if a component contains a closed walk of odd length, then it is a triangle and the walk visits all three of its vertices.

*Proof.* A connected graph with a cycle of length at least 4 contains $`P_4`$, and so does a connected graph with a triangle and a further vertex. A tree without $`P_4`$ is a star. A closed walk that misses a vertex of a triangle uses only one edge and has even length. $`\square`$

## The upper bound

Let $`0<\varepsilon<1/10`$. We show that every gem-free graph $`G`$ on $`n`$ vertices with $`\delta(G)\ge(\frac25+\varepsilon)n`$ and $`n\ge n_0(\varepsilon)`$ is 4-colourable. This gives $`\delta_{\hom}(P_4^+)\le\frac25+\varepsilon`$: the disjoint union of $`K_4`$ and of all gem-free graphs on fewer than $`n_0`$ vertices is gem-free, since the gem is connected and has five vertices, and all graphs $`G`$ in question have a homomorphism to it.

Put $`\eta=\varepsilon`$ and $`\beta=\varepsilon^2/10`$, and let $`n`$ be large.

*Step 1. $`G`$ becomes bipartite after the deletion of at most $`\beta n^2`$ edges.* By Lemma 1 each neighbourhood spans at most $`n`$ edges, so $`G`$ has at most $`n^2/3`$ triangles. Let $`\gamma>0`$ with $`3\sqrt\gamma\le\beta`$. By the triangle removal lemma, for large $`n`$ we can delete at most $`\gamma n^2`$ edges and obtain a triangle-free graph. At most $`2\sqrt\gamma n`$ vertices lose more than $`\sqrt\gamma n`$ edges. Delete these vertices too. The remaining graph has minimum degree at least $`(\frac25+\varepsilon-3\sqrt\gamma)n>\frac25n`$, so it is bipartite by the [Andrásfai–Erdős–Sós theorem](https://doi.org/10.1016/0012-365X(74)90133-2). In total at most $`\gamma n^2+2\sqrt\gamma n^2\le\beta n^2`$ edges are lost.

*Step 2. A maximum cut.* Let $`A\cup B`$ be a partition of $`V(G)`$ with as many edges between $`A`$ and $`B`$ as possible. Then $`e(A)+e(B)\le\beta n^2`$. Each $`v\in A`$ has $`|N_A(v)|\le|N_B(v)|`$, and the same holds with $`A`$ and $`B`$ exchanged. Say $`|A|\ge n/2`$. Some vertex of $`A`$ has at most $`4\beta n`$ neighbours in $`A`$, so $`|B|\ge(\frac25+\varepsilon-4\beta)n\ge\frac25n`$. Then some vertex of $`B`$ has at most $`5\beta n`$ neighbours in $`B`$, so $`|A|\ge(\frac25+\varepsilon-5\beta)n`$. Hence

```math
|A|,|B|\le\left(\tfrac35-\varepsilon+5\beta\right)n. \tag{1}
```

*Step 3. Every vertex has fewer than $`\eta n`$ neighbours in its own part.* Suppose that $`v\in A`$ has $`x\ge\eta n`$ neighbours in $`A`$. Let $`X=N_A(v)`$ and $`Y=N_B(v)`$, so $`y=|Y|\ge x`$. By Lemma 1 there are at most $`n`$ edges between $`X`$ and $`Y`$. Count the edges between $`X`$ and $`B\setminus Y`$:

```math
x\,(|B|-y)\ \ge\ x\left(\tfrac25+\varepsilon\right)n-2e(A)-n .
```

So $`|B|\ge y+(\frac25+\varepsilon)n-\frac{2\beta}{\eta}n-\frac1\eta`$. Counting the edges between $`Y`$ and $`A\setminus X`$ in the same way gives $`|A|\ge x+(\frac25+\varepsilon)n-\frac{2\beta}\eta n-\frac1\eta`$. Now $`x+y=d(v)\ge(\frac25+\varepsilon)n`$, and the sum of both inequalities is

```math
n\ \ge\ \left(\tfrac65+3\varepsilon-\tfrac{4\beta}\eta\right)n-\tfrac2\eta ,
```

which is false for large $`n`$ because $`4\beta/\eta<\varepsilon`$. The case $`v\in B`$ is the same.

*Step 4. $`G[A]`$ and $`G[B]`$ have maximum degree at most 1.* Suppose that $`v\in A`$ has two neighbours $`u,u'\in A`$. By Step 3 each of $`v,u,u'`$ has at least $`(\frac25+\varepsilon-\eta)n`$ neighbours in $`B`$. By (1) the number of common neighbours of all three in $`B`$ is at least

```math
3\left(\tfrac25+\varepsilon-\eta\right)n-2\left(\tfrac35-\varepsilon+5\beta\right)n=(5\varepsilon-3\eta-10\beta)n=(2\varepsilon-\varepsilon^2)n\ge2 .
```

Let $`b,b'`$ be two of them. Then $`u\,b\,u'\,b'`$ is a path in $`N(v)`$, a contradiction. The same argument works in $`B`$.

So $`G[A]`$ and $`G[B]`$ are bipartite and $`G`$ is 4-colourable. $`\square`$

## The lower bound

**Proposition 2.** For all positive integers $`k`$ and $`N`$ there is a gem-free graph $`G=G_{k,N}`$ with $`5kN+180k`$ vertices, minimum degree at least $`2kN`$ and VC-dimension at most 10 that has no homomorphism to a gem-free graph on fewer than $`3k`$ vertices.

For fixed $`k`$ and $`N\to\infty`$ the ratio of minimum degree and order tends to $`2/5`$. So for $`\alpha<2/5`$ no gem-free graph $`F`$ can serve in the definition of $`\delta_{\hom}`$, nor in that of $`\delta^{VC}_{\hom}`$ with $`d=10`$: take $`3k>|F|`$. Together with the upper bound this proves the Theorem.

*The graph.* It has the following vertices and edges.

- $`B=\mathbb Z_{3k}\times\{1,\dots,N\}`$. The first coordinate of $`b\in B`$ is its *type*. The set $`B`$ is independent.
- $`A`$ is an independent set of size $`2kN`$. All edges between $`A`$ and $`B`$ are present.
- For $`\theta\in\{0,\dots,k-1\}`$ let $`I^\theta_r=\{\theta+rk,\theta+rk+1,\dots,\theta+rk+k-1\}\subset\mathbb Z_{3k}`$ for $`r\in\{0,1,2\}`$. These three arcs partition $`\mathbb Z_{3k}`$. For $`\theta`$ and $`j\in\{1,2\}`$ take a 9-cycle $`C^{\theta,j}=v_0v_1\dots v_8`$. Join $`v_i`$ to all $`b\in B`$ whose type is *not* in $`I^\theta_{i\bmod3}`$. Let $`V`$ be the set of all $`18k`$ vertices of these cycles.
- For each $`\theta`$, each edge $`e`$ of $`C^{\theta,1}`$ and each edge $`e'`$ of $`C^{\theta,2}`$ take two adjacent vertices $`y=y_{\theta,e,e'}`$ and $`z=z_{\theta,e,e'}`$. Join $`y`$ to both ends of $`e`$, join $`z`$ to both ends of $`e'`$, and join both to all of $`A`$. These are $`162k`$ vertices. Let $`Y`$ be the set of all vertices $`y`$ and $`Z`$ the set of all vertices $`z`$.

There are no other edges. The number of vertices is $`3kN+2kN+18k+162k`$. Vertices of $`B`$, $`Y`$ and $`Z`$ are adjacent to all of $`A`$, vertices of $`A`$ to all of $`B`$, and each vertex of $`V`$ is adjacent to the $`2kN`$ vertices of $`B`$ with a type in two of the three arcs. So the minimum degree is at least $`2kN`$.

*$`G`$ is gem-free.* We go through the neighbourhoods.

- $`a\in A`$: $`N(a)=B\cup Y\cup Z`$. The only edges inside are the edges $`yz`$, which form a matching.
- $`b\in B`$ of type $`x`$: $`N(b)=A\cup\{v\in V: v\sim b\}`$, and there are no edges between $`A`$ and $`V`$. In each cycle $`C^{\theta,j}`$ the vertices adjacent to $`b`$ are those $`v_i`$ with $`i\not\equiv r\pmod 3`$, where $`x\in I^\theta_r`$. As $`3`$ divides $`9`$, they span three disjoint edges. So $`N(b)`$ spans a matching.
- $`v_i\in V`$: the neighbourhood consists of $`v_{i-1}`$, $`v_{i+1}`$, vertices of $`B`$ with a type outside $`I^\theta_{i\bmod 3}`$, and vertices of $`Y`$ (if $`j=1`$) or $`Z`$ (if $`j=2`$) that belong to the edges $`v_{i-1}v_i`$ and $`v_iv_{i+1}`$. The vertices $`v_{i-1}`$ and $`v_{i+1}`$ are not adjacent, and all edges inside the neighbourhood contain one of them. No other vertex of the neighbourhood is adjacent to both: a vertex of $`B`$ adjacent to $`v_{i-1},v_i,v_{i+1}`$ would have a type in none of the three arcs, and a vertex of $`Y\cup Z`$ is adjacent to only two vertices of $`V`$. So the neighbourhood spans two disjoint stars.
- $`y_{\theta,e,e'}`$: the neighbourhood is $`A\cup e\cup\{z\}`$, where $`z=z_{\theta,e,e'}`$ is adjacent to all of $`A`$ and to neither end of $`e`$. It spans a star and a disjoint edge. The same holds for vertices of $`Z`$.

None of these contains a $`P_4`$.

*There is no small gem-free image.* Let $`\varphi:G\to F`$ be a homomorphism to a gem-free graph $`F`$ with $`|F|<3k`$. There are two types $`x\ne x'`$ and vertices $`b,b'\in B`$ of these types with $`\varphi(b)=\varphi(b')=:\beta`$.

Some $`\theta`$ has $`x`$ and $`x'`$ in different arcs. To see this, let $`\theta\equiv x+1\pmod k`$. Then the arc containing $`x`$ ends at $`x`$. If it contains $`x'`$, then $`x=x'+d`$ with $`1\le d\le k-1`$, and for $`\theta\equiv x'+1\pmod k`$ the arc containing $`x'`$ ends at $`x'`$ and does not contain $`x`$.

Fix this $`\theta`$. Each vertex $`v_i`$ of $`C^{\theta,1}`$ and of $`C^{\theta,2}`$ is adjacent to $`b`$ or to $`b'`$, because only the types in one arc are excluded. So $`\varphi(v_i)`$ is adjacent to $`\beta`$. The graph $`F[N(\beta)]`$ is $`P_4`$-free, and it contains the closed walk $`\varphi(v_0)\varphi(v_1)\dots\varphi(v_8)`$ of length 9 for each of the two cycles. By Lemma 1 this walk visits all vertices of a triangle that is a component of $`F[N(\beta)]`$.

Fix one vertex $`a\in A`$.

*Claim.* For each $`j\in\{1,2\}`$ there is an edge $`e_j`$ of $`C^{\theta,j}`$ such that every vertex $`w`$ of $`G`$ that is adjacent to $`a`$ and to both ends of $`e_j`$ has $`\varphi(w)=\beta`$.

*Proof.* Let $`\alpha=\varphi(a)`$. Since $`a\sim b`$, we have $`\alpha\in N(\beta)`$. The vertices of $`C^{\theta,j}`$ with image $`\alpha`$ are independent, so there are at most 4 of them and they meet at most 8 of the 9 edges. Let $`e_j`$ be an edge that they do not meet, let $`f,f'`$ be the images of its ends, and let $`f''`$ be the third vertex of the triangle $`T=\{f,f',f''\}`$. So $`\alpha\notin\{f,f'\}`$. Let $`w`$ be as in the Claim and let $`\omega=\varphi(w)`$. Then $`\omega`$ is adjacent to $`\alpha`$, $`f`$ and $`f'`$. Suppose that $`\omega\ne\beta`$.

If $`\omega=f''`$, then $`\alpha`$ is a neighbour of $`f''`$ in $`N(\beta)`$. As $`T`$ is a component of $`F[N(\beta)]`$, we get $`\alpha\in T\setminus\{f''\}=\{f,f'\}`$, a contradiction.

If $`\omega\ne f''`$, then $`\omega,f',f'',\beta`$ are four different vertices in $`N(f)`$ with $`\omega\sim f'\sim f''\sim\beta`$. This is a $`P_4`$ in $`N(f)`$, a contradiction. $`\square`$

Apply the Claim to $`y=y_{\theta,e_1,e_2}`$ with $`j=1`$ and to $`z=z_{\theta,e_1,e_2}`$ with $`j=2`$. Both are adjacent to $`a`$. So $`\varphi(y)=\varphi(z)=\beta`$. But $`y`$ and $`z`$ are adjacent, a contradiction.

*VC-dimension.* The VC-dimension of $`G`$ is the largest size of a set $`S`$ of vertices that is shattered, which means that all subsets of $`S`$ have the form $`S\cap N(w)`$ with $`w\in V(G)`$. Subsets of shattered sets are shattered. So it is enough to bound shattered subsets of $`A`$, $`B`$, $`Y\cup Z`$ and $`V`$.

- In $`A`$: each neighbourhood contains all or nothing of $`A`$, so at most 1.
- In $`B`$: the traces are $`\emptyset`$, $`B`$ and sets defined by the complement of an arc of $`\mathbb Z_{3k}`$. Vertices of the same type are not separated. Of four different types in cyclic order, no arc contains exactly the first and the third, and no arc contains exactly the second and the fourth. So at most 3.
- In $`Y\cup Z`$: let $`S`$ be shattered with three elements. A subset with exactly two elements can only be the trace of a vertex of $`V`$, since vertices of $`A`$ see everything, vertices of $`Y\cup Z`$ see one vertex and vertices of $`B`$ none. So any two elements of $`S`$ belong to the same side of the same $`\theta`$, and they come from edges $`e_1,e_2,e_3`$ of one 9-cycle such that any two of them have a common vertex that is not on the third. In particular the three edges are different: if $`e_1=e_2`$, then the common vertex of $`e_1`$ and $`e_3`$ lies on $`e_2`$. Three such edges form a triangle, which is impossible. So at most 2.
- In $`V`$: let $`S`$ be shattered with $`s`$ elements. When $`x`$ goes once around $`\mathbb Z_{3k}`$, the trace of a vertex of type $`x`$ on $`S`$ changes at most $`2s`$ times, so vertices of $`B`$ have at most $`2s`$ different traces. All other vertices have at most two neighbours in $`V`$, which gives at most $`1+s+\binom s2`$ traces. So $`2^s\le1+3s+\binom s2`$ and $`s\le4`$.

Hence the VC-dimension is at most $`1+3+2+4=10`$. $`\square`$

## Remarks

1. The program [check_host.py](check_host.py) builds the graphs for $`(k,N)\in\{(1,1),(1,2),(2,1),(2,2),(3,1)\}`$. It confirms that they are gem-free with the stated minimum degree and that for $`k\ge2`$ they are not 4-colourable. This agrees with Proposition 2, by which they have no homomorphism to $`K_4`$ as soon as $`3k>4`$. The proof does not depend on the program.
2. The upper bound proof shows more: for each $`\varepsilon>0`$ every large gem-free graph with $`\delta(G)\ge(\frac25+\varepsilon)|G|`$ is 4-colourable.
3. The wheel $`K_{1,2,2}`$ contains the gem and has the same threshold $`2/5`$ by Theorem 1.1 of [Gishboliner, Huang and Liu](https://arxiv.org/abs/2608.24623).
