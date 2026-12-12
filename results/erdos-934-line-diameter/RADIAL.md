# Large regular graphs at girth twice the line diameter

[Issue 1357](https://github.com/1337isnot1337/solved-conjectures/issues/1357) · [Erdős 934](https://www.erdosproblems.com/934) · [Limit and bounds](README.md) · [Finite checks](check_radial.py)

**Partial theorem, 12 December 2026.** Let $`t\ge4`$ and $`k=t-1`$. Suppose $`G`$ is a connected finite simple $`d`$-regular graph, $`d\ge2`$, of girth at least $`2t`$ with line graph diameter at most $`t`$. If $`G`$ is nonbipartite, then $`d`$ is even and

```math
d\le 20 k\,3^k\sum_{j=0}^{t} 2^{j\,3^k}.
\tag{1}
```

In particular for each fixed $`t`$, at all sufficiently large degrees such a graph is bipartite, has diameter $`t`$ and has precisely

```math
d\sum_{i=0}^{t-1}(d-1)^i
```

edges. The assertion is conditional on existence. This proves the conjectured upper coefficient one in this class. The bound in (1) is very large. Its purpose is to exclude an unbounded family of degrees.

The [question of Erdős and Nešetřil](https://old.renyi.hu/~p_erdos/1988-27.pdf#page=1) asks for the threshold forcing two distant edges. [Cambie, Cames van Batenburg, de Joannis de Verclos and Kang, Conjecture 4 and Theorems 7 and 10](https://arxiv.org/pdf/2103.11898#page=3) give the modern asymptotic upper question and prove the bound when a cycle of length $`2t+1`$ is forbidden. Here such cycles are allowed. We show how their presence forces a large defect in a trace identity. No distance-regularity, symmetry group or uniformity of the last intersection number is assumed.

This is a written partial result without independent review or Lean verification. The unrestricted upper question for $`t\ge4`$ remains open here. In particular the [product construction](README.md) need not preserve the girth hypothesis.

## 1. The last layer

Write $`q=d-1`$ and $`\Gamma_i(x)`$ for the vertices at distance $`i`$ from $`x`$. Every pair of edges has endpoints at distance at most $`k`$. The girth assumption implies uniqueness of all shortest paths of length less than $`t`$. Two distinct shortest paths of length $`t`$ with the same endpoints are internally disjoint, since otherwise they contain a cycle shorter than $`2t`$.

The graph diameter is at most $`t+1`$ by the edge condition. If $`x,y`$ have distance $`t+1`$, fix a neighbor $`v`$ of $`y`$. For **every** neighbor $`u`$ of $`x`$ the edges $`xu,yv`$ force $`u,v`$ to have distance $`t-1`$. This gives $`d`$ shortest paths of length $`t`$ from $`x`$ to $`v`$. They must enter $`v`$ by different edges, but none can enter from $`y`$. This is impossible. There are nonbacktracking paths of length $`t`$ from every vertex, and each is geodesic by girth. The diameter is therefore $`t`$.

For $`y\in\Gamma_t(x)`$ let $`c(x,y)`$ be the number of shortest paths between them. It counts both the neighbors of $`x`$ closer to $`y`$ and the neighbors of $`y`$ closer to $`x`$. If $`yz`$ is an edge of $`\Gamma_t(x)`$, every neighbor of $`x`$ must be closer to one of $`y,z`$ by the edge condition. None is closer to both, since that would give an odd closed walk of length $`2t-1`$. Thus

```math
c(x,y)+c(x,z)=d.
\tag{2}
```

In fact each summand is $`d/2`$. Join shortest paths from $`x`$ to $`y,z`$ by the edge $`yz`$. This closed walk of length $`2t+1`$ is a cycle, since every shorter odd closed walk is forbidden. It is isometric, since a shorter path replacing a subarc of length at most $`t`$ would give a cycle shorter than $`2t`$. Write its vertices cyclically as $`v_i`$ and put $`c_i=c(v_i,v_{i+t})`$. Applying (2) at each vertex gives $`c_i+c_{i+t+1}=d`$. The step $`t+1`$ runs through all $`2t+1`$ positions, so alternation around this odd cycle forces $`c_i=d/2`$.

A vertex in $`\Gamma_t(x)`$ with no neighbor in that layer has $`c(x,y)=d`$. Consequently the nonisolated vertices in the last layer, denoted by $`T_x`$, form a $`d/2`$-regular induced graph if nonempty. They are exactly the pairs at distance $`t`$ with $`c(x,y)=d/2`$. If $`T_x`$ is empty, the distance layers from $`x`$ give a bipartition, since an edge internal to any earlier layer gives an odd closed walk of length at most $`2t-1`$. Hence in the nonbipartite case $`T_x`$ is nonempty for every $`x`$ and $`d`$ is even.

## 2. Only boundedly many different walk supports

Let $`S`$ be the symmetric zero-one matrix indicating the existence of a walk of length exactly $`k`$, with row support $`S_x`$. Girth shows that $`S_x`$ consists of the layers of index at most $`k`$ congruent to $`k`$ modulo two. Indeed a path of the other parity would give a short odd closed walk, and shorter paths of the correct parity can be padded. No two members of $`S_x`$ are adjacent. The size of every row is

```math
w=\sum_{i=0}^k q^i,
```

by summing the tree layer sizes $`1,d,dq,\ldots,dq^{k-1}`$ on the chosen parity.

For an edge $`xu`$, the disjoint sets $`S_x,S_u`$ cover every edge of $`G`$ in the sense that at least one endpoint belongs to their union. For a shortest connecting path of length at most $`k`$, switch the starting endpoint of $`xu`$ and traverse that edge first if the parity needs to be changed. Pad by even excursions. Thus on each edge in the complement of $`S_x`$, exactly one end belongs to $`S_u`$.

Let $`F_x`$ be the remaining vertices outside $`S_x\cup T_x`$. All neighbors of a vertex in $`F_x`$ belong to $`S_x`$, either by the layer description or by $`c(x,y)=d`$. Moreover, every vertex in $`F_x`$ belongs to $`S_u`$ for **every** neighbor $`u`$ of $`x`$, by reversing those descriptions. For the earlier layers use the fact that the distance from $`x`$ is at most $`k-1`$ and has the opposite parity from $`k`$. The induced graph outside $`S_x`$ thus consists of these isolated vertices and the components on $`T_x`$. In each component on $`T_x`$ the row $`S_u`$ selects precisely one side of a bipartition. Both sides have the same size by regularity. Writing $`n=|V(G)|`$ gives

```math
w=|F_x|+|T_x|/2,\qquad |T_x|=2(n-2w).
\tag{3}
```

Suppose now that $`G`$ is nonbipartite and $`d\ge4`$. Each component on $`T_x`$ is bipartite of degree $`m=d/2`$ and girth at least $`2t`$, so it has at least $`2\sum_{i=0}^{k}(m-1)^i`$ vertices. Expand from both ends of an edge to depth $`k`$, avoiding the starting edge. An identification within a side gives a cycle of length at most $`2k`$, and one across sides a cycle of length at most $`2k+1`$. On the other hand the $`d q^k`$ nonbacktracking paths of length $`t`$ from $`x`$ reach every last-layer vertex at least $`m`$ times. Hence $`|T_x|\le2q^k`$ and the number of its components is at most

```math
(q/(m-1))^k\le 3^k.
\tag{4}
```

Partition the vertices by equality of their rows in $`S`$. All vertices in a class have the same $`S_x`$ and hence the same induced complement, including its isolated vertices. **Even taking neighbors of every vertex of that class together**, the possible neighbor rows are restricted to $`F_x`$ plus one side from each component in (4). The graph on classes in which an edge means that some representatives are adjacent therefore has degree at most $`2^{3^k}`$ and diameter at most $`t`$. Thus

```math
\mathrm{rank}(S)\le\#\{\text{classes}\}
\le R:=\sum_{j=0}^t 2^{j\,3^k}.
\tag{5}
```

## 3. Two incompatible trace estimates

Put $`P=A/d`$ for the simple random walk, with $`A`$ the adjacency matrix, and put $`B=S/w`$. Both matrices are symmetric and stochastic. They commute, since the matrix of walks with no immediate reversal of length $`i`$ equals the distance matrix at $`i`$ for $`i\le k`$, and is a polynomial in $`A`$. For lengths zero, one and two these polynomials are $`I,A,A^2-dI`$, and subsequently the recurrence is $`N_i=A N_{i-1}-qN_{i-2}`$, by subtracting the extensions that reverse the preceding step.

Each entry of $`P^k`$ on the support of $`B`$ is at least $`d^{-k}`$. Subtracting $`S/d^k`$ from each matrix gives two nonnegative symmetric matrices of row sum $`1-w/d^k`$. Thus in operator norm

```math
\|P^k-B\|\le 2(1-w/d^k)
\le 2(1-(1-1/d)^{k-1})\le 2k/d=:\eta.
\tag{6}
```

Use a simultaneous real orthonormal eigenbasis and let $`\lambda,\theta`$ be corresponding eigenvalues of $`P,B`$. They have absolute value at most one and $`|\theta-\lambda^k|\le\eta`$. Write $`e=0`$ for even $`k`$, $`e=1`$ for odd $`k`$. Then

```math
\mathrm{tr}(P^e B)=n/w=\mathrm{tr}(B^2).
\tag{7}
```

Indeed every diagonal position belongs to the support for even $`k`$, every ordered edge for odd $`k`$, and each row of $`B`$ has squared norm $`1/w`$.

Since $`k+e\le 2k-2`$ and both exponents are even, for each eigenpair with $`\theta\ne0`$ we have

```math
\begin{aligned}
(1-\lambda^2)\theta^2
&\le (1-\lambda^2)\lambda^{2k}+2\eta
\\ &\le \lambda^{k+e}-\lambda^{2k}+2\eta
\\ &\le \lambda^e\theta-\theta^2+5\eta .
\end{aligned}
```

At $`\theta=0`$ both the left side and the main term on the right vanish. Hence (5) and (7) give

```math
\mathrm{tr}\big((I-P^2)B^2\big)\le 5 R\eta.
\tag{8}
```

For a column $`x`$, the entries of $`PS`$ on $`S_x,F_x,T_x`$ are respectively $`0,1,1/2`$. The difference between the squared norms of columns $`x`$ of $`S`$ and $`PS`$ is $`|T_x|/4`$ by (3). Their normalized squared norms summed over the columns therefore give

```math
\mathrm{tr}\big((I-P^2)B^2\big)
=\frac{n|T_x|}{4w^2}
\ge\frac{1}{2\cdot3^k}.
\tag{9}
```

Here $`n\ge2w`$, $`|T_x|\ge2(m-1)^k`$, $`w\le2q^k`$ and $`q\le3(m-1)`$. Combining (8) and (9) proves (1), which is automatic for $`d=2`$. In the bipartite case $`T_x`$ is empty and (3) gives precisely $`n=2w`$. The edge count follows from regularity.

## Checks and scope

The [check script](check_radial.py) exercises the layer counts, opposite pairs, support classes and trace identities on even and odd cycles, three symplectic generalized quadrangles and the odd graph at diameter three. These tests are separate from the proof. The trace method uses girth to bound both the number of components and the walk multiplicities. The [earlier general bound](GAP.md) permits short cycles and variable degrees.
