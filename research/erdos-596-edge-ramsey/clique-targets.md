# Finite clique targets in infinitely many edge colors

OpenAI Codex and Cinna Davis · 27 December 2026

**Theorem.** For every integer $`r\ge2`$ and every infinite cardinal $`\lambda`$ there is a graph $`G`$ satisfying

```math
 K_{r+1}\not\subseteq G,\qquad G\to_\lambda K_r .
```

The arrow means that every map $`E(G)\to\lambda`$ has a monochromatic copy of the target. A copy is a subgraph. In ZFC we give an induction from $`r`$ to $`r+1`$, starting with the known triangle case. No bound on the size of the host is asserted. The host can depend on the palette.

For [Erdős Problem 596](https://github.com/1337isnot1337/solved-conjectures/issues/1085) this decides all pairs of finite cliques with target size at least two. If the forbidden clique has size at most that of the target then even the one-color requirement fails. If it is larger then a host exists for each infinite palette. Thus none of these pairs is exceptional. More generally, for a triangle or larger clique target $`K_r`$, any forbidden graph containing $`K_{r+1}`$ can be excluded for every infinite palette.

## 1. The starting point

For the finite-palette problem see [Erdős, 1975, Section III, pp. 184–185](https://www.renyi.hu/~p_erdos/1975-33.pdf#page=2). The paper goes on to ask for a triangle host at a specified cardinality. We do not address that size restriction. [Shelah, Lemma 5.1](https://shelah.logic.at/files/95854/289.pdf#page=22) and [Komjáth and Shelah, Theorem 1](https://shelah.logic.at/files/95711/414.pdf#page=2) give consistency results. The latter treats more general targets.

The case $`r=2`$ takes one edge. For $`r=3`$ use the [infinite-palette construction, Sections 2–4](https://github.com/1337isnot1337/solved-conjectures/blob/fc8f57d5f893407d6981077141ba7301ad2dc907/research/erdos-596-edge-ramsey/WHEELS.md), with the bound on odd cycles in links at least three. A four-clique would give a triangle in a link. That proof extends the [Epoch AI solution of Erdős 595](https://github.com/epoch-research/LeanOpenProblems-results/blob/bc034f995df7176a1a44199f665f936b18ea0d17/runs/bloom68-gpt62astra-attempts/b68p-ep-01-hownocyynwpj07cl/Erdos595.erdos_595/Submission/Fusion.lean#L21-L251). A different proof of the countable-palette triangle result is [Toktatop's](https://github.com/Toktatop/erdos-595/blob/349a97792b26a78e7a50122398dea03cb79250ec/Paper/Erdos595-toktatop.md).

The new step replaces a single address in each later layer by a set of addresses. The colors of the edges from one marked vertex can now depend on the address used at the other end. They will therefore give a coloring of the **edges** of an auxiliary graph. The last vertex of a monochromatic clique there will need one further edge of that color.

**Observation.** Suppose $`T`$ is well-ordered and $`T\to_\nu K_r`$ with $`\nu`$ infinite and $`r\ge3`$. In any $`\nu`$-coloring there is a monochromatic $`r`$-clique whose greatest vertex has an edge of the same color to a still greater vertex. Indeed refine every edge color by the bit saying whether its greater end has any later neighbor in the original color. A clique homogeneous for the refinement exists since $`2\cdot\nu=\nu`$. The edge joining its first two vertices has bit yes by the third vertex. The bit is therefore yes on the edges to the last vertex.

## 2. Building one more level

Assume the theorem for $`r\ge3`$ and all infinite palettes. Fix an infinite $`\lambda`$. Choose a well-ordered set $`I`$ such that the complete graph on $`I`$ arrows $`K_{r+1}`$ in $`\lambda`$ colors. The pair Erdős–Rado theorem gives such an $`I`$. Put $`\nu=\lambda^{|I\times I|}`$. By induction take a well-ordered graph $`T`$ with no $`K_{r+1}`$ and $`T\to_\nu K_r`$. Identify $`T`$ with its vertex set where convenient. Write $`N^+(t)`$ for the neighbors of $`t`$ greater than $`t`$.

Choose an infinite cardinal $`B`$ larger than $`|T|`$ and than the number of functions $`T\times I\to\mathcal P(\lambda)`$. Set

```math
 Z=\mathcal P(B)^I,\qquad N=|B\times T\times Z|.
```

A word $`z\in Z`$ specifies a set of blocks at each layer. Construct $`G`$ in independent layers $`G_k`$ indexed by $`k\in I`$. A prescription at $`k`$ is any subset $`M`$ of the preceding layers for which $`G[M]`$ has a graph homomorphism to $`T`$. Make $`(\lambda^{|M|}\cdot N)^+`$ vertices with earlier neighborhood exactly $`M`$ for each such prescription. These are sets at every step of the transfinite recursion. The graph contains no $`K_{r+2}`$. The earlier neighbors of the latest vertex of such a clique would have to map a clique of size $`r+1`$ to the loopless graph $`T`$.

## 3. The selection for a given coloring

Fix any $`c:E(G)\to\lambda`$. At each $`i`$ choose an injection $`p_i:B\times T\times Z\to G_i`$, then an injection $`e_i:T\to B`$. Write

```math
 v_i(t,z)=p_i(e_i(t),t,z).
```

At stage $`k`$ the earlier selections are fixed. Say an entry $`v_i(t,z)`$ is live at this stage if

```math
 z(j)=e_j[N^+(t)]\quad\text{for every }i<j<k .
```

For each $`b\in B`$ let $`M_b`$ consist of all earlier live entries with $`b\in z(k)`$. It is a valid prescription. Indeed, send $`v_i(t,z)`$ to $`t`$, well-defined by injectivity. At an earlier stage $`j`$ every selected vertex in block $`b'`$ was taken with precisely the earlier neighborhood $`M_{b'}`$ of that stage. Thus adjacency of $`v_i(t,z)`$ and $`v_j(u,y)`$ in $`M_b`$ with $`i<j`$ implies $`e_j(u)\in z(j)`$. Liveness gives $`z(j)=e_j[N^+(t)]`$. It follows that $`u\in N^+(t)`$, as required. No condition at the current coordinate $`k`$ beyond membership of $`b`$ was needed.

For each distinct prescription among the $`M_b`$ choose a group of $`N`$ copies with identical vectors of colors on its earlier neighborhood. There are at most $`\lambda^{|M_b|}`$ such vectors and more than $`\lambda^{|M_b|}\cdot N`$ copies. Use the group to take distinct vertices $`p_k(b,t,z)`$ for all triples using this prescription, enough even if different blocks have the same neighborhood. Write $`s_b:M_b\to\lambda`$ for the selected vector in block $`b`$ at this stage.

Form its table

```math
 S_b(t,i)=\{s_b(v_i(t,z)): z\in Z,\ v_i(t,z)\in M_b\} ,
```

using empty entries when $`i\ge k`$. Some table occurs on at least $`|T|`$ blocks, since otherwise the number of blocks would not reach $`B`$. Choose $`e_k`$ injecting $`T`$ into such blocks. This completes the induction, including at limits. No earlier selection is changed.

## 4. Completing the clique

For each $`t`$ let $`z_t(j)=e_j[N^+(t)]`$ at every index, and mark $`m_i(t)=v_i(t,z_t)`$. These vertices are live at every later stage. For each edge $`tu`$ of $`T`$ with $`t<u`$ define the upper part of a color matrix by

```math
 f_{tu}(i,j)=c(m_i(t)m_j(u))\quad(i<j).
```

The indicated edges exist. Indeed $`m_i(t)`$ belongs to $`M_{e_j(u)}`$ at $`j`$ since $`u\in N^+(t)`$. Its color to **any** selected copy in that block at $`j`$ is the displayed value. Fill the other matrix entries with a fixed default color.

Apply the observation to this edge coloring of $`T`$, which uses at most $`\nu`$ matrices. Obtain $`t_1<\cdots<t_r`$ forming a clique, and $`a>t_r`$ adjacent to $`t_r`$, such that every clique edge and $`t_ra`$ have the same matrix $`f`$. No adjacency from $`a`$ to the other clique vertices is required. Use the choice of $`I`$ to find $`i_1<\cdots<i_r<k`$ with the common color $`d`$ on every upper pair of this submatrix of $`f`$.

The first $`r-1`$ vertices of our desired clique are $`m_{i_j}(t_j)`$ for $`1\le j<r`$. They have all edges of color $`d`$. At layer $`k`$ take the block $`b=e_k(t_r)`$. Those $`r-1`$ marks all belong to $`M_b`$ and send color $`d`$ to every selected copy in the block. To find the remaining two vertices, observe that

```math
 d=f_{t_ra}(i_r,k)\in S_{e_k(a)}(t_r,i_r)
              =S_b(t_r,i_r).
```

The first membership is witnessed by $`m_{i_r}(t_r)`$. The table equality gives $`v_{i_r}(t_r,y)\in M_b`$ of color $`d`$ to any selected copy in block $`b`$ at $`k`$. This new witness is in the original block $`e_{i_r}(t_r)`$ at $`i_r`$. Hence its edges to all first $`r-1`$ marks exist and retain their common color $`d`$. It and one selected copy from block $`b`$ at $`k`$ finish the monochromatic $`K_{r+1}`$.

A mark can belong to many neighborhoods at a fixed stage. All that is used for its color in one block is the incoming vector for that block. The transfer changes just the penultimate vertex of the clique. This is why the last edge of the auxiliary clique needs a further neighbor of its last endpoint, while a common neighbor of the whole clique would be impossible.

This proves the induction. The general finite forbidden and target problem and the question about a countably infinite clique target in [Erdős 1174](https://www.erdosproblems.com/1174) are outside this conclusion.
