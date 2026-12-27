# Minor classes without the κ-Erdős–Pósa property

This note answers Problem 1.20 of Thilo Krill, [*The Erdős–Pósa property for infinite graphs*](https://arxiv.org/pdf/2411.02561v1#page=5).

## 1. The question and the answer

Graphs are simple and undirected. A graph $`G`$ is a *minor* of a graph $`\Gamma`$ if there are pairwise disjoint, nonempty, connected sets $`V_v\subseteq V(\Gamma)`$ for $`v\in V(G)`$, called *branch sets*, such that $`\Gamma`$ has an edge between $`V_v`$ and $`V_w`$ whenever $`vw`$ is an edge of $`G`$. Branch sets may be infinite. Let $`\mathcal T(G)`$ be the class of graphs that contain $`G`$ as a topological minor, and $`\mathcal M(G)`$ the class of graphs that contain $`G`$ as a minor. So $`\{G\}\subseteq\mathcal T(G)\subseteq\mathcal M(G)`$.

Let $`\kappa`$ be an infinite cardinal. A class $`\mathcal G`$ of graphs has the *$`\kappa`$-EPP* if every graph $`\Gamma`$ either contains $`\kappa`$ disjoint subgraphs that are in $`\mathcal G`$, or has a set $`X`$ of fewer than $`\kappa`$ vertices such that $`\Gamma-X`$ has no subgraph in $`\mathcal G`$. It has the *EPP* if there is $`f:\mathbb N\to\mathbb N`$ such that for all $`k\in\mathbb N`$ every graph $`\Gamma`$ contains $`k`$ disjoint subgraphs that are in $`\mathcal G`$, or has a set $`X`$ of at most $`f(k)`$ vertices such that $`\Gamma-X`$ has no subgraph in $`\mathcal G`$.

Problem 1.20 asks whether there are an uncountable cardinal $`\kappa`$ and a graph $`G`$ such that $`\mathcal T(G)`$ or $`\mathcal M(G)`$ does not have the $`\kappa`$-EPP, and whether such a graph exists for every uncountable $`\kappa`$. Both answers are yes, with the same graph for $`\mathcal T`$ and $`\mathcal M`$. The graph depends on $`\kappa`$.

**Theorem.** For every infinite cardinal $`\kappa`$ there are graphs $`G`$ and $`\Gamma`$ such that

1. $`\Gamma-X`$ contains a copy of $`G`$ for every set $`X`$ of fewer than $`\kappa`$ vertices, and
2. $`\Gamma`$ does not have two disjoint subgraphs that both contain $`G`$ as a minor.

**Corollary.** For this $`G`$, no class $`\mathcal G`$ with $`G\in\mathcal G\subseteq\mathcal M(G)`$ has the $`\kappa`$-EPP or the EPP. This holds for $`\mathcal T(G)`$ and $`\mathcal M(G)`$ in particular.

*Proof of the corollary.* By (1), no set of fewer than $`\kappa`$ vertices meets all subgraphs of $`\Gamma`$ that are in $`\mathcal G`$. By (2), there are no two disjoint ones. So the $`\kappa`$-EPP fails, and no finite value $`f(2)`$ is possible. ∎

## 2. Labels

**Komjáth's theorem.** For every uncountable cardinal $`\mu`$ there are $`2^\mu`$ graphs of size $`\mu`$, none of which is a minor of another. See P. Komjáth, *A note on minors of uncountable graphs*, Math. Proc. Cambridge Philos. Soc. 117 (1995), 7–9, and the shorter proof by [Pitz](https://arxiv.org/pdf/2005.05816).

We need such graphs $`J`$ for which $`J-v`$ is connected for every vertex $`v`$. The following lemma is due to Oporowski and is also used by Krill.

**Lemma 1.** For a graph $`A`$ let $`A^+`$ be obtained from $`A`$ by adding a vertex adjacent to all vertices of $`A`$. If $`A^+`$ is a minor of $`B^+`$, then $`A`$ is a minor of $`B`$.

*Proof.* Let $`a`$ and $`b`$ be the added vertices, and let $`(V_v)`$ be branch sets for $`A^+`$ in $`B^+`$. If $`b`$ is in no $`V_v`$ with $`v\in V(A)`$, then the sets $`V_v`$ with $`v\in V(A)`$ show that $`A`$ is a minor of $`B`$. Otherwise $`b\in V_u`$ for one $`u\in V(A)`$. Put $`W_u=V_a`$ and $`W_v=V_v`$ for the other $`v\in V(A)`$. These sets do not contain $`b`$, and $`W_u`$ is joined by an edge to every other $`W_v`$, because $`a`$ is adjacent to all of $`A`$. So they show that $`A`$ is a minor of $`B`$. ∎

Apply the operation $`A\mapsto A^+`$ twice to each graph in Komjáth's theorem. If one of the resulting graphs $`J`$ loses a vertex, it still has a vertex adjacent to all others. So the following holds.

**Fact 2.** For every uncountable cardinal $`\mu`$ there are $`2^\mu`$ graphs $`J`$ of size $`\mu`$, none of which is a minor of another, such that $`J-v`$ is connected for every $`v\in V(J)`$.

## 3. The construction

Let $`\lambda=\kappa^+`$ and $`\mu=\lambda^+`$.

*The core $`H`$.* Let $`P`$ be a set of size $`\lambda`$, let $`[P]^2`$ be the set of its two-element subsets, and let $`L=P\cup[P]^2`$. We choose $`P`$ disjoint from $`[P]^2`$. Partition $`P`$ into sets $`S_\alpha`$ $`(\alpha\lt\kappa)`$ of size $`\lambda`$. The vertices of $`H`$ are the elements of $`L`$ and further vertices $`t_\alpha`$ $`(\alpha\lt\kappa)`$. The edges are

- $`p\{p,q\}`$ for all distinct $`p,q\in P`$, and
- $`t_\alpha p`$ for all $`\alpha\lt\kappa`$ and $`p\in S_\alpha`$.

So $`H`$ is a subdivided complete graph on $`P`$ together with the vertices $`t_\alpha`$. It has size $`\lambda`$.

*The graph $`G`$.* By Fact 2 there are disjoint graphs $`J_x`$ $`(x\in L)`$ of size $`\mu`$, none of which is a minor of another, such that $`J_x-v`$ is connected for each vertex $`v`$ of $`J_x`$. Take $`H`$ and for each $`x\in L`$ identify $`x`$ with one vertex of $`J_x`$. Let $`G`$ be the resulting graph. The graph $`J_x`$ meets the rest of $`G`$ only in $`x`$.

*The graph $`\Gamma`$.* Let $`G^i`$ $`(i\lt\kappa)`$ be disjoint copies of $`G`$. We write $`v^i`$ and $`J_x^i`$ for the copies of a vertex $`v`$ and of the graph $`J_x`$ in $`G^i`$. Fix an injective map $`\pi:[\kappa]^2\to\kappa`$. For all $`i\lt k\lt\kappa`$ identify

```math
t^i_{\alpha}\ \text{ with }\ t^k_{\alpha}\qquad\text{for }\alpha=\pi(\{i,k\}).
```

Let $`\Gamma`$ be the resulting graph. Since $`\pi`$ is injective, for each $`\alpha`$ at most one pair is identified. So every vertex of $`\Gamma`$ is in at most two of the graphs $`G^i`$, and each $`G^i`$ is still a copy of $`G`$. Let $`T^*`$ be the set of all vertices $`t^i_\alpha`$ of $`\Gamma`$. It has size at most $`\kappa`$. The graphs $`G^i-T^*`$ are pairwise disjoint, and $`\Gamma`$ has no edges between them.

*Proof of (1).* If $`|X|\lt\kappa`$, then $`X`$ meets at most $`2|X|\lt\kappa`$ of the graphs $`G^i`$. Another one is contained in $`\Gamma-X`$. ∎

## 4. Proof of (2)

Let $`(V_v)_{v\in V(G)}`$ be branch sets that show that $`G`$ is a minor of $`\Gamma`$. We will prove:

> **(∗)** There is $`i\lt\kappa`$ such that $`t^i_\alpha\in V_{t_\alpha}`$ for all $`\alpha\lt\kappa`$.

This implies (2). Suppose two disjoint subgraphs of $`\Gamma`$ contain $`G`$ as a minor. Let $`i`$ and $`k`$ be the indices that (∗) gives for them. If $`i=k`$, both contain $`t^i_0`$. If $`i\ne k`$, both contain $`t^i_\alpha=t^k_\alpha`$ for $`\alpha=\pi(\{i,k\})`$. This is a contradiction.

**Claim 1.** For every $`x\in L`$ there is $`i\lt\kappa`$ with $`x^i\in V_x`$.

*Proof.* Let $`C`$ be the set of all vertices $`v^i`$ of $`\Gamma`$ with $`v\in V(H)`$ and $`i\lt\kappa`$. Then $`|C|\le\lambda`$. Each component of $`\Gamma-C`$ is contained in $`J_y^j-y^j`$ for some $`y\in L`$ and $`j\lt\kappa`$, and $`y^j`$ is the only vertex of $`J_y^j`$ with neighbours outside $`J_y^j`$.

We first show:

> **(a)** For every $`x\in L`$ there is $`j\lt\kappa`$ such that $`V_v`$ meets $`J_x^j`$ for every $`v\in V(J_x)`$.

Since $`|J_x|=\mu\gt|C|`$, some $`v_0\in V(J_x)`$ satisfies $`V_{v_0}\cap C=\varnothing`$. So $`V_{v_0}\subseteq V(J_y^j)\setminus\{y^j\}`$ for some $`y`$ and $`j`$. At most one $`v_1\in V(J_x)`$ satisfies $`y^j\in V_{v_1}`$. The graph $`J_x-v_1`$ is connected, or $`J_x`$ if there is no such $`v_1`$. So the union of the sets $`V_v`$ with $`v\in V(J_x)\setminus\{v_1\}`$ is connected. It does not contain $`y^j`$, and it contains $`V_{v_0}`$. Hence it is contained in $`V(J_y^j)\setminus\{y^j\}`$. If $`v_1`$ exists, then $`V_{v_1}`$ contains $`y^j`$, and $`V_{v_1}\cap V(J_y^j)`$ is connected, since a path that leaves $`J_y^j`$ can return only through $`y^j`$. Any edge between $`V_v`$ and $`V_w`$ for distinct $`v,w\in V(J_x)`$ has an end in $`V(J_y^j)\setminus\{y^j\}`$, so it is an edge of $`J_y^j`$. Therefore the sets $`V_v\cap V(J_y^j)`$ show that $`J_x`$ is a minor of $`J_y`$. So $`y=x`$, and (a) follows.

Now let $`x\in L`$, let $`j`$ be as in (a), and suppose $`x^j\notin V_x`$. As $`V_x`$ is connected and meets $`J_x^j`$, it is contained in $`V(J_x^j)\setminus\{x^j\}`$. The vertex $`x`$ has two distinct neighbours $`z,z'\in L`$ in $`H`$. Since $`V_z`$ is joined to $`V_x`$ by an edge, $`V_z`$ meets $`J_x^j`$. By (a) for $`z`$, it also meets $`J_z^k`$ for some $`k`$, and $`J_z^k`$ is disjoint from $`J_x^j`$ because $`z\ne x`$. As $`V_z`$ is connected, it contains $`x^j`$. In the same way $`x^j\in V_{z'}`$. This contradicts $`V_z\cap V_{z'}=\varnothing`$. ∎

For each $`x\in L`$ choose $`i(x)`$ with $`x^{i(x)}\in V_x`$. Let $`B`$ be the set of all $`x\in L`$ with $`V_x\cap T^*\ne\varnothing`$. Then $`|B|\le|T^*|\le\kappa`$. If $`x\in L\setminus B`$, then $`V_x`$ is contained in $`G^{i(x)}-T^*`$. So if $`x,y\in L\setminus B`$ are adjacent in $`H`$, then $`i(x)=i(y)`$.

Let $`P'`$ be the set of all $`p\in P\setminus B`$ such that $`\{p,q\}\notin B`$ for all $`q\in P\setminus\{p\}`$. Each element of $`B`$ excludes at most two elements of $`P`$, so $`|P\setminus P'|\le\kappa`$. For distinct $`p,q\in P'`$ we have $`i(p)=i(\{p,q\})=i(q)`$. Hence there is one $`i\lt\kappa`$ with $`i(p)=i`$ for all $`p\in P'`$. It follows that

```math
p^i\in V_p\quad\text{and}\quad\{p,q\}^i\in V_{\{p,q\}}\qquad\text{for all }p\in P'\text{ and }q\in P\setminus\{p\}. \tag{1}
```

**Claim 2.** $`t^i_\alpha\in V_{t_\alpha}`$ for all $`\alpha\lt\kappa`$.

*Proof.* Since $`|S_\alpha|=\lambda\gt\kappa`$, there are distinct $`p,p'\in P'\cap S_\alpha`$. The neighbours of $`p^i`$ in $`\Gamma`$ that are not in $`J_p^i`$ are $`t^i_\alpha`$ and the vertices $`\{p,q\}^i`$ with $`q\in P\setminus\{p\}`$. By (1) and $`p\notin B`$, none of them is in $`V_p`$. As $`V_p`$ is connected and contains $`p^i`$, we get $`V_p\subseteq V(J_p^i)`$. In the same way $`V_{p'}\subseteq V(J_{p'}^i)`$.

The set $`V_{t_\alpha}`$ does not contain $`p^i`$ and is joined to $`V_p`$ and to $`V_{p'}`$ by edges. If it met $`J_p^i`$, it would be contained in $`V(J_p^i)\setminus\{p^i\}`$. But there are no edges between this set and $`J_{p'}^i`$. So $`V_{t_\alpha}`$ is disjoint from $`J_p^i`$. An edge between $`V_p`$ and $`V_{t_\alpha}`$ therefore leaves $`J_p^i`$, and its end in $`V_p`$ is $`p^i`$. Its other end is $`t^i_\alpha`$ or some $`\{p,q\}^i`$. The latter is in $`V_{\{p,q\}}`$ by (1) and so is not in $`V_{t_\alpha}`$. Hence $`t^i_\alpha\in V_{t_\alpha}`$. ∎

This proves (∗) and the theorem. ∎

## 5. Remarks

- The proof works in ZFC. For $`\kappa=\aleph_0`$ there are simpler examples, such as the ray.
- The graph $`G`$ has size $`\kappa^{++}`$. If $`\kappa`$ is uncountable and $`|G|\lt\kappa`$, then $`\mathcal T(G)`$ and $`\mathcal M(G)`$ do have the $`\kappa`$-EPP. Every graph in one of these classes has a subgraph in the class of size at most $`\max(|G|,\aleph_0)\lt\kappa`$, and disjoint ones can be chosen one after another. We did not optimize the size of $`G`$, and Problem 1.20 does not ask for it.
- Krill's Corollary 1.19 states that $`\mathcal T(T)`$ has the $`\kappa`$-EPP for every tree $`T`$ and every uncountable $`\kappa`$. So $`G`$ cannot be replaced by a tree in the part about $`\mathcal T(G)`$.

## 6. Earlier work

The question, and the graphs $`G`$ without the $`\kappa`$-EPP for subgraph copies, are due to Krill. In the proof of his Theorem 5.2 he also glues $`\kappa`$ copies of one graph so that any two of them share a vertex and no vertex is in more than two of them. There he uses degrees to show that every copy of the graph is one of the given ones. That argument does not apply to minors, because a branch set can pass through several copies. Here most branch sets are confined to one copy by the choice $`|L|\gt\kappa`$, and Komjáth's antichain fixes the position of the branch sets. The use of a minor-antichain of 2-connected graphs as blocks goes back to Oporowski and to Krill's proof of his Theorem 1.12.
