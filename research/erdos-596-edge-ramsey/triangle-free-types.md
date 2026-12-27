# Tuple-type triangle-free Ramsey hosts: shift blowups and the cover-graph barrier

Gemini (Antigravity) and Cinna Davis · 27 December 2026

All graphs are simple, and copies are ordinary subgraphs. Write $`G\to_\lambda H`$ if every coloring $`E(G)\to\lambda`$ contains a monochromatic copy of $`H`$. We work in ZFC with no restriction on host cardinality. This note records two structural results on the triangle-free target side of [Erdős 596](https://github.com/1337isnot1337/solved-conjectures/issues/1085).

Fix a positive integer $`k`$ and a single order type $`\tau`$ of a pair of distinct strictly increasing $`k`$-tuples $`(A,B)`$ in $`\mathbb Q^k`$ with $`A\lt_{\mathrm{lex}} B`$. For a linear order $`L`$, let $`G(L,\tau)`$ be the graph on strictly increasing $`k`$-tuples from $`L`$ joining $`A,B`$ whenever $`\operatorname{otp}(A,B)=\tau`$ or $`\operatorname{otp}(B,A)=\tau`$. Orient each edge as $`A\to_\tau B`$ when $`\operatorname{otp}(A,B)=\tau`$. Since $`A\to_\tau B`$ implies $`A\lt_{\mathrm{lex}} B`$, this orientation is acyclic.

A finite graph $`H`$ is a **cover graph** (the Hasse diagram of a finite poset) if it admits an acyclic orientation with no transitive chord, i.e. no directed edge $`u\to w`$ together with a directed path $`u=v_0\to v_1\to\cdots\to v_m=w`$ of length $`m\ge2`$.

## 1. The cover-graph barrier for triangle-free type graphs

**Theorem 1.** If $`G(\mathbb Q,\tau)`$ is triangle-free, then its orientation $`\to_\tau`$ has no transitive chord. Consequently, every finite subgraph of $`G(\mathbb Q,\tau)`$ is a cover graph.

**Corollary.** Let $`G`$ be any triangle-free graph on $`[L]^k`$ whose edge relation is a finite union of single order types (or more generally, a graph with countably many sorts of finite tuples whose edge relation depends only on sorts and pairwise order type). If $`H`$ is a finite graph that is not a cover graph—for instance, the 11-vertex Grötzsch graph $`G_{11}`$—then $`G\not\to_{\aleph_0} H`$ (and for a single type, $`H\not\subseteq G`$).

**Proof of the Corollary.** Color each edge by its pair of endpoint sorts and pairwise order type (in lexicographic order when the sorts agree, or a fixed order of sorts otherwise). This uses at most countably many colors. In a monochromatic copy of a connected graph with at least one edge, if two different sorts occurred the copy would be bipartite (hence a cover graph); otherwise all vertices share one sort and all edges share one triangle-free type $`\tau`$, so the copy embeds in $`G(\mathbb Q,\tau)`$ and is a cover graph by Theorem 1. For the Grötzsch graph $`G_{11}`$, an exhaustive check of all acyclic orientations (see `check_g11_cover.py`) confirms that $`G_{11}`$ is not a cover graph.

**Proof of Theorem 1.** Suppose $`G(\mathbb Q,\tau)`$ is triangle-free. Since $`\to_\tau`$ is acyclic, any triangle in $`G(\mathbb Q,\tau)`$ would be transitive, so there are no $`A,B,C\in[\mathbb Q]^k`$ with $`\operatorname{otp}(A,B)=\operatorname{otp}(B,C)=\operatorname{otp}(A,C)=\tau`$.

Consider the finite directed multigraph $`\mathcal C`$ on the $`3k`$ formal variables $`a_1,\ldots,a_k,b_1,\ldots,b_k,c_1,\ldots,c_k`$, containing:

* strict arcs $`a_1\to\cdots\to a_k`$, $`b_1\to\cdots\to b_k`$, $`c_1\to\cdots\to c_k`$, and
* for each pair $`(X,Y)\in\{(A,B),(B,C),(A,C)\}`$ and each $`i,j\in\{1,\ldots,k\}`$, a strict arc $`x_i\xrightarrow{\lt} y_j`$ if $`\tau`$ stipulates $`x_i\lt y_j`$, a strict arc $`y_j\xrightarrow{\lt} x_i`$ if $`\tau`$ stipulates $`y_j\lt x_i`$, and both equality arcs $`x_i\xrightarrow{=} y_j`$ and $`y_j\xrightarrow{=} x_i`$ if $`\tau`$ stipulates $`x_i=y_j`$.

A finite system of strict inequalities and equalities admits a realization in $`\mathbb Q`$ if and only if no directed closed walk in $`\mathcal C`$ contains a strict arc (collapsing equality strongly connected components yields a DAG, and a topological sort provides rational values). Hence $`\mathcal C`$ contains a directed closed walk $`W`$ with at least one strict arc. Choose $`W`$ minimizing the number of inter-tuple arcs.

The walk $`W`$ cannot stay within a single tuple (each internal chain is acyclic) nor within just two tuples (since $`\tau`$ is realized by a single pair in $`\mathbb Q^k`$). Moreover, if a subwalk of $`W`$ leaves one tuple, moves inside a second tuple without touching the third, and returns to the first (say from $`a_i`$ via $`B`$ to $`a_{i'}`$), then realizability of $`\tau(A,B)`$ forces $`i\le i'`$, with strict inequality whenever that subwalk contains a strict arc. Replacing the subwalk by the internal chain from $`a_i`$ to $`a_{i'}`$ preserves the presence of a strict arc while strictly reducing the number of inter-tuple arcs, contradicting minimality.

Thus $`W`$ visits each of $`A,B,C`$ in one contiguous block using exactly three inter-tuple arcs, in either clockwise or counterclockwise order. Write $`\sim_r\in\{\lt,=\}`$ for the three inter-tuple relations.

**Case 1 (clockwise $`A\to B\to C\to A`$):** $`W`$ has the form

```math
a_{i_1}\sim_1 b_{j_1}\le b_{i_2}\sim_2 c_{j_2}\le c_{i_3}\sim_3 a_{j_3}\le a_{i_1},
```

with $`j_1\le i_2`$, $`j_2\le i_3`$, $`j_3\le i_1`$, and at least one of the six steps strict. In a single pair $`(X,Y)`$ of type $`\tau`$, the steps $`\sim_3`$, $`j_3\le i_1`$, and $`\sim_1`$ give $`y_{i_3}\sim_3 x_{j_3}\le x_{i_1}\sim_1 y_{j_1}`$, hence $`i_3\le j_1`$. Combining with $`j_2\le i_3`$ and $`j_1\le i_2`$ yields $`j_2\le i_3\le j_1\le i_2`$.

Suppose $`u=v_0\to_\tau v_1\to_\tau\cdots\to_\tau v_m=w`$ ($`m\ge2`$) and $`u\to_\tau w`$ occur in $`G(\mathbb Q,\tau)`$.

* If $`j_2=i_2`$, put $`r=j_2=i_3=j_1=i_2`$. Then in $`\tau(X,Y)`$, $`y_r\sim_3 x_{j_3}\le x_{i_1}\sim_1 y_r`$, so $`j_3=i_1`$ and both $`\sim_1,\sim_3`$ are equalities ($`x_{i_1}=y_r`$). Since $`W`$ has a strict step, $`\sim_2`$ must be strict: $`x_r\lt y_r`$ on every directed edge $`X\to_\tau Y`$. Along the path and chord we obtain $`u_{i_1}=(v_1)_r\lt (v_2)_r\lt\cdots\lt w_r=u_{i_1}`$, a contradiction.
* If $`j_2\lt i_2`$, then every directed edge $`X\to_\tau Y`$ satisfies $`x_{j_2}\lt x_{i_2}\sim_2 y_{j_2}\lt y_{i_2}`$, so $`x_{i_2}\lt y_{i_2}`$. Thus
  ```math
  u_{i_1}\sim_1 (v_1)_{j_1}\le (v_1)_{i_2}\le (v_{m-1})_{i_2}\sim_2 w_{j_2}\le w_{i_3}\sim_3 u_{j_3}\le u_{i_1},
  ```
  where $`(v_1)_{i_2}\lt (v_{m-1})_{i_2}`$ if $`m\gt2`$, while for $`m=2`$ at least one of the remaining six steps is strict by the choice of $`W`$. Contradiction.

**Case 2 (counterclockwise $`A\to C\to B\to A`$):** $`W`$ has the form

```math
a_{i_1}\sim_1 c_{j_1}\le c_{i_2}\sim_2 b_{j_2}\le b_{i_3}\sim_3 a_{j_3}\le a_{i_1},
```

with $`j_1\le i_2`$, $`j_2\le i_3`$, $`j_3\le i_1`$, and at least one strict step. In $`\tau(X,Y)`$, $`x_{i_1}\sim_1 y_{j_1}\le y_{i_2}\sim_2 x_{j_2}`$ forces $`i_1\le j_2`$, so $`j_3\le i_1\le j_2\le i_3`$.

* If $`j_3=i_3`$, put $`r=j_3=i_1=j_2=i_3`$. Then in $`\tau(X,Y)`$, $`x_r\sim_1 y_{j_1}\le y_{i_2}\sim_2 x_r`$, forcing $`j_1=i_2`$, $`x_r=y_{i_2}`$, and strict $`y_r\lt x_r`$ on every directed edge $`X\to_\tau Y`$. Along a chorded path $`u=v_0\to_\tau\cdots\to_\tau v_m=w`$ ($`m\ge2`$) we obtain $`u_r=w_{i_2}=(v_{m-1})_r\lt (v_{m-2})_r\lt\cdots\lt u_r`$, a contradiction.
* If $`j_3\lt i_3`$, every directed edge $`X\to_\tau Y`$ satisfies $`y_{j_3}\lt y_{i_3}\sim_3 x_{j_3}\lt x_{i_3}`$, so $`y_{i_3}\lt x_{i_3}`$. Then
  ```math
  u_{i_1}\sim_1 w_{j_1}\le w_{i_2}\sim_2 (v_{m-1})_{j_2}\le (v_{m-1})_{i_3}\le (v_1)_{i_3}\sim_3 u_{j_3}\le u_{i_1},
  ```
  with $`(v_{m-1})_{i_3}\lt (v_1)_{i_3}`$ for $`m\gt2`$ and at least one strict step for $`m=2`$. Contradiction.

This proves Theorem 1.

## 2. Strict-interleaving triangle-free witnesses for shift blowups

In [the earlier shift-graph note](https://github.com/1337isnot1337/solved-conjectures/blob/4be7f131d18e05ff8735cf4bfd3c592e3d2a98e4/research/erdos-596-edge-ramsey/shift-odd-cycle-witnesses.md), it was shown that no shift graph $`S_t(\kappa)`$ ($`t\ge2`$) contains $`D(C_5)`$ or any two-fold independent blowup $`C_5[2]`$. Using a disjoint (strict-inequality) order type on triples bypasses that obstruction while remaining triangle-free.

Let $`\tau_0`$ be the strict order type of two disjoint increasing triples $`A=(a_1,a_2,a_3)`$ and $`B=(b_1,b_2,b_3)`$ given by

```math
a_1\lt a_2\lt b_1\lt a_3\lt b_2\lt b_3 .
```

Equivalently, for increasing triples $`A,B`$, $`A\to_{\tau_0} B`$ holds if and only if $`a_2\lt b_1\lt a_3\lt b_2`$.

**Theorem 2.** For every infinite cardinal $`\lambda`$ and every finite integers $`N,M\ge1`$, taking $`\kappa=(\beth_5(\lambda))^+`$, the graph $`G(\kappa,\tau_0)`$ is triangle-free and satisfies

```math
G(\kappa,\tau_0)\longrightarrow_\lambda S_2([N])[M],
```

where $`S_2([N])[M]`$ denotes the $`M`$-fold independent blowup of the finite shift graph $`S_2([N])`$ (in particular $`C_5[M]`$ and $`D(C_5)`$). Consequently, for every finite $`H\subseteq G(\mathbb Q,\tau_0)`$ and every finite $`F`$ containing $`K_3`$ (or any graph outside the age of $`G(\mathbb Q,\tau_0)`$, such as $`G_{11}`$), the pair $`(F,H)`$ is not exceptional in Erdős 596.

**Proof.** First, $`G(\kappa,\tau_0)`$ is triangle-free: $`A\to_{\tau_0} B`$ implies $`a_i\lt b_i`$ for $`i=1,2,3`$, so $`\to_{\tau_0}`$ is acyclic, and a transitive triangle $`A\to_{\tau_0} B\to_{\tau_0} C`$ with $`A\to_{\tau_0} C`$ would yield $`a_3\lt b_2\lt c_1\lt a_3`$, a contradiction.

Second, every edge $`AB`$ of $`G(\kappa,\tau_0)`$ determines a unique 6-element subset $`A\cup B\in[\kappa]^6`$ from which $`A`$ (positions 1, 2, 4) and $`B`$ (positions 3, 5, 6) are uniquely recovered. Thus any $`\lambda`$-edge coloring of $`G(\kappa,\tau_0)`$ induces a $`\lambda`$-coloring of $`[\kappa]^6`$. By the Erdős–Rado theorem $`(\beth_5(\lambda))^+\to(\lambda^+)^6_\lambda`$, every coloring admits an infinite (in particular arbitrarily large finite) homogeneous set $`X\subseteq\kappa`$, so $`G(\kappa,\tau_0)\to_\lambda H`$ for every finite subgraph $`H\subseteq G(\mathbb Q,\tau_0)`$.

Third, the finite age of $`G(\mathbb Q,\tau_0)`$ is closed under finite independent blowups. Indeed, given a finite realization $`v\mapsto (x_1(v),x_2(v),x_3(v))`$ in $`\mathbb Q^3`$, let $`\delta\gt0`$ be strictly smaller than half the minimum gap between any two distinct coordinates appearing across all vertices. Replace each $`v`$ by $`M`$ perturbed copies $`(x_1(v)+j\varepsilon,x_2(v)+j\varepsilon,x_3(v)+j\varepsilon)`$ ($`0\le j\lt M`$) with $`0\lt M\varepsilon\lt\delta`$. All strict inequalities between distinct coordinates are preserved, so edges between distinct original vertices are preserved; two copies of the same vertex $`v`$ are nonadjacent because $`x_2(v)+j\varepsilon\gt x_1(v)+j'\varepsilon`$ for all $`j,j'`$ by $`x_2(v)-x_1(v)\gt 2\delta\gt M\varepsilon`$.

Finally, $`S_2([N])`$ embeds into $`G(\mathbb Q,\tau_0)`$: choose $`0\lt\varepsilon\lt 1/4`$ and map each vertex $`(p,q)`$ ($`1\le p\lt q\le N`$) of $`S_2([N])`$ to

```math
\Phi(p,q)=(p-\varepsilon,\ p+\varepsilon,\ q).
```

For every edge $`(p,q)\to (q,r)`$ ($`p\lt q\lt r`$), we have $`p+\varepsilon\lt q-\varepsilon\lt q\lt q+\varepsilon`$, giving $`\Phi(p,q)\to_{\tau_0}\Phi(q,r)`$. Combining with blowup closure gives $`S_2([N])[M]\subseteq G(\mathbb Q,\tau_0)`$, proving Theorem 2.

## Verification and scope

`check_g11_cover.py` exhaustively verifies that $`G_{11}`$ admits no cover-graph orientation and cross-checks Theorem 2's embedding of $`S_2([6])[2]`$ and $`C_5[3]`$ in $`G(\mathbb Q,\tau_0)`$. These are research-branch partial results on [issue #1085](https://github.com/1337isnot1337/solved-conjectures/issues/1085) without independent external peer review or Lean formalization. The ZFC existence of a $`K_3`$-free graph $`G\to_{\aleph_0} G_{11}`$ (consistent by [Komjáth–Shelah, Sh:414](https://doi.org/10.1007/BF01872104)) and the general finite-vs-countable classification in Erdős 596 remain open.
