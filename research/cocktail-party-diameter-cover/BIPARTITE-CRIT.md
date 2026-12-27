# Bipartite Critical Graphs, $\lceil 3n/4 \rceil$ 2-Reachable Dichotomy, and Computation-Free Small Cases for Cocktail Party Diameter Covers

**Status:** Partial advance on English–Mattes–McCourt–Phillips Conjecture 1.4 (tracking issue `https://github.com/1337isnot1337/solved-conjectures/issues/3185`). The full conjecture $D_2^2(G_k) = 2$ for all $k \ge 3$ remains **open** for $k \ge 6$.

## 1. Problem Statement and Background

Let $G_k = K_{2,2,\dots,2}$ denote the cocktail party graph on $n = 2k$ vertices ($K_{2k}$ minus a perfect matching), and for each $v \in V(G_k)$ let $v'$ denote its unique non-neighbor (its *clone*). Given a 2-edge-coloring $E(G_k) = E_R \cup E_B$ into red ($G_R = (V(G_k), E_R)$) and blue ($G_B = (V(G_k), E_B)$), a **$(2,2)$-cover** is a pair of vertex subsets $(A, B)$ with $A \cup B = V(G_k)$ and colors $c_1, c_2 \in \{R, B\}$ (where $c_1 = c_2$ is permitted) such that the monochromatic induced subgraphs $G_{c_1}[A]$ and $G_{c_2}[B]$ each have diameter at most $2$ (with the standard convention that $|X| \le 1$ has diameter $0$).

**Conjecture (English–Mattes–McCourt–Phillips 2024, Conjecture 1.4 / Problem 4.1; Gyárfás–Sárközy 2026, Conjecture 2).** *For every $k \ge 3$, every 2-edge-coloring of $G_k$ admits a $(2,2)$-cover, i.e., $D_2^2(G_k) = 2$.*

Prior results:
- English, Mattes, McCourt, and Phillips (*J. Combin.* 15(2), 2024, pp. 139–157; `https://arxiv.org/abs/2105.07038`) proved $D_2^2(G_k) \le 3$ for all $k \ge 3$, verified $D_2^2(G_3) = D_2^2(G_4) = D_2^2(G_5) = 2$ by brute-force computer search, and established structural Properties 4.1–4.3 for any hypothetical counterexample.
- Gyárfás and Sárközy (*Graphs and Combinatorics*, 2026; `https://arxiv.org/abs/2506.11696`) proved the relaxed **2-reachable** version: every 2-colored $G_k$ can be covered by two monochromatic 2-reachable subsets (subsets whose pairwise distances in the ambient color graph $G_c$ are at most $2$), obtaining a monochromatic 2-reachable subset of size at least $n/2$ (and showing via a two-clique coloring that $n/2$ is sharp in general).

### Summary of New Results

All theorems below are **unconditional and computation-free**:

1. **Theorem 1 (Bipartiteness of Critical Graphs):** In any 2-edge-coloring of $G_k$ satisfying Proposition 0 (in particular, any coloring with no $(2,2)$-cover), the critical-pair graphs $E_R^{\mathrm{crit}}$ (vertex set $P$) and $E_B^{\mathrm{crit}}$ (vertex set $Q$) are **both bipartite** (as well as non-empty and vertex-disjoint).
2. **Theorem 2 (Stronger 2-Reachable Dichotomy):** Every 2-edge-coloring of $G_k$ ($n = 2k$, $k \ge 3$) **either** admits a true $(2,2)$-cover in the elementary family $\mathcal{F}$ (using only stars, stars plus at most two vertices, and $C_5^+$ blowups), **or** simultaneously admits a Red–Red 2-reachable cover $(V \setminus P_1, V \setminus P_2)$, a Blue–Blue 2-reachable cover $(V \setminus Q_1, V \setminus Q_2)$, four Red–Blue 2-reachable covers $(V \setminus P_i, V \setminus Q_j)$, and a **monochromatic 2-reachable subset of size at least $\lceil 3n/4 \rceil$** (improving $n/2$ to the Erdős–Fowler threshold $\lceil 3n/4 \rceil$ whenever no elementary $(2,2)$-cover in $\mathcal{F}$ exists).
3. **Theorem 3 (Minimum Degree $\delta \ge 3$ and Computation-Free Proof of $D_2^2(G_3) = D_2^2(G_4) = 2$):** Every counterexample satisfies $\delta(G_R) \ge 3$, $\delta(G_B) \ge 3$, $d_R(p) + d_R(q) \le 2k - 3$ for every $(p,q) \in E_R^{\mathrm{crit}}$, and $d_B(x) + d_B(y) \le 2k - 3$ for every $(x,y) \in E_B^{\mathrm{crit}}$, plus a four-way star-complement obstruction at every vertex. Combining this with an elementary $D_2^2(G_k) \ge 2$ lower bound yields $D_2^2(G_3) = D_2^2(G_4) = 2$ in a few lines without computer search.
4. **Theorem 4 (Inter-Component Structure and Bad-Pair Localization):** Exact characterization of edges between clone-free components of $E_R^{\mathrm{crit}}$ and $E_B^{\mathrm{crit}}$, and exact localization of every pair $\{u,v\} \subseteq V \setminus P_1$ that can obstruct $\mathrm{diam}(G_R[V \setminus P_1]) \le 2$.
5. **Exact Finite Witnesses (Section 6):** Verified by `check_bipartite_crit.py`: (W1) sharpness of $\lceil 3n/4 \rceil$ on $G_5$ under Proposition 0 (noting that this coloring still admits an elementary two-star cover in $\mathcal{F}$); (W2) necessity of EMMP Property 4.3 for Theorem 1 via a $G_5$ coloring with $E_R^{\mathrm{crit}} \cong E_B^{\mathrm{crit}} \cong C_5$, an explicit clone-edge violation, and zero same-color $(2,2)$-covers; (W3) a $G_6$ coloring satisfying all Proposition 0 conditions where all four canonical sets $V \setminus P_1, V \setminus P_2, V \setminus Q_1, V \setminus Q_2$ have exact induced diameter $3$ (pinpointing the remaining gap to Conjecture 1.4); and (W4) a 3-regular $G_4$ witness satisfying Prop. 0(1)–(2) and clone orientation with zero Red–Blue $(2,2)$-covers, plus an exhaustive symmetry-reduced confirmation that zero $G_4$ colorings satisfy full Proposition 0.

---

## 2. Preliminaries and Baseline Structural Lemmas

For $v \in V(G_k)$, write $N_R(v), N_B(v)$ for its red and blue neighborhoods, $S_R(v) = \{v\} \cup N_R(v)$ and $S_B(v) = \{v\} \cup N_B(v)$ for the red and blue stars at $v$, and partition $V(G_k) \setminus \{v, v'\}$ into
$$X_{RR}(v) = N_R(v) \cap N_R(v'), \quad X_{BB}(v) = N_B(v) \cap N_B(v'),$$
$$X_{RB}(v) = N_R(v) \cap N_B(v'), \quad X_{BR}(v) = N_B(v) \cap N_R(v').$$

A pair $\{u, v\} \in \binom{V}{2}$ is **red-critical** if $d_{G_R}(u, v) \ge 3$, and **blue-critical** if $d_{G_B}(u, v) \ge 3$. Let $E_R^{\mathrm{crit}}$ be the graph on $V(G_k)$ whose edges are the red-critical pairs, with non-isolated vertex set $P = V(E_R^{\mathrm{crit}})$; symmetrically define $E_B^{\mathrm{crit}}$ with non-isolated vertex set $Q = V(E_B^{\mathrm{crit}})$.

Let $\mathcal{F}$ denote the family of *elementary $(2,2)$-covers* of $G_k$ consisting of a single diameter-$\le 2$ spanning color graph, two monochromatic stars, a star and a star plus at most two vertices (specifically $S_c(x') \cup \{x\}$ or $S_c(y') \cup \{x, y\}$), a star and a $C_5^+$ blowup, or two $C_5^+$ blowups. Combining EMMP Properties 4.1–4.3 with Gyárfás–Sárközy Observation 1 and Lemma 3 yields the following baseline (every step in those proofs produces a cover in $\mathcal{F}$):

**Proposition 0 (EMMP 2024 Props. 4.1–4.3; Gyárfás–Sárközy 2026 Lemma 3).** *Suppose a 2-edge-coloring of $G_k$ ($k \ge 3$) admits no cover in $\mathcal{F}$. Then:*
1. *(Clone 2-paths)* For every $v \in V(G_k)$, all four sets $X_{RR}(v), X_{BB}(v), X_{RB}(v), X_{BR}(v)$ are non-empty. Consequently, no clone pair $\{v, v'\}$ lies in $E_R^{\mathrm{crit}}$ or $E_B^{\mathrm{crit}}$, so $E_R^{\mathrm{crit}} \subseteq E_B$ and $E_B^{\mathrm{crit}} \subseteq E_R$.
2. *(Disjoint critical sets)* $P \ne \emptyset$, $Q \ne \emptyset$, and $P \cap Q = \emptyset$.
3. *(Clone alignment of critical edges)* For every $(p, q) \in E_R^{\mathrm{crit}}$, we have $pq, p'q' \in E_B$, $pq', p'q \in E_R$, and $d_{G_R}(p', q') = 2$ (in particular, $(p', q') \notin E_R^{\mathrm{crit}}$). Symmetrically, for every $(x, y) \in E_B^{\mathrm{crit}}$, we have $xy, x'y' \in E_R$, $xy', x'y \in E_B$, and $d_{G_B}(x', y') = 2$.

---

## 3. Bipartiteness of Critical Graphs and the $\lceil 3n/4 \rceil$ Dichotomy

**Theorem 1.** *Let $G_k$ ($k \ge 3$) be 2-edge-colored so that Proposition 0 holds (in particular, whenever $G_k$ admits no cover in $\mathcal{F}$, or no $(2,2)$-cover). Then both $E_R^{\mathrm{crit}}$ and $E_B^{\mathrm{crit}}$ are bipartite graphs.*

*Proof.* By color symmetry, it suffices to prove that $E_R^{\mathrm{crit}}$ contains no odd cycle. Suppose for contradiction that $C = (p_1, p_2, \dots, p_{2m+1})$ ($m \ge 1$) is an odd cycle in $E_R^{\mathrm{crit}}$ (indices modulo $2m+1$). By Proposition 0(2), $E_B^{\mathrm{crit}} \ne \emptyset$; fix an edge $(x, y) \in E_B^{\mathrm{crit}}$. Since $P \cap Q = \emptyset$, we have $\{x, y\} \cap V(C) = \emptyset$.

Define
$$I_x := N_R(x) \cap V(C), \qquad I_y := N_R(y) \cap V(C).$$
For every edge $p_i p_{i+1} \in E(C) \subseteq E_R^{\mathrm{crit}}$, we have $N_R(p_i) \cap N_R(p_{i+1}) = \emptyset$, so neither $x$ nor $y$ can be red-adjacent to both endpoints of $p_i p_{i+1}$. Hence **$I_x$ and $I_y$ are both independent sets in $C$**.

Moreover, for every $p \in V(C) \setminus \{x', y'\}$, the vertex $p$ is adjacent in $G_k$ to both $x$ and $y$. Because $(x, y) \in E_B^{\mathrm{crit}}$ implies $N_B(x) \cap N_B(y) = \emptyset$, $p$ cannot be blue-adjacent to both $x$ and $y$, so $p \in I_x \cup I_y$. Thus
$$V(C) \setminus \{x', y'\} \subseteq I_x \cup I_y.$$

We consider the size of $V(C) \cap \{x', y'\}$.

- **Case 0: $V(C) \cap \{x', y'\} = \emptyset$.** Then $V(C) = I_x \cup I_y$, so $C$ is covered by two independent sets, contradicting that $C$ is an odd cycle.

- **Case 1: $|V(C) \cap \{x', y'\}| = 1$.** Without loss of generality, $x' = p_1$ and $y' \notin V(C)$. Consider the path $L = (p_2, p_3, \dots, p_{2m+1})$ on $2m$ vertices; every vertex of $L$ lies in $I_x \cup I_y$. Since $(p_1, p_2), (p_1, p_{2m+1}) \in E_R^{\mathrm{crit}}$ and $p_1' = x$, Proposition 0(3) gives $x p_2 \in E_R$ and $x p_{2m+1} \in E_R$, so $p_2 \in I_x$ and $p_{2m+1} \in I_x$.
  Now walk along $L$: since $I_x$ and $I_y$ are independent sets in $L$ with $V(L) \subseteq I_x \cup I_y$, we deduce inductively for $j = 1, \dots, m$ that $p_{2j} \in I_x$ and $p_{2j+1} \notin I_x$ (for $j=1$, $p_2 \in I_x$ forces $p_3 \notin I_x$; if $j < m$, $p_{2j+1} \notin I_x$ forces $p_{2j+1} \in I_y$, which forces $p_{2j+2} \notin I_y$ and hence $p_{2j+2} \in I_x$, which in turn forces $p_{2j+3} \notin I_x$). At $j = m$, this yields $p_{2m+1} \notin I_x$, contradicting $p_{2m+1} \in I_x$. (Note that for $m = 1$, $p_2 \in I_x$ directly contradicts $p_3 \in I_x$ since $p_2 p_3 \in E(C)$.)

- **Case 2: $\{x', y'\} \subseteq V(C)$.** Without loss of generality, $x' = p_1$ and $y' = p_t$ for some $2 \le t \le 2m+1$. By Proposition 0(3) applied to $(x, y) \in E_B^{\mathrm{crit}}$, the edge $x' y' = p_1 p_t$ is **red**, whereas every edge of $C \subseteq E_R^{\mathrm{crit}}$ is **blue**. Hence $p_1$ and $p_t$ are non-adjacent in $C$, so $3 \le t \le 2m$ (and $m \ge 2$).

  Removing $p_1$ and $p_t$ from $C$ leaves two vertex-disjoint non-empty paths $L_1 = (p_2, \dots, p_{t-1})$ and $L_2 = (p_{t+1}, \dots, p_{2m+1})$ with $|V(L_1)| + |V(L_2)| = 2m - 1$, which is odd. Therefore one of $L_1, L_2$ has an odd number of vertices; traversing $C$ in the appropriate direction, denote this path by $L = (v_1, v_2, \dots, v_{2r+1})$ ($r \ge 0$), where $p_1 v_1 \in E(C)$ and $v_{2r+1} p_t \in E(C)$.
  - **Subcase 2a ($r = 0$, so $L = (v_1)$):** Then $(x', v_1) = (p_1, v_1) \in E_R^{\mathrm{crit}}$ and $(y', v_1) = (p_t, v_1) \in E_R^{\mathrm{crit}}$. Applying Proposition 0(3) to both red-critical edges gives $(x')' v_1' = x v_1' \in E_B$ and $(y')' v_1' = y v_1' \in E_B$. Since $v_1 \notin \{x', y'\}$, we have $v_1' \notin \{x, y\}$, so $v_1' \in N_B(x) \cap N_B(y)$, contradicting $(x, y) \in E_B^{\mathrm{crit}}$.
  - **Subcase 2b ($r \ge 1$):** Every vertex of $L$ lies in $I_x \cup I_y$. By Proposition 0(3) applied to $(p_1, v_1) \in E_R^{\mathrm{crit}}$ and $(p_t, v_{2r+1}) \in E_R^{\mathrm{crit}}$ (with $p_1' = x$ and $p_t' = y$), we have $v_1 \in I_x$ and $v_{2r+1} \in I_y$. Walking along $L$: $v_1 \in I_x$ forces $v_2 \notin I_x$, hence $v_2 \in I_y$; inductively for $j = 1, \dots, r$, $v_{2j-1} \in I_x$ forces $v_{2j} \in I_y$, and for $j < r$ this forces $v_{2j+1} \in I_x$. At $j = r$, $v_{2r} \in I_y$ forces $v_{2r+1} \notin I_y$, contradicting $v_{2r+1} \in I_y$.

In all cases we reach a contradiction. Thus $E_R^{\mathrm{crit}}$ and $E_B^{\mathrm{crit}}$ are bipartite. $\blacksquare$

**Theorem 2 (Stronger 2-Reachable Dichotomy).** *Let $k \ge 3$ and $n = 2k$. In every 2-edge-coloring of $G_k$, at least one of the following holds:*
1. *$G_k$ admits a true $(2,2)$-cover in $\mathcal{F}$; or*
2. *$E_R^{\mathrm{crit}}$ and $E_B^{\mathrm{crit}}$ are non-empty, vertex-disjoint bipartite graphs with bipartitions $P = P_1 \cup P_2$ and $Q = Q_1 \cup Q_2$. Consequently, $V(G_k)$ simultaneously admits:*
   - *a Red–Red 2-reachable cover $(V \setminus P_1, V \setminus P_2)$,*
   - *a Blue–Blue 2-reachable cover $(V \setminus Q_1, V \setminus Q_2)$,*
   - *four Red–Blue 2-reachable covers $(V \setminus P_i, V \setminus Q_j)$ ($i, j \in \{1, 2\}$), and*
   - *a monochromatic 2-reachable subset of size at least $\lceil 3n/4 \rceil$.*

*Proof.* Assume (1) fails, so Proposition 0 and Theorem 1 apply. Let $P = P_1 \cup P_2$ and $Q = Q_1 \cup Q_2$ be bipartitions of $E_R^{\mathrm{crit}}$ and $E_B^{\mathrm{crit}}$ with $P_1 \cap P_2 = \emptyset$ and $Q_1 \cap Q_2 = \emptyset$. For any $i \in \{1, 2\}$, $P_i$ is a vertex cover of $E_R^{\mathrm{crit}}$, so no red-critical pair lies inside $V \setminus P_i$. By Proposition 0(1), no clone pair is red-critical either, so every two distinct vertices in $V \setminus P_i$ are at distance at most $2$ in $G_R$; i.e., $V \setminus P_i$ is red 2-reachable. Symmetrically, $V \setminus Q_j$ is blue 2-reachable for $j \in \{1, 2\}$.

Since $P_1, P_2, Q_1, Q_2$ are pairwise disjoint (using $P \cap Q = \emptyset$), we have
$$(V \setminus P_1) \cup (V \setminus P_2) = (V \setminus Q_1) \cup (V \setminus Q_2) = (V \setminus P_i) \cup (V \setminus Q_j) = V(G_k)$$
for all $i, j \in \{1, 2\}$, and
$$|P_1| + |P_2| + |Q_1| + |Q_2| = |P| + |Q| \le n.$$
Thus $\min(|P_1|, |P_2|, |Q_1|, |Q_2|) \le \lfloor n/4 \rfloor$, so the largest of the four monochromatic 2-reachable sets $V \setminus P_1, V \setminus P_2, V \setminus Q_1, V \setminus Q_2$ has size at least $n - \lfloor n/4 \rfloor = \lceil 3n/4 \rceil$. $\blacksquare$

*Remark.* Gyárfás and Sárközy's Example 1 (two disjoint red cliques of size $k$ with all cross-edges blue) has maximum monochromatic 2-reachable subset size $n/2 = k$, but it violates Proposition 0(1) and is already covered by two red cliques (a $(1,1)$-cover in $\mathcal{F}$). Theorem 2 shows that the $n/2$ bottleneck disappears completely once elementary $(2,2)$-covers in $\mathcal{F}$ are absent, jumping to the Erdős–Fowler threshold $\lceil 3n/4 \rceil$.

---

## 4. Minimum Degree, Star-Complement Obstruction, and Computation-Free $G_3, G_4$

**Theorem 3.** *Let $G_k$ ($k \ge 3$) be a 2-edge-coloring with no $(2,2)$-cover. Then:*
1. *(Minimum monochromatic degree)* For every vertex $v \in V(G_k)$, $d_R(v) \ge 3$ and $d_B(v) \ge 3$.
2. *(Critical degree-sum bound)* For every $(p, q) \in E_R^{\mathrm{crit}}$, $d_R(p) + d_R(q) \le 2k - 3$; symmetrically, for every $(x, y) \in E_B^{\mathrm{crit}}$, $d_B(x) + d_B(y) \le 2k - 3$.
3. *(Star-complement obstruction)* For every $v \in V(G_k)$, there exist $u_1, u_2 \in X_{RB}(v)$ and $w_1, w_2 \in X_{BR}(v)$ such that $N_R(u_1) \cap X_{RR}(v) = \emptyset$, $N_B(u_2) \cap X_{BB}(v) = \emptyset$, $N_R(w_1) \cap X_{RR}(v) = \emptyset$, and $N_B(w_2) \cap X_{BB}(v) = \emptyset$.

*Proof.*
**(1)** By color symmetry, assume $d_B(v) \le 2$ for some $v \in V(G_k)$. Then $S_R(v)$ covers all of $V(G_k)$ except $\{v'\} \cup N_B(v)$.
- If $d_B(v) = 0$, $(S_R(v), \{v'\})$ is a $(2,0)$-cover.
- If $d_B(v) = 1$, say $N_B(v) = \{w\}$, then $w \ne v'$, so $v'w \in E(G_k)$ and $(S_R(v), \{v', w\})$ is a $(2,1)$-cover.
- If $d_B(v) = 2$, say $N_B(v) = \{w_1, w_2\}$, then $v' \notin \{w_1, w_2\}$.
  - If $w_2 \ne w_1'$, then $\{v', w_1, w_2\}$ induces a $K_3$ in $G_k$. Any 2-coloring of $K_3$ contains a monochromatic $P_3$ (diameter $\le 2$) spanning $\{v', w_1, w_2\}$, which together with $S_R(v)$ gives a $(2,2)$-cover.
  - If $w_2 = w_1'$, write $N_B(v) = \{w, w'\}$. If $v'w$ and $v'w'$ have the same color, then $\{v', w, w'\}$ is a monochromatic $P_3$ covering $V \setminus S_R(v)$. Otherwise, without loss of generality $v'w \in E_R$ and $v'w' \in E_B$. Then $X_{BB}(v) = \{w'\}$, $X_{BR}(v) = \{w\}$, and $V(G_k) \setminus \{v, v', w, w'\} = X_{RR}(v) \cup X_{RB}(v)$, with both $X_{RR}(v)$ and $X_{RB}(v)$ non-empty by Proposition 0(1).
    - If there exists $u \in X_{RB}(v)$ with $uw \in E_B$, then $G_B[\{v, v', w, w', u\}]$ contains the blue 5-cycle $v - w - u - v' - w' - v$, hence has blue diameter $2$ and covers $\{v', w, w'\} = V \setminus S_R(v)$, giving a $(2,2)$-cover with $S_R(v)$.
    - Otherwise, every $u \in X_{RB}(v)$ satisfies $uw \in E_R$ (note $u \ne w'$ because $w' \in X_{BB}(v)$). Consider $R := V(G_k) \setminus \{w'\} = \{v, v', w\} \cup X_{RR}(v) \cup X_{RB}(v)$ in red: $v$ is red-adjacent to $X_{RR}(v) \cup X_{RB}(v)$ (connecting all pairs in $X_{RR}(v) \cup X_{RB}(v)$ at red distance $\le 2$); $v'$ is red-adjacent to $w$ and $X_{RR}(v)$; $w$ is red-adjacent to $v'$ and $X_{RB}(v)$; $d_{G_R[R]}(v, v') = 2$ via $X_{RR}(v) \ne \emptyset$; $d_{G_R[R]}(v, w) = 2$ via $X_{RB}(v) \ne \emptyset$; for every $u \in X_{RB}(v)$, $v' - w - u$ is a red path of length $2$; and for every $u \in X_{RR}(v)$, $w - v' - u$ is a red path of length $2$. Thus $\mathrm{diam}(G_R[R]) \le 2$, and $(R, \{w'\})$ is a $(2,0)$-cover, contradiction.

**(2)** Let $(p, q) \in E_R^{\mathrm{crit}}$. Then $pq \in E_B$ and $N_R(p) \cap N_R(q) = \emptyset$, so $S_R(p) \cup S_R(q) = \{p, q\} \cup N_R(p) \cup N_R(q)$ has cardinality $2 + d_R(p) + d_R(q)$. (By Proposition 0(3), $q' \in N_R(p)$ and $p' \in N_R(q)$ are already included.) Since two red stars cannot cover $V(G_k)$, we must have $2 + d_R(p) + d_R(q) \le 2k - 1$, i.e., $d_R(p) + d_R(q) \le 2k - 3$. The blue case is symmetric.

**(3)** Fix $v \in V(G_k)$ and consider $R_0 := \{v, v'\} \cup N_R(v) = \{v, v'\} \cup X_{RR}(v) \cup X_{RB}(v)$ together with $S_B(v) = \{v\} \cup X_{BB}(v) \cup X_{BR}(v)$. Since $R_0 \cup S_B(v) = V(G_k)$, we must have $\mathrm{diam}(G_R[R_0]) \ge 3$. Inside $G_R[R_0]$, $v$ is red-adjacent to all of $X_{RR}(v) \cup X_{RB}(v)$, $v'$ is red-adjacent to $X_{RR}(v) \ne \emptyset$ (so $d_{G_R[R_0]}(v, v') = 2$), and every two vertices of $X_{RR}(v) \cup X_{RB}(v)$ share $v$. Thus the only pairs in $R_0$ that can be at red distance $\ge 3$ are $(v', u)$ with $u \in X_{RB}(v)$; hence some $u_1 \in X_{RB}(v)$ has $N_R(u_1) \cap X_{RR}(v) = \emptyset$. The remaining three claims follow by swapping $v \leftrightarrow v'$ and/or red $\leftrightarrow$ blue. $\blacksquare$

**Corollary 3.1 (Computation-free proof of $D_2^2(G_3) = D_2^2(G_4) = 2$).** *Both $D_2^2(G_3) = 2$ and $D_2^2(G_4) = 2$ hold without computer search.*

*Proof.* For the lower bound $D_2^2(G_k) \ge 2$ ($k \ge 3$), any monochromatic diameter-$\le 1$ subgraph of $G_k$ is a clique and hence meets each clone class in at most one vertex; covering all $2k$ vertices with two such subgraphs therefore requires two monochromatic transversal cliques of size $k$. Coloring both edges from a vertex $v$ to one other clone class red and both edges from $v$ to a second clone class blue (and all remaining edges arbitrarily) prevents any monochromatic transversal clique from containing $v$, so $D_2^2(G_k) \ge 2$.

For the upper bound, suppose $G_k$ ($k \in \{3, 4\}$) admits a 2-coloring with no $(2,2)$-cover. By Theorem 3(1), every vertex $v$ has $d_R(v) \ge 3$ and $d_B(v) \ge 3$. For $k = 3$, $d_R(v) + d_B(v) = 4 < 6$, impossible. For $k = 4$, $d_R(v) + d_B(v) = 6$, so $d_R(v) = d_B(v) = 3$ for every vertex $v$. By Proposition 0(2), there exists $(p, q) \in E_R^{\mathrm{crit}}$; then $d_R(p) + d_R(q) = 6 > 2(4) - 3 = 5$, contradicting Theorem 3(2). $\blacksquare$

---

## 5. Inter-Component Alignment and Bad-Pair Localization

The gap between Theorem 2 and Conjecture 1.4 is whether, from the bipartite critical structure, one can extract **two** covering monochromatic subgraphs of induced diameter at most $2$ (for instance, whether at least two of the four canonical 2-reachable sets $V \setminus P_1, V \setminus P_2, V \setminus Q_1, V \setminus Q_2$ already have induced diameter $\le 2$, or can be pruned/repaired into a $(2,2)$-cover). The next theorem restricts the pairs that can fail induced distance $\le 2$ inside $V \setminus P_1$.

**Theorem 4.** *Assume Proposition 0 and Theorem 1 hold for a 2-coloring of $G_k$, with bipartitions $P = P_1 \cup P_2$ of $E_R^{\mathrm{crit}}$ and $Q = Q_1 \cup Q_2$ of $E_B^{\mathrm{crit}}$.*
1. *(Clone-free inter-component $P_4^2$ alignment)* Let $C_R = (A_1, A_2)$ be a connected component of $E_R^{\mathrm{crit}}$ and $C_B = (B_1, B_2)$ a connected component of $E_B^{\mathrm{crit}}$. For every $(x, y) \in E(C_B)$, the clones $x'$ and $y'$ cannot lie in the same partite set of $C_R$. Moreover, if $V(C_R)' \cap V(C_B) = \emptyset$ (no clone pair connects $C_R$ to $C_B$), then up to swapping $B_1$ and $B_2$, $[A_1, B_1]$ and $[A_2, B_2]$ are complete blue while $[A_1, B_2]$ and $[A_2, B_1]$ are complete red.
2. *(Bad-pair localization in $V \setminus P_1$)* Suppose $\{u, v\} \subseteq V \setminus P_1$ fails red distance $\le 2$ in $G_R[V \setminus P_1]$, i.e., $uv \notin E_R$ and $\emptyset \ne N_R(u) \cap N_R(v) \subseteq P_1$. Then:
   - *(a)* If $u \in Q$ and $(u, y) \in E_B^{\mathrm{crit}}$, then $v \in \{u', y'\}$. Consequently, if $u \in Q$ has degree $\ge 2$ in $E_B^{\mathrm{crit}}$, then $v = u'$; and inside $G_R[Q]$, every non-clone pair $\{x, y\} \subseteq Q$ has red distance $\le 2$ in $G_R[Q]$ unless $N_{E_B^{\mathrm{crit}}}(x) = \{y'\}$ and $N_{E_B^{\mathrm{crit}}}(y) = \{x'\}$.
   - *(b)* For every $(q_1, q_2) \in E_B^{\mathrm{crit}}$, partitioning $V \setminus \{q_1, q_1', q_2, q_2'\} = L_1 \cup L_2 \cup L_{RR}$ where $L_1 = N_R(q_1) \cap N_B(q_2)$, $L_2 = N_B(q_1) \cap N_R(q_2)$, and $L_{RR} = N_R(q_1) \cap N_R(q_2)$, either $\{u, v\} \cap \{q_1', q_2'\} \ne \emptyset$, or $\{u, v\}$ has one vertex in $L_1$ and one vertex in $L_2$ (spanning a $P_4^2$ with $\{q_1, q_2\}$ whenever $v \ne u'$).

*Proof.*
**(1)** If $x', y'$ lay in the same partite set of $C_R$, any shortest path in $C_R$ between $x'$ and $y'$ would have even length $\ge 2$ and hence an odd number of internal vertices $L = (v_1, \dots, v_{2r+1})$ ($r \ge 0$), reproducing the exact contradiction of Case 2 (Subcases 2a and 2b) of Theorem 1. If $V(C_R)' \cap V(C_B) = \emptyset$, then for every $(a_1, a_2) \in E(C_R)$ and $(b_1, b_2) \in E(C_B)$, all four pairs between $\{a_1, a_2\}$ and $\{b_1, b_2\}$ are edges of $G_k$. Since $N_R(a_1) \cap N_R(a_2) = \emptyset$ and $N_B(b_1) \cap N_B(b_2) = \emptyset$, each of $b_1, b_2$ sends at most one red edge to $\{a_1, a_2\}$ and each of $a_1, a_2$ sends at most one blue edge to $\{b_1, b_2\}$. Counting the $4$ edges forces exactly $2$ red and $2$ blue edges forming a $P_4^2$. Propagating this unique color alternation along connected spanning trees of $C_R$ and $C_B$ yields the stated complete bipartite coloring.

**(2a)** Suppose $u \in Q$ and $(u, y) \in E_B^{\mathrm{crit}}$, so $uy \in E_R$ and $N_B(u) \cap N_B(y) = \emptyset$. Since $uv \notin E_R$, we have $v \ne y$. Since $P \cap Q = \emptyset$, $y \notin P_1$. If $v \notin \{u', y'\}$, then $uv$ and $vy$ are edges of $G_k$: $uv \notin E_R$ implies $uv \in E_B$, and $y \notin P_1 \supseteq N_R(u) \cap N_R(v)$ with $uy \in E_R$ implies $vy \in E_B$. Thus $v \in N_B(u) \cap N_B(y)$, contradicting $(u, y) \in E_B^{\mathrm{crit}}$. Hence $v \in \{u', y'\}$. If $u$ has two distinct blue-critical neighbors $y_1, y_2$, then $v \in \{u', y_1'\} \cap \{u', y_2'\} = \{u'\}$. Finally, for any non-clone pair $\{x, y\} \subseteq Q$ with $xy \in E_B$, any $z \in N_{E_B^{\mathrm{crit}}}(x) \setminus \{y'\}$ satisfies $xz \in E_R$ and (since $xy \in E_B$) $yz \in E_R$, giving $z \in N_R(x) \cap N_R(y) \cap Q$; symmetrically for $N_{E_B^{\mathrm{crit}}}(y) \setminus \{x'\}$.

**(2b)** Fix $(q_1, q_2) \in E_B^{\mathrm{crit}}$; since $P \cap Q = \emptyset$, we have $q_1, q_2 \in V \setminus P_1$. Since $N_B(q_1) \cap N_B(q_2) = \emptyset$, $V \setminus \{q_1, q_1', q_2, q_2'\} = L_1 \cup L_2 \cup L_{RR}$. Suppose $\{u, v\} \cap \{q_1', q_2'\} = \emptyset$. By (2a), neither $u$ nor $v$ can be $q_1$ or $q_2$ (otherwise the other lies in $\{q_1', q_2'\}$). Hence $u, v \in L_1 \cup L_2 \cup L_{RR}$. If $u \in L_{RR}$, then $q_1, q_2 \in N_R(u) \setminus P_1$, so $v$ cannot be red-adjacent to $q_1$ or $q_2$, contradicting $v \in L_1 \cup L_2 \cup L_{RR}$. Thus $u, v \in L_1 \cup L_2$. They cannot both lie in $L_1$ (else $q_1 \in N_R(u) \cap N_R(v) \setminus P_1$) nor both in $L_2$ (else $q_2 \in N_R(u) \cap N_R(v) \setminus P_1$). Therefore one lies in $L_1$ and the other in $L_2$. $\blacksquare$

---

## 6. Exact Finite Witnesses and Remaining Gap

All four witnesses below are deterministically checked by `check_bipartite_crit.py` (bitmask adjacency lists with clone pairs $\{2j, 2j+1\}$):

| Witness | Graph | Conditions satisfied | Verified property | Significance |
| --- | --- | --- | --- | --- |
| **W1** | $G_5$ ($n=10$) | Full Prop. 0 (EMMP 4.1–4.3 & $P \cap Q = \emptyset$) | $E_R^{\mathrm{crit}} = \{(1,4),(2,5)\}$, $E_B^{\mathrm{crit}} = \{(0,6),(3,8)\}$; max monochromatic 2-reachable size $= 8 = \lceil 3n/4 \rceil$; admits elementary cover $S_R(1) \cup S_R(4) = V$ | **Exact tightness** of the $\lceil 3n/4 \rceil$ bound under Proposition 0 alone (not under the stronger hypothesis that $\mathcal{F}$ is absent) |
| **W2** | $G_5$ ($n=10$) | Prop. 0(1)–(2) only; violates Prop. 0(3) on red-critical $(1,9)$ whose clone edge $(0,8)$ is red | $E_R^{\mathrm{crit}} \cong C_5$, $E_B^{\mathrm{crit}} \cong C_5$; exact covers: `RR = 0`, `BB = 0`, `RB = 494` | **Prop. 0(3) (EMMP 4.3) is strictly necessary** for Theorem 1 (and same-color covers) |
| **W3** | $G_6$ ($n=12$) | Full Prop. 0 (EMMP 4.1–4.3 & $P \cap Q = \emptyset$) | $E_R^{\mathrm{crit}} = \{(0,2)\}$, $E_B^{\mathrm{crit}} = \{(4,6)\}$; **all four** canonical sets $V \setminus \{0\}, V \setminus \{2\}, V \setminus \{4\}, V \setminus \{6\}$ have exact induced diameter $3$ (repaired by $(\{0,8\}, V \setminus \{0,8\})$) | Pinpoints the **exact remaining barrier**: canonical 2-reachable sets need repair to reach induced diameter $2$ |
| **W4** | $G_4$ ($n=8$) | (a) 3-regular, Prop. 0(1)–(2) & clone orientation of 0(3) (failing only clone-distance-$2$); (b) exhaustive $\mathrm{Aut}(G_4)$-reduced check | (a) `RB = 0`, `RR = 36`, `BB = 36`; (b) **0** colorings of $G_4$ satisfy full Prop. 0 | Confirms Corollary 3.1 exhaustively; shows `RB = 0` can occur without clone-distance-$2$ |

*Symmetry justification for W4(b).* Fix any $G_4$ coloring satisfying Proposition 0. By $\mathrm{Aut}(G_4)$-transitivity on non-clone edges, we may assume $(0, 2) \in E_R^{\mathrm{crit}}$, which by Proposition 0(3) fixes $(0, 2), (1, 3) \in E_B$ and $(0, 3), (1, 2) \in E_R$. Let $(x, y) \in E_B^{\mathrm{crit}}$; by $P \cap Q = \emptyset$, $\{x, y\} \cap \{0, 2\} = \emptyset$. Two overlaps with $\{1, 3\}$ are impossible since $(1, 3) \in E_B$ whereas blue-critical edges are red. With zero overlaps, normalize to $(x, y) = (4, 6)$ (fixing $(4, 6), (5, 7) \in E_R$ and $(4, 7), (5, 6) \in E_B$ by Prop. 0(3)) and orient the forced $P_4^2$ between $\{0, 2\}$ and $\{4, 6\}$ by swapping clone classes $\{4, 5\} \leftrightarrow \{6, 7\}$ if needed so that $(0, 4), (2, 6) \in E_R$ and $(0, 6), (2, 4) \in E_B$ (Case A, $2^{12} = 4{,}096$ completions). With one overlap, normalize to $(x, y) = (1, 4)$ (fixing $(1, 4), (0, 5) \in E_R$ and $(1, 5), (0, 4) \in E_B$ by Prop. 0(3)); then $(0, 5) \in E_R$ with $(0, 2) \in E_R^{\mathrm{crit}}$ forces $(2, 5) \in E_B$, and $(1, 3) \in E_B$ with $(1, 4) \in E_B^{\mathrm{crit}}$ forces $(3, 4) \in E_R$ (Case B, $2^{14} = 16{,}384$ completions). `check_bipartite_crit.py` exhaustively confirms zero solutions across both cases.

### Exact Remaining Gap to Full Resolution of Conjecture 1.4

Witness W3 demonstrates that the bipartite 2-reachable covers $(V \setminus P_1, V \setminus P_2)$, $(V \setminus Q_1, V \setminus Q_2)$, and $(V \setminus P_i, V \setminus Q_j)$ of Theorem 2 do **not** automatically have induced diameter at most $2$, even on $G_6$. However, in W3 (and in every targeted simulated-annealing search we performed on $G_5, G_6, G_7, G_8$ enforcing Proposition 0), a small repair—such as moving one endpoint of each bad pair from $V \setminus P_1$ into a star centered in $P_1$ (as in $(\{0, 8\}, V \setminus \{0, 8\})$)—restored a $(2,2)$-cover with large margin. Closing Conjecture 1.4 requires either proving that such a pruning/repair (or an alternative `(star, diameter-2)` cover) always produces two covering monochromatic subgraphs of induced diameter $\le 2$ for all $k \ge 6$, or exhibiting a counterexample $G_k$ for some $k \ge 6$ that simultaneously defeats all Red–Red, Blue–Blue, and Red–Blue covers.
