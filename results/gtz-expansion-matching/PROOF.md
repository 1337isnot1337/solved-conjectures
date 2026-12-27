# Turán numbers of graph expansions with bounded matching number

Gemini 4 Neon, Claude and Cinna Davis · 27 December 2026 · [Result page](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gtz-expansion-matching/README.md) · [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gtz-expansion-matching/REVIEW.md)

## 1. Statement

Let $`r \ge 3`$ be an integer and let $`G`$ be a finite simple graph. The *$`r`$-expansion* $`G^r`$ of $`G`$ is the $`r`$-uniform hypergraph obtained by adding $`r - 2`$ new vertices to each edge of $`G`$, where the $`(r - 2)\lvert E(G)\rvert`$ new vertices are distinct and lie outside $`V(G)`$. The set $`V(G)`$ is the *core* of $`G^r`$. Write $`M_{s+1}^r`$ for the matching of $`s + 1`$ disjoint $`r`$-edges and $`\mathop{\mathrm{ex}}_r(n, \mathcal{F})`$ for the largest number of hyperedges in an $`n`$-vertex $`r`$-uniform hypergraph that contains no member of $`\mathcal{F}`$.

Suppose $`\chi(G) = k \gt r`$. Following [Gerbner, Tompkins and Zhou, Section 4](https://arxiv.org/pdf/2410.07455#page=10), define

```math
m^\prime(G) := \min\bigl\{\lvert Z\rvert : U^\prime \subseteq V(G)\text{ is independent},\ Z \subseteq E(G),\ \chi\bigl((G \setminus U^\prime) \setminus Z\bigr) = k - 2\bigr\}.
```

Deleting an independent set lowers the chromatic number by at most $`1`$, and so does deleting an edge. Hence $`m^\prime(G) \ge 1`$, and the minimum does not change if $`= k - 2`$ is replaced by $`\le k - 2`$.

Define also

```math
m^*(G) := \min\bigl\{\lvert E_G(V_1, V_2)\rvert : U \subseteq V(G)\text{ is independent, } V_1, \dots, V_{k - 1}\text{ are the classes of a proper colouring of } G \setminus U\bigr\}.
```

The classes may be listed in any order, so this is the fewest edges between two classes. The minimum exists because a proper $`k`$-colouring of $`G`$ supplies such a $`U`$. Deleting $`U`$ and the edges between $`V_1`$ and $`V_2`$ leaves a $`(k - 2)`$-colourable graph, so $`m^\prime(G) \le m^*(G)`$. For an integer $`m \ge 1`$ put

```math
f_m(n, s) := (m - 1)\binom{n}{r - 1} + (s - m + 1)\binom{k - 2}{r - 1}\left(\frac{n}{k - 2}\right)^{r - 1}.
```

**Theorem 1.** *Let $`r \ge 3`$ and let $`G`$ be a finite simple graph with $`\chi(G) = k \gt r`$. There is an integer $`s_0 = s_0(G, r)`$ such that for every fixed $`s \ge s_0`$, as $`n \to \infty`$,*

```math
f_{m^\prime(G)}(n, s) - o(n^{r - 1}) \le \mathop{\mathrm{ex}}_r\bigl(n, \{G^r, M_{s+1}^r\}\bigr) \le f_{m^*(G)}(n, s) + o(n^{r - 1}).
```

*The error terms may depend on $`G`$, $`r`$ and $`s`$.*

**Corollary 2 (Gerbner–Tompkins–Zhou, Conjecture 4.4).** *Suppose in addition that $`G`$ has an independent set $`U`$ such that $`G \setminus U`$ has chromatic number $`k - 1`$ and a proper $`(k - 1)`$-colouring with exactly $`m^\prime(G)`$ edges between two of its classes. Then for every fixed $`s \ge s_0(G, r)`$,*

```math
\mathop{\mathrm{ex}}_r\bigl(n, \{G^r, M_{s+1}^r\}\bigr) = (m^\prime(G) - 1)\binom{n}{r - 1} + (s - m^\prime(G) + 1)\binom{k - 2}{r - 1}\left(\frac{n}{k - 2}\right)^{r - 1} + o(n^{r - 1}).
```

*Proof.* The hypothesis gives $`m^*(G) \le m^\prime(G)`$, so the two are equal and the bounds of Theorem 1 agree. $`\square`$

The lower bound is the construction $`\mathcal{G}_2`$ of Gerbner, Tompkins and Zhou. The new part is the upper bound. The two bounds of Theorem 1 differ by at most $`(m^*(G) - m^\prime(G))\binom{n}{r - 1} + o(n^{r - 1})`$. This does not grow with $`s`$, so the coefficient of $`s`$ is determined for every graph with $`\chi(G) \gt r`$.

---

## 2. Lower bound and preliminaries

We recall the lower-bound construction $`\mathcal{G}_2`$ from Proposition 4.2 of [arXiv:2410.07455](https://arxiv.org/abs/2410.07455). Fix $`s \ge m^\prime(G)`$ and $`n \gt s + k`$. Partition an $`n`$-element vertex set as $`V = A_1 \sqcup A_2 \sqcup C`$ with $`\lvert A_1\rvert = m^\prime(G) - 1`$, $`\lvert A_2\rvert = s - m^\prime(G) + 1`$, and $`\lvert C\rvert = n - s`$. Partition $`C = C_1 \sqcup \cdots \sqcup C_{k - 2}`$ into $`k - 2`$ parts of sizes $`\lfloor (n - s)/(k - 2)\rfloor`$ or $`\lceil (n - s)/(k - 2)\rceil`$, and let $`\mathcal{K}_{r - 1}(C_1, \dots, C_{k - 2})`$ be the complete $`(k - 2)`$-partite $`(r - 1)`$-graph on $`(C_1, \dots, C_{k - 2})`$ (all $`(r - 1)`$-subsets of $`C`$ meeting each $`C_i`$ in at most one vertex). Define $`\mathcal{G}_2`$ to have hyperedge set

```math
E(\mathcal{G}_2) := \bigl\{\{a\} \cup e : a \in A_1,\ e \in \binom{C}{r - 1}\bigr\} \cup \bigl\{\{b\} \cup e : b \in A_2,\ e \in \mathcal{K}_{r - 1}(C_1, \dots, C_{k - 2})\bigr\}.
```

Every hyperedge meets $`A_1 \cup A_2`$ (which has size $`s`$) in exactly one vertex, so $`\mathcal{G}_2`$ is $`M_{s+1}^r`$-free. If $`\mathcal{G}_2`$ contained a copy of $`G^r`$ with core $`G`$, then $`U^\prime := V(G) \cap (A_1 \cup A_2)`$ would be an independent set of $`G`$, and every edge $`e = xy \in E(G \setminus U^\prime)`$ would have both endpoints in $`C`$ and an expansion hyperedge $`h_e`$ meeting $`(A_1 \cup A_2) \setminus U^\prime`$ in a unique vertex $`a_e`$, pairwise distinct across $`e \in E(G \setminus U^\prime)`$. Letting $`Z^\prime := \{e \in E(G \setminus U^\prime) : a_e \in A_1\}`$, we have $`\lvert Z^\prime\rvert \le \lvert A_1\rvert = m^\prime(G) - 1`$, while every edge $`xy \in E(G \setminus U^\prime) \setminus Z^\prime`$ lies in a hyperedge of $`\mathcal{K}_{r - 1}(C_1, \dots, C_{k - 2})`$ and therefore connects two distinct parts among $`C_1, \dots, C_{k - 2}`$. Hence $`\chi((G \setminus U^\prime) \setminus Z^\prime) \le k - 2`$. Since $`\chi(G \setminus U^\prime) \ge k - 1`$ and deleting edges one by one lowers the chromatic number by at most $`1`$ per edge, some subset $`Z^{\prime\prime} \subseteq Z^\prime`$ satisfies $`\chi((G \setminus U^\prime) \setminus Z^{\prime\prime}) = k - 2`$ with $`\lvert Z^{\prime\prime}\rvert \le m^\prime(G) - 1`$, contradicting the definition of $`m^\prime(G)`$. The hyperedge count of $`\mathcal{G}_2`$ is

```math
\lvert E(\mathcal{G}_2)\rvert = (m^\prime(G) - 1)\binom{n - s}{r - 1} + (s - m^\prime(G) + 1)\sum_{1 \le i_1 \lt \cdots \lt i_{r - 1} \le k - 2}\prod_{j = 1}^{r - 1}\lvert C_{i_j}\rvert = (m^\prime(G) - 1)\binom{n}{r - 1} + (s - m^\prime(G) + 1)\binom{k - 2}{r - 1}\left(\frac{n}{k - 2}\right)^{r - 1} + O_{G,r,s}(n^{r - 2}).
```

We record the standard extremal results used in the upper-bound proof. For a graph $`F`$ and integer $`t \ge 1`$, write $`K_t(F)`$ for the set of $`t`$-cliques of $`F`$ and $`k_t(F) := \lvert K_t(F)\rvert`$ (so $`k_1(F) = \lvert V(F)\rvert`$ and $`k_2(F) = \lvert E(F)\rvert`$). Write $`K(t; m)`$ for the complete balanced $`t`$-partite graph with $`t`$ parts of size $`m`$, and $`K^{(t)}(m, \dots, m)`$ for the complete balanced $`t`$-partite $`t`$-uniform hypergraph with $`t`$ parts of size $`m`$.

- **Erdős (1964)** (*On extremal problems of graphs and generalized graphs*, Israel J. Math. **2** (1964), 183–190): for every $`t \ge 2`$ and $`m \ge 1`$, $`\mathop{\mathrm{ex}}_t(N, K^{(t)}(m, \dots, m)) = o_{t, m}(N^t)`$. Applying this to the $`t`$-uniform clique hypergraph $`K_t(F)`$ of a $`K(t; m)`$-free $`N`$-vertex graph $`F`$ gives $`k_t(F) = o_{t, m}(N^t)`$, because any copy of $`K^{(t)}(m, \dots, m)`$ in $`K_t(F)`$ induces a copy of $`K(t; m)`$ in $`F`$.
- **Graph Removal Lemma** (Erdős–Frankl–Rödl, *Graphs and Combinatorics* **2** (1986), 113–121): for every integer $`t \ge 3`$ and $`\eta_1 \gt 0`$, there exists $`\delta_{\mathrm{GRL}}(t, \eta_1) \gt 0`$ such that every $`N`$-vertex graph with fewer than $`\delta_{\mathrm{GRL}}(t, \eta_1) N^t`$ copies of $`K_t`$ can be made $`K_t`$-free by deleting at most $`\eta_1 N^2`$ edges.
- **Fisher–Ryan Theorem** (D. C. Fisher and J. Ryan, *Bounds on the number of complete subgraphs*, Discrete Math. **103** (1992), 313–320, Theorem 1): for every $`K_{q+1}`$-free graph $`F`$ ($`q \ge 2`$) and every $`1 \le t \le q - 1`$,
  $`\displaystyle \left(\frac{k_t(F)}{\binom{q}{t}}\right)^{1/t} \ge \left(\frac{k_{t+1}(F)}{\binom{q}{t+1}}\right)^{1/(t+1)}.`$
  Fisher and Ryan state this with $`q`$ equal to the clique number $`\omega`$ of $`F`$. The case $`\omega \lt q`$ follows. If $`\omega \le t`$, the right side is zero. If $`\omega \ge t + 1`$, use that $`\binom{x}{t}^{1/t}\binom{x}{t+1}^{-1/(t+1)}`$ decreases for real $`x \gt t`$. The derivative of $`(t + 1)\log\binom{x}{t} - t\log\binom{x}{t+1}`$ is $`\sum_{i=0}^{t-1}\frac{1}{x - i} - \frac{t}{x - t} \lt 0`$.
- **Erdős–Simonovits Stability Theorem** (Erdős 1967, Simonovits 1968): for every $`q \ge 2`$ and $`\zeta \gt 0`$, there exist $`\xi = \xi(q, \zeta) \gt 0`$ and $`N_{\mathrm{ES}}(q, \zeta)`$ such that every $`K_{q+1}`$-free graph $`F`$ on $`N \ge N_{\mathrm{ES}}`$ vertices with $`\lvert E(F)\rvert \ge \bigl(\frac{q - 1}{2q} - \xi\bigr) N^2`$ admits a vertex partition $`V(F) = C_1 \sqcup \cdots \sqcup C_q`$ with $`\lvert E(F) \triangle E(K(C_1, \dots, C_q))\rvert \le \zeta N^2`$. Since $`\lvert E(K(C_1, \dots, C_q))\rvert = \frac{q - 1}{2q} N^2 - \frac{1}{2}\sum_{i = 1}^q \bigl(\lvert C_i\rvert - \frac{N}{q}\bigr)^2`$, this automatically implies $`\lvert\lvert C_i\rvert - \frac{N}{q}\rvert \le \sqrt{2(\xi + \zeta)}\,N`$ for every $`i \in \{1, \dots, q\}`$.
- **Kővári–Sós–Turán Theorem** (Colloq. Math. **3** (1954), 50–57): for every integer $`m \ge 1`$, $`\mathop{\mathrm{ex}}(M, K_{m, m}) = o_m(M^2)`$.
- **Maclaurin's Inequality**: for nonnegative reals $`z_1, \dots, z_q`$ summing to $`M`$ and $`1 \le t \le q`$, the $`t`$-th elementary symmetric polynomial satisfies $`e_t(z_1, \dots, z_q) \le \binom{q}{t}(M / q)^t`$.

---

## 3. Setup and constant hierarchy

The rest of the paper proves the upper bound in Theorem 1. Fix $`r \ge 3`$ and a finite simple graph $`G`$ with $`\chi(G) = k \gt r`$. Let

```math
q := k - 2 \ge r - 1 \ge 2, \qquad d := r - 2 \ge 1, \qquad \mu := m^*(G) \ge m^\prime(G) \ge 1.
```

By the definition of $`m^*(G)`$, fix an independent set $`U \subseteq V(G)`$ and a proper colouring $`V(G_0) = V_1 \sqcup V_2 \sqcup \cdots \sqcup V_{k - 1}`$ of $`G_0 := G \setminus U`$ whose edge set $`Z := E_{G_0}(V_1, V_2)`$ between $`V_1`$ and $`V_2`$ satisfies $`\lvert Z\rvert = \mu`$. Since $`\chi(G_0) \le k - 1 \lt \chi(G)`$, we have $`u := \lvert U\rvert \ge 1`$. Set

```math
v_G := \lvert V(G)\rvert, \qquad e_G := \lvert E(G)\rvert, \qquad v_{G^r} := \lvert V(G^r)\rvert = v_G + (r - 2)e_G, \qquad K := v_G + e_G + \mu,
```

and define the Turán density constant

```math
\beta := \binom{k - 2}{r - 1}\frac{(r - 1)!}{(k - 2)^{r - 1}} = \binom{q - 1}{d}\frac{d!}{q^d} \in (0, 1).
```

Indeed, $`\binom{q}{r - 1}(r - 1)!/q^{r - 1} = q(q - 1)\cdots(q - r + 2)/q^{r - 1} = (q - 1)\cdots(q - d)/q^d = \binom{q - 1}{d}d!/q^d`$, and $`0 \lt \beta \lt 1`$ because $`q \ge r - 1 \ge 2`$. Note that

```math
\binom{k - 2}{r - 1}\left(\frac{n}{k - 2}\right)^{r - 1} = \beta\binom{n}{r - 1} + O_{k,r}(n^{r - 2}).
```

Set the explicit auxiliary constants $`C_{k, r} := q^d\bigl(3 + 2^d\binom{q}{d}\bigr)`$ and $`C^\prime_{k, r} := 3 + 2d!\bigl(1 + 2^d\binom{q}{d}\bigr)`$. Now choose positive constants strictly in the following acyclic order, depending only on $`G`$ and $`r`$:

1. $`\theta_1 := \frac{1}{8 k v_G} \in (0, 1/4)`$.
2. $`\alpha := \frac{\beta}{100 v_G}`$.
3. $`c_3 := \min\bigl\{\frac{\theta_1}{3k},\ \frac{\alpha}{4k}\bigr\}`$.
4. $`c_{\mathrm{univ}} := \bigl(\frac{c_3^q}{2}\bigr)^{v_G}`$ and $`M_6 := \lceil 2 v_G / c_3^q \rceil`$.
5. $`\varepsilon_1 := \frac{\beta c_{\mathrm{univ}}}{12 u q}`$.
6. $`\tau := \min\bigl\{\frac{1}{24 k^2},\ \frac{\beta \varepsilon_1}{300 (r - 1)!},\ \frac{c_{\mathrm{univ}}^2}{32 k^4 v_G^2},\ \frac{\theta_1}{20 k^2},\ \frac{\theta_1}{3 C_{k, r}},\ \frac{\alpha}{4 C^\prime_{k, r}}\bigr\}`$.
7. Set $`\zeta := \tau^2 / 4 \lt \tau / 4`$, and let $`\xi_{\mathrm{ES}} := \min\bigl\{\xi(q, \zeta),\ \tau^2 / 4\bigr\} \gt 0`$, where $`\xi(q, \zeta)`$ is the constant from the Erdős–Simonovits Stability Theorem for $`K_{q+1}`$-free graphs with error parameter $`\zeta`$. Note that $`\sqrt{2(\xi_{\mathrm{ES}} + \zeta)} \le \tau`$. Choose $`\eta_3 \in (0, \beta / 6)`$ small enough that
   $`\displaystyle 1 - \left(1 - \frac{3\eta_3}{\beta}\right)^{\frac{1}{r - 1}} \le \frac{\tau}{4} \qquad\text{and}\qquad \left(1 - \left(1 - \frac{3\eta_3}{\beta}\right)^{\frac{2}{r - 1}}\right)\frac{q - 1}{2q} \le \xi_{\mathrm{ES}}.`$
8. $`\eta_1 := \min\bigl\{\frac{\tau}{4},\ \frac{\eta_3}{2(r - 1)!}\bigr\}`$.
9. $`\delta_{\mathrm{GRL}} := \delta_{\mathrm{GRL}}(k - 1, \eta_1) \gt 0`$ from the Graph Removal Lemma (valid since $`k - 1 \ge 3`$).
10. $`B_0 := \lfloor (u - 1) / \delta_{\mathrm{GRL}}\rfloor + 1`$.
11. Finally, fix an integer $`s_0 = s_0(G, r)`$ satisfying
    $`\displaystyle s_0 \ge \max\left\{\frac{4(K + B_0)}{\eta_3},\ \frac{40 K}{\beta \varepsilon_1},\ \frac{100 K v_G}{\beta},\ \frac{3 C_{k, r} K}{\theta_1},\ \frac{4 u}{\beta},\ 4(\mu + u)\right\}.`$

Now fix an arbitrary integer $`s \ge s_0`$ and an arbitrary error tolerance $`\gamma \in (0, 1)`$. Set

```math
\varepsilon := \frac{\gamma}{20 r! s}, \qquad \delta^\prime := \frac{\delta_{\mathrm{GRL}}}{2 s \binom{s}{u}}, \qquad \lambda := (\mu - 1) + (s - \mu + 1)\beta.
```

Observe that $`\lambda = s\beta + (\mu - 1)(1 - \beta) \ge s\beta`$ because $`\mu \ge 1`$ and $`\beta \lt 1`$. Suppose for contradiction that for arbitrarily large $`n`$, there exists an $`n`$-vertex $`\{G^r, M_{s+1}^r\}`$-free $`r`$-graph $`H`$ with

```math
\lvert E(H)\rvert \ge (\lambda + \gamma)\binom{n}{r - 1}.
```

We derive a contradiction for all $`n \ge n_0(G, r, s, \gamma)`$.

---

## 4. Core extraction and minimum weighted-degree cleaning

### Lemma 2 (Core and cleaned vertex set)
*For all sufficiently large $`n`$, there exist disjoint vertex subsets $`A, C^* \subseteq V(H)`$ with $`\lvert A\rvert = s`$ and $`N := \lvert C^*\rvert \ge \bigl(\frac{\gamma}{4s}\bigr)^{1/(r - 1)} n`$ such that, writing $`L_a^* := \{e \in \binom{C^*}{r - 1} : e \cup \{a\} \in E(H)\}`$ for $`a \in A`$ and $`d(e) := \lvert\{a \in A : e \in L_a^*\}\rvert`$ for $`e \in \binom{C^*}{r - 1}`$,*

1. *$`\sum_{e \in \binom{C^*}{r - 1}} d(e) \ge \bigl(\lambda + \frac{\gamma}{2}\bigr)\binom{N}{r - 1}`$, and*
2. *for every vertex $`v \in C^*`$, the weighted degree $`w_{C^*}(v) := \sum_{e \in \binom{C^*}{r - 1},\, v \in e} d(e) = \sum_{a \in A} d_{L_a^*}(v)`$ satisfies*
   $`\displaystyle w_{C^*}(v) \gt \left(\lambda + \frac{\gamma}{2}\right)\binom{N - 1}{r - 2} \gt s\beta\binom{N - 1}{r - 2}.`$

*Proof.* Let $`A_{\mathrm{high}} := \{v \in V(H) : d_H(v) \ge \varepsilon n^{r - 1}\}`$. We claim $`\lvert A_{\mathrm{high}}\rvert \le s`$. Otherwise pick $`s + 1`$ distinct vertices $`v_1, \dots, v_{s+1} \in A_{\mathrm{high}}`$ and greedily select pairwise disjoint hyperedges $`h_1, \dots, h_{s+1} \in E(H)`$ with $`v_i \in h_i`$ and $`h_i \cap (\{v_1, \dots, v_{s+1}\} \setminus \{v_i\}) = \emptyset`$. At step $`i`$, at most $`s + r(i - 1) \le (r + 1)s`$ vertices are forbidden, so at most $`(r + 1)s\binom{n - 2}{r - 2}`$ hyperedges containing $`v_i`$ are blocked; for large $`n`$ this is strictly less than $`\varepsilon n^{r - 1}`$, producing $`M_{s+1}^r \subseteq H`$, a contradiction.

Pad $`A_{\mathrm{high}}`$ arbitrarily to a set $`A \subseteq V(H)`$ of size $`s`$, and set $`C := V(H) \setminus A`$ ($`\lvert C\rvert = n - s`$). Let $`M`$ be a maximal matching in $`H[C]`$. Since $`H`$ is $`M_{s+1}^r`$-free, $`\lvert M\rvert \le s`$, so $`\lvert V(M)\rvert \le r s`$. Every hyperedge of $`H[C]`$ meets $`V(M) \subseteq C \subseteq V(H) \setminus A_{\mathrm{high}}`$, whence

```math
\lvert E(H[C])\rvert \le \sum_{v \in V(M)} d_H(v) \lt r s \varepsilon n^{r - 1} = \frac{\gamma}{20}\frac{n^{r - 1}}{(r - 1)!} \le \frac{\gamma}{10}\binom{n}{r - 1}
```

for large $`n`$. Moreover, the number of hyperedges of $`H`$ meeting $`A`$ in at least two vertices is at most $`\binom{s}{2}\binom{n - 2}{r - 2} \le \frac{\gamma}{10}\binom{n}{r - 1}`$ for large $`n`$. Counting the remaining hyperedges (those meeting $`A`$ in exactly one vertex) via $`L_a := \{e \in \binom{C}{r - 1} : e \cup \{a\} \in E(H)\}`$ and $`d(e) := \lvert\{a \in A : e \in L_a\}\rvert`$ gives

```math
\sum_{e \in \binom{C}{r - 1}} d(e) \ge \left(\lambda + \frac{4\gamma}{5}\right)\binom{n}{r - 1} \ge \left(\lambda + \frac{4\gamma}{5}\right)\binom{\lvert C\rvert}{r - 1}.
```

For any subset $`C^\prime \subseteq C`$ of size $`m`$, define the excess

```math
\Phi(C^\prime) := \sum_{e \in \binom{C^\prime}{r - 1}} d(e) - \left(\lambda + \frac{\gamma}{2}\right)\binom{m}{r - 1}.
```

Initially $`\Phi(C) \ge \frac{3\gamma}{10}\binom{n - s}{r - 1} \gt 0`$. Repeatedly delete from $`C^\prime`$ any vertex $`v \in C^\prime`$ with $`w_{C^\prime}(v) \le \bigl(\lambda + \frac{\gamma}{2}\bigr)\binom{\lvert C^\prime\rvert - 1}{r - 2}`$. By Pascal's identity $`\binom{m}{r - 1} - \binom{m - 1}{r - 1} = \binom{m - 1}{r - 2}`$, each deletion satisfies

```math
\Phi(C^\prime \setminus \{v\}) = \Phi(C^\prime) + \left(\lambda + \frac{\gamma}{2}\right)\binom{m - 1}{r - 2} - w_{C^\prime}(v) \ge \Phi(C^\prime).
```

Let $`C^*`$ be the set remaining at termination, with $`N := \lvert C^*\rvert`$. Then $`\Phi(C^*) \ge \Phi(C) \ge \frac{3\gamma}{10}\binom{n - s}{r - 1} \gt 0`$, so (1) holds and every $`v \in C^*`$ satisfies (2). Finally, since $`d(e) \le s`$ for all $`e`$,

```math
s\binom{N}{r - 1} \ge \sum_{e \in \binom{C^*}{r - 1}} d(e) \gt \Phi(C^*) \ge \frac{3\gamma}{10}\binom{n - s}{r - 1},
```

which implies $`N \ge \bigl(\frac{\gamma}{4s}\bigr)^{1/(r - 1)} n`$ for all sufficiently large $`n`$. $`\square`$

---

## 5. Heavy shadow, link-support graph, and global stability

Work on $`A`$ and $`C^*`$ from Lemma 2, with $`N = \lvert C^*\rvert \to \infty`$ as $`n \to \infty`$. Define

```math
E_2^* := \left\{e \in \binom{C^*}{r - 1} : d(e) \ge K\right\}.
```

For each $`a \in A`$ and each vertex $`v \in C^*`$, let $`L_a^*(v) := \{T \in \binom{C^* \setminus \{v\}}{r - 2} : \{v\} \cup T \in L_a^*\}`$ be the link $`(r - 2)`$-graph of $`v`$ in $`L_a^*`$. For each pair $`\{x, y\} \in \binom{C^*}{2}`$, when $`r \ge 4`$ let $`L_a^*(\{x, y\}) := \{T \in \binom{C^* \setminus \{x, y\}}{r - 3} : \{x, y\} \cup T \in L_a^*\}`$. Write $`\nu(\mathcal{H})`$ for the matching number of a hypergraph $`\mathcal{H}`$.

- Call a pair $`\{x, y\} \in \binom{C^*}{2}`$ **$`a`$-heavy** if $`\{x, y\} \in L_a^*`$ (when $`r = 3`$), or $`\nu(L_a^*(\{x, y\})) \ge v_{G^r}`$ (when $`r \ge 4`$).
- Define the **heavy 2-shadow** $`\Gamma`$ on vertex set $`C^*`$ by putting $`\{x, y\} \in E(\Gamma)`$ if and only if $`\{x, y\}`$ is $`a`$-heavy for at least $`K`$ vertices $`a \in A`$.
- Let $`E_2^\prime := \{e \in E_2^* : \binom{e}{2} \subseteq E(\Gamma)\}`$ be the subset of $`E_2^*`$ consisting of $`(r - 1)`$-cliques of $`\Gamma`$.
- For each $`a \in A`$, define its **active support** $`C_a := \{v \in C^* : \nu(L_a^*(v)) \ge v_{G^r}\}`$ and reduced link $`L_a^\circ := L_a^*[C_a]`$. For each $`u`$-subset $`A_U \in \binom{A}{u}`$, define the common active support $`S(A_U) := \bigcap_{a \in A_U} C_a`$.

### Lemma 3 (Shadow and support truncation bounds)
*We have:*

1. *$`\lvert E_2^* \setminus E_2^\prime\rvert \le s(r - 3) v_{G^r} N^{r - 2}`$ (and $`E_2^* = E_2^\prime`$ when $`r = 3`$).*
2. *For every $`a \in A`$, $`\lvert L_a^* \setminus L_a^\circ\rvert \le (r - 2) v_{G^r} N^{r - 2}`$.*

*Proof.* For (1), if $`r = 3`$ then every $`e = \{x, y\} \in E_2^*`$ lies in $`L_a^*`$ for at least $`K`$ vertices $`a \in A`$, so $`\{x, y\} \in E(\Gamma)`$ and $`E_2^* \setminus E_2^\prime = \emptyset`$. If $`r \ge 4`$ and $`e \in E_2^* \setminus E_2^\prime`$, then some pair $`\{x, y\} \in \binom{e}{2}`$ is not in $`E(\Gamma)`$. Since $`e \in L_a^*`$ for at least $`K`$ vertices $`a \in A`$ whereas $`\{x, y\}`$ is $`a`$-heavy for fewer than $`K`$ vertices $`a \in A`$, there exists $`a \in A`$ such that $`e \in L_a^*`$ and $`\nu(L_a^*(\{x, y\})) \lt v_{G^r}`$. A maximal matching in the $`(r - 3)`$-graph $`L_a^*(\{x, y\})`$ covers at most $`(r - 3)(v_{G^r} - 1)`$ vertices, and every edge of $`L_a^*(\{x, y\})`$ meets this cover; thus $`\lvert L_a^*(\{x, y\})\rvert \le (r - 3) v_{G^r} \binom{N - 3}{r - 4}`$. Summing over all $`a \in A`$ and $`\{x, y\} \in \binom{C^*}{2}`$ gives

```math
\lvert E_2^* \setminus E_2^\prime\rvert \le s\binom{N}{2}(r - 3)v_{G^r}\binom{N - 3}{r - 4} \le s(r - 3)v_{G^r} N^{r - 2}.
```

For (2), if $`v \in C^* \setminus C_a`$, then $`\nu(L_a^*(v)) \lt v_{G^r}`$, so a maximal matching in the $`(r - 2)`$-graph $`L_a^*(v)`$ covers at most $`(r - 2)(v_{G^r} - 1)`$ vertices, whence $`d_{L_a^*}(v) \le (r - 2)v_{G^r}\binom{N - 2}{r - 3}`$ (for $`r = 3`$, $`\binom{N - 2}{0} = 1`$ and $`d_{L_a^*}(v) = \nu(L_a^*(v)) \lt v_{G^3}`$). Summing over $`v \in C^* \setminus C_a`$ yields $`\lvert L_a^* \setminus L_a^\circ\rvert \le N(r - 2)v_{G^r}\binom{N - 2}{r - 3} \le (r - 2)v_{G^r} N^{r - 2}`$. $`\square`$

### Lemma 4 (Key embedding criterion)
*For every $`u`$-subset $`A_U \in \binom{A}{u}`$, the induced graph $`\Gamma[S(A_U)]`$ contains no copy of $`K(k - 1; v_G)`$.*

*Proof.* Suppose for contradiction that $`\Gamma[S(A_U)]`$ contains a copy of $`K(k - 1; v_G)`$ with pairwise disjoint parts $`W_1, \dots, W_{k - 1} \subseteq S(A_U)`$ of size $`v_G`$. Embed $`U`$ bijectively onto $`A_U`$, and embed the colour classes $`V_1, \dots, V_{k - 1}`$ of $`G_0 = G \setminus U`$ injectively into $`W_1, \dots, W_{k - 1}`$ respectively. Denote the image of $`x \in V(G)`$ by $`\varphi(x)`$.

We now greedily construct pairwise vertex-disjoint expansions for all edges of $`G`$, keeping track of the set $`R`$ of all vertices already used (initially $`R = \varphi(V(G))`$, and at every intermediate step before the last edge is expanded, $`\lvert R\rvert \le v_{G^r} - (r - 2) \lt v_{G^r}`$):

1. *Edges of $`G_0`$:* Consider each $`xy \in E(G_0)`$ in turn. Since $`x`$ and $`y`$ lie in distinct colour classes of $`G_0`$, $`\{\varphi(x), \varphi(y)\} \in E(\Gamma)`$, so $`\{\varphi(x), \varphi(y)\}`$ is $`a`$-heavy for at least $`K`$ vertices $`a \in A`$. At most $`u + (\lvert E(G_0)\rvert - 1) \lt K`$ vertices of $`A`$ currently belong to $`R`$, so we may pick a vertex $`a_{xy} \in A \setminus R`$ for which $`\{\varphi(x), \varphi(y)\}`$ is $`a_{xy}`$-heavy. If $`r = 3`$, add the hyperedge $`\{a_{xy}, \varphi(x), \varphi(y)\} \in E(H)`$ and add $`a_{xy}`$ to $`R`$. If $`r \ge 4`$, since $`\nu(L_{a_{xy}}^*(\{\varphi(x), \varphi(y)\})) \ge v_{G^r} \gt \lvert R\rvert`$, there is an $`(r - 3)`$-edge $`T_{xy} \in L_{a_{xy}}^*(\{\varphi(x), \varphi(y)\})`$ disjoint from $`R`$; add the hyperedge $`\{a_{xy}, \varphi(x), \varphi(y)\} \cup T_{xy} \in E(H)`$ and add $`\{a_{xy}\} \cup T_{xy}`$ to $`R`$.
2. *Edges between $`U`$ and $`V(G_0)`$:* Consider each $`xy \in E(G)`$ with $`x \in U`$ and $`y \in V(G_0)`$. Then $`\varphi(x) \in A_U`$ and $`\varphi(y) \in S(A_U) \subseteq C_{\varphi(x)}`$, so $`\nu(L_{\varphi(x)}^*(\varphi(y))) \ge v_{G^r} \gt \lvert R\rvert`$. Pick an $`(r - 2)`$-edge $`T_{xy} \in L_{\varphi(x)}^*(\varphi(y))`$ disjoint from $`R`$, add the hyperedge $`\{\varphi(x), \varphi(y)\} \cup T_{xy} \in E(H)`$, and add $`T_{xy}`$ to $`R`$.

Since $`U`$ is independent in $`G`$, this expands every edge of $`G`$ with pairwise disjoint fresh $`(r - 2)`$-sets outside $`\varphi(V(G))`$, yielding a copy of $`G^r`$ in $`H`$, a contradiction. $`\square`$

### Lemma 5 (Global stability of $`\Gamma`$ and $`E_2^*`$)
*For all sufficiently large $`n`$, there exists a partition $`\mathcal{P} = (C_1, \dots, C_q)`$ of $`C^*`$ into $`q = k - 2`$ parts such that, writing $`T(\mathcal{P}) := K(C_1, \dots, C_q)`$,*

1. *$`\lvert \lvert C_i\rvert - N / q\rvert \le \tau N`$ for every $`i \in \{1, \dots, q\}`$,*
2. *$`\lvert E(\Gamma) \triangle E(T(\mathcal{P}))\rvert \le \tau N^2`$ (in particular $`\lvert E_2^*\rvert \le (\beta + 3(r - 1)!\tau)\binom{N}{r - 1}`$), and*
3. *the set $`A_{\mathrm{full}} := \bigl\{a \in A : \lvert E_2^* \setminus L_a^*\rvert \le \varepsilon_1 \binom{N}{r - 1}\bigr\}`$ satisfies $`\lvert A \setminus A_{\mathrm{full}}\rvert \le \frac{\beta}{25} s`$.*

*Proof.* By Lemma 4, for every $`A_U \in \binom{A}{u}`$ the graph $`\Gamma[S(A_U)]`$ (padded with $`N - \lvert S(A_U)\rvert`$ isolated vertices to an $`N`$-vertex graph) is $`K(k - 1; v_G)`$-free. By Erdős (1964), for all sufficiently large $`N`$,

```math
k_{k - 1}\bigl(\Gamma[S(A_U)]\bigr) \lt \delta^\prime N^{k - 1} \qquad \text{for every } A_U \in \binom{A}{u}.
```

We now bound $`\sum_{a \in A} k_{k - 1}(\Gamma[C_a])`$. Any $`(k - 1)`$-clique $`Q \in K_{k - 1}(\Gamma)`$ either satisfies $`\lvert\{a \in A : Q \subseteq C_a\}\rvert \le u - 1`$ (contributing at most $`u - 1`$ to the sum), or lies in $`K_{k - 1}(\Gamma[S(A_U)])`$ for at least one $`A_U \in \binom{A}{u}`$ (contributing at most $`s`$ to the sum). Therefore, using our choice $`\delta^\prime = \delta_{\mathrm{GRL}} / (2 s \binom{s}{u})`$,

```math
\sum_{a \in A} k_{k - 1}(\Gamma[C_a]) \le (u - 1)\binom{N}{k - 1} + s\sum_{A_U \in \binom{A}{u}} k_{k - 1}\bigl(\Gamma[S(A_U)]\bigr) \lt \left(u - 1 + \frac{\delta_{\mathrm{GRL}}}{2}\right) N^{k - 1}.
```

Define $`A_{\mathrm{good}} := \{a \in A : k_{k - 1}(\Gamma[C_a]) \lt \delta_{\mathrm{GRL}} N^{k - 1}\}`$. By Markov's inequality,

```math
\lvert A \setminus A_{\mathrm{good}}\rvert \lt \frac{u - 1}{\delta_{\mathrm{GRL}}} + \frac{1}{2} \lt B_0 + \frac{1}{2}.
```

The left side is an integer, so it is at most $`B_0`$.

Next, bound $`\sum_{a \in A_{\mathrm{good}}} \lvert L_a^\circ \cap E_2^\prime\rvert`$ from below. By Lemma 2(1), $`\sum_{e \in \binom{C^*}{r - 1}} d(e) \ge s\beta\binom{N}{r - 1}`$. Edges $`e \notin E_2^*`$ have $`d(e) \le K - 1`$ and contribute at most $`(K - 1)\binom{N}{r - 1}`$. By Lemma 3, pairs $`(a, e)`$ with $`e \in E_2^* \setminus E_2^\prime`$ or $`e \in L_a^* \setminus L_a^\circ`$ number $`O_{G,r,s}(N^{r - 2})`$, and vertices $`a \in A \setminus A_{\mathrm{good}}`$ contribute at most $`B_0\binom{N}{r - 1}`$. Hence, for large $`N`$,

```math
\sum_{a \in A_{\mathrm{good}}} \lvert L_a^\circ \cap E_2^\prime\rvert \ge \bigl(s\beta - K - B_0 - o(1)\bigr)\binom{N}{r - 1}.
```

Since $`0 \lt \lvert A_{\mathrm{good}}\rvert \le s`$ and $`s \ge s_0 \ge 4(K + B_0)/\eta_3`$, averaging over $`a \in A_{\mathrm{good}}`$ gives a vertex $`a_0 \in A_{\mathrm{good}}`$ with

```math
\lvert L_{a_0}^\circ \cap E_2^\prime\rvert \ge \left(\beta - \frac{K + B_0}{s} - o(1)\right)\binom{N}{r - 1} \ge (\beta - \eta_3)\binom{N}{r - 1}.
```

Because $`a_0 \in A_{\mathrm{good}}`$, padding $`\Gamma[C_{a_0}]`$ with $`N - \lvert C_{a_0}\rvert`$ isolated vertices and applying the Graph Removal Lemma deletes at most $`\eta_1 N^2`$ edges from $`\Gamma[C_{a_0}]`$ to produce a $`K_{k - 1}`$-free subgraph $`\Gamma_{a_0}^* \subseteq \Gamma[C_{a_0}]`$ on vertex set $`C_{a_0}`$. Deleting at most $`\eta_1 N^2`$ edges destroys at most $`\eta_1 N^2 \binom{N}{r - 3} \le \eta_1 N^{r - 1} \le 2(r - 1)!\eta_1\binom{N}{r - 1} \le \eta_3\binom{N}{r - 1}`$ copies of $`K_{r - 1}`$ (for large $`N`$). Since every $`e \in L_{a_0}^\circ \cap E_2^\prime`$ is an $`(r - 1)`$-clique in $`\Gamma[C_{a_0}]`$, we obtain

```math
k_{r - 1}(\Gamma_{a_0}^*) \ge (\beta - 2\eta_3)\binom{N}{r - 1} \ge \left(1 - \frac{3\eta_3}{\beta}\right)\binom{q}{r - 1}\left(\frac{N}{q}\right)^{r - 1}
```

for large $`N`$. Since $`\Gamma_{a_0}^*`$ is $`K_{q+1}`$-free ($`q = k - 2 \ge r - 1 \ge 2`$), the Fisher–Ryan Theorem applied on vertex set $`C_{a_0}`$ yields

```math
\left(1 - \frac{3\eta_3}{\beta}\right)^{\frac{1}{r - 1}} \frac{N}{q} \le \left(\frac{k_{r - 1}(\Gamma_{a_0}^*)}{\binom{q}{r - 1}}\right)^{\frac{1}{r - 1}} \le \left(\frac{k_2(\Gamma_{a_0}^*)}{\binom{q}{2}}\right)^{\frac{1}{2}} \le \frac{\lvert C_{a_0}\rvert}{q}.
```

Reading off the outer and middle inequalities gives, by our choice of $`\eta_3`$,

```math
\lvert C_{a_0}\rvert \ge \left(1 - \frac{3\eta_3}{\beta}\right)^{\frac{1}{r - 1}} N \ge \left(1 - \frac{\tau}{4}\right) N
```

and

```math
\lvert E(\Gamma_{a_0}^*)\rvert = k_2(\Gamma_{a_0}^*) \ge \left(1 - \frac{3\eta_3}{\beta}\right)^{\frac{2}{r - 1}}\frac{q - 1}{2q} N^2 \ge \left(\frac{q - 1}{2q} - \xi_{\mathrm{ES}}\right) N^2.
```

Viewing $`\Gamma_{a_0}^*`$ as a $`K_{q+1}`$-free graph on $`C^*`$ (with vertices in $`C^* \setminus C_{a_0}`$ isolated), the Erdős–Simonovits Stability Theorem yields a partition $`\mathcal{P} = (C_1, \dots, C_q)`$ of $`C^*`$ satisfying $`\lvert E(\Gamma_{a_0}^*) \triangle E(T(\mathcal{P}))\rvert \le \zeta N^2 \lt \frac{\tau}{4} N^2`$ and $`\lvert\lvert C_i\rvert - N/q\rvert \le \sqrt{2(\xi_{\mathrm{ES}} + \zeta)}\,N \le \tau N`$ for all $`i`$, proving (1).

Since $`\lvert C^* \setminus C_{a_0}\rvert \le \frac{\tau}{4} N`$, at most $`\frac{\tau}{4} N^2`$ edges of $`\Gamma`$ meet $`C^* \setminus C_{a_0}`$, while at most $`\eta_1 N^2 \le \frac{\tau}{4} N^2`$ edges of $`\Gamma[C_{a_0}]`$ were removed to obtain $`\Gamma_{a_0}^*`$. Hence

```math
\lvert E(\Gamma) \triangle E(T(\mathcal{P}))\rvert \le \lvert E(\Gamma) \setminus E(\Gamma[C_{a_0}])\rvert + \lvert E(\Gamma[C_{a_0}]) \setminus E(\Gamma_{a_0}^*)\rvert + \lvert E(\Gamma_{a_0}^*) \triangle E(T(\mathcal{P}))\rvert \le \frac{3\tau}{4} N^2 \lt \tau N^2.
```

Now every $`e \in E_2^\prime \setminus \mathcal{K}_{r - 1}(C_1, \dots, C_q)`$ is an $`(r - 1)`$-clique of $`\Gamma`$ containing at least one edge of $`E(\Gamma) \setminus E(T(\mathcal{P}))`$, so

```math
\lvert E_2^\prime \setminus \mathcal{K}_{r - 1}(C_1, \dots, C_q)\rvert \le \tau N^2 \binom{N}{r - 3} \le \tau N^{r - 1} \le 2(r - 1)!\tau\binom{N}{r - 1}
```

for large $`N`$. By Maclaurin's inequality, $`\lvert \mathcal{K}_{r - 1}(C_1, \dots, C_q)\rvert \le \binom{q}{r - 1}(N/q)^{r - 1} = \beta\binom{N}{r - 1} + O_{k,r}(N^{r - 2})`$, and by Lemma 3(1), $`\lvert E_2^* \setminus E_2^\prime\rvert = O_{G,r,s}(N^{r - 2})`$. Summing gives $`\lvert E_2^*\rvert \le (\beta + 3(r - 1)!\tau)\binom{N}{r - 1}`$, proving (2).

Finally, since $`\sum_{e \in E_2^*} d(e) \ge \sum_{e \in \binom{C^*}{r - 1}} d(e) - (K - 1)\binom{N}{r - 1} \ge (s\beta - K)\binom{N}{r - 1}`$, we have

```math
\sum_{a \in A}\lvert E_2^* \setminus L_a^*\rvert = s\lvert E_2^*\rvert - \sum_{e \in E_2^*} d(e) \le \bigl(3(r - 1)!\tau s + K\bigr)\binom{N}{r - 1}.
```

By Markov's inequality, our choice $`\tau \le \frac{\beta\varepsilon_1}{300(r - 1)!}`$, and $`s \ge s_0 \ge \frac{40K}{\beta\varepsilon_1}`$,

```math
\lvert A \setminus A_{\mathrm{full}}\rvert \le \frac{3(r - 1)!\tau}{\varepsilon_1} s + \frac{K}{\varepsilon_1} \le \frac{\beta}{100} s + \frac{\beta}{40} s \lt \frac{\beta}{25} s,
```

establishing (3). $`\square`$

---

## 6. Removing shadow-bad and universal vertices, and refining the partition

Fix the partition $`\mathcal{P} = (C_1, \dots, C_q)`$ from Lemma 5. For each vertex $`v \in C^*`$ and $`j \in \{1, \dots, q\}`$, set $`x_j(v) := \lvert N_\Gamma(v) \cap C_j\rvert / \lvert C_j\rvert \in [0, 1]`$. Define the sets of shadow-bad and universal vertices:

```math
B_{\mathrm{shadow}} := \left\{v \in C^* : d_{E_2^* \setminus E_2^\prime}(v) \ge \tau\binom{N - 1}{r - 2}\right\},
```

```math
Z_{\mathrm{univ}} := \bigl\{v \in C^* \setminus B_{\mathrm{shadow}} : x_j(v) \ge c_3 \text{ for all } j \in \{1, \dots, q\}\bigr\}.
```

### Lemma 6 (Boundedness of $`B_{\mathrm{shadow}}`$ and $`Z_{\mathrm{univ}}`$)
*For all sufficiently large $`n`$,*

1. *$`\lvert B_{\mathrm{shadow}}\rvert \le \frac{2(r - 1)! s(r - 3) v_{G^r}}{\tau}`$ (and $`B_{\mathrm{shadow}} = \emptyset`$ when $`r = 3`$), and*
2. *$`\lvert Z_{\mathrm{univ}}\rvert \lt \binom{s}{u} M_6`$ (a constant independent of $`n`$).*

*Proof.* For (1), double-counting incidences with $`E_2^* \setminus E_2^\prime`$ via Lemma 3(1) gives

```math
\lvert B_{\mathrm{shadow}}\rvert \cdot \tau\binom{N - 1}{r - 2} \le (r - 1)\lvert E_2^* \setminus E_2^\prime\rvert \le (r - 1)s(r - 3)v_{G^r} N^{r - 2},
```

which gives the stated bound once $`N^{r - 2} \le 2(r - 2)!\binom{N - 1}{r - 2}`$.

For (2), first note that for every $`v \in C^*`$, defining $`N_1(v) := \{a \in A : d_{L_a^*}(v) \ge \frac{\beta}{4}\binom{N - 1}{r - 2}\}`$, Lemma 2(2) implies

```math
s\beta\binom{N - 1}{r - 2} \lt \sum_{a \in A} d_{L_a^*}(v) \le \left(\lvert N_1(v)\rvert + \frac{\beta}{4} s\right)\binom{N - 1}{r - 2},
```

so $`\lvert N_1(v)\rvert \gt \frac{3\beta}{4} s`$. Furthermore, for large $`N`$, every $`a \in N_1(v)`$ satisfies $`d_{L_a^*}(v) \ge \frac{\beta}{4}\binom{N - 1}{r - 2} \gt (r - 2)v_{G^r}\binom{N - 2}{r - 3}`$, which forces $`\nu(L_a^*(v)) \ge v_{G^r}`$, i.e., $`v \in C_a`$. By Lemma 5(3) and $`s \ge s_0 \ge 4u/\beta`$,

```math
\lvert N_1(v) \cap A_{\mathrm{full}}\rvert \ge \frac{3\beta}{4} s - \frac{\beta}{25} s \gt \frac{\beta}{4} s \ge u.
```

Suppose for contradiction that $`\lvert Z_{\mathrm{univ}}\rvert \ge \binom{s}{u} M_6`$. Assigning each $`v \in Z_{\mathrm{univ}}`$ a $`u`$-subset of $`N_1(v) \cap A_{\mathrm{full}}`$, the pigeonhole principle produces a single $`u`$-subset $`A_U^\prime \subseteq A_{\mathrm{full}}`$ and a subset $`Z^\prime \subseteq Z_{\mathrm{univ}}`$ of size $`M_6`$ such that $`Z^\prime \subseteq S(A_U^\prime)`$.

Consider the Cartesian product $`P := C_1 \times \cdots \times C_q`$. For each $`z \in Z^\prime`$, let $`N_\Gamma^\times(z) := \prod_{j = 1}^q (N_\Gamma(z) \cap C_j) \subseteq P`$. Because $`z \in Z_{\mathrm{univ}}`$, $`\lvert N_\Gamma^\times(z)\rvert \ge c_3^q \lvert P\rvert`$. For each $`\mathbf{w} \in P`$, let $`d_{Z^\prime}(\mathbf{w}) := \lvert\{z \in Z^\prime : \mathbf{w} \in N_\Gamma^\times(z)\}\rvert`$; then the average satisfies

```math
\bar{d} := \frac{1}{\lvert P\rvert}\sum_{\mathbf{w} \in P} d_{Z^\prime}(\mathbf{w}) = \frac{1}{\lvert P\rvert}\sum_{z \in Z^\prime}\lvert N_\Gamma^\times(z)\rvert \ge c_3^q M_6 \ge 2 v_G.
```

Define $`f(x) := \frac{1}{v_G!}\prod_{j = 0}^{v_G - 1}(x - j)`$ for $`x \ge v_G - 1`$ and $`f(x) := 0`$ for $`0 \le x \lt v_G - 1`$. Then $`f`$ is convex on $`[0, \infty)`$ and $`f(m) = \binom{m}{v_G}`$ for every integer $`m \ge 0`$. By Jensen's inequality and $`\bar{d} - v_G \ge \bar{d}/2 \ge \frac{1}{2} c_3^q M_6`$,

```math
\frac{1}{\lvert P\rvert}\sum_{Z^{\prime\prime} \in \binom{Z^\prime}{v_G}} \left\lvert\bigcap_{z \in Z^{\prime\prime}} N_\Gamma^\times(z)\right\rvert = \frac{1}{\lvert P\rvert}\sum_{\mathbf{w} \in P}\binom{d_{Z^\prime}(\mathbf{w})}{v_G} \ge \binom{\bar{d}}{v_G} = \binom{M_6}{v_G}\prod_{j = 0}^{v_G - 1}\frac{\bar{d} - j}{M_6 - j} \ge \left(\frac{c_3^q}{2}\right)^{v_G}\binom{M_6}{v_G} = c_{\mathrm{univ}}\binom{M_6}{v_G}.
```

Hence there exists a $`v_G`$-subset $`Z^{\prime\prime} \subseteq Z^\prime`$ such that, setting $`D_j := \bigcap_{z \in Z^{\prime\prime}} (N_\Gamma(z) \cap C_j)`$, we have $`\prod_{j = 1}^q \lvert D_j\rvert \ge c_{\mathrm{univ}} \prod_{j = 1}^q \lvert C_j\rvert`$. Since $`\lvert D_j\rvert \le \lvert C_j\rvert`$ for each $`j`$, this forces $`\lvert D_j\rvert \ge c_{\mathrm{univ}} \lvert C_j\rvert`$ for every $`j \in \{1, \dots, q\}`$.

Now bound $`\lvert C^* \setminus S(A_U^\prime)\rvert`$. For every $`w \in C^*`$, Lemma 2(2) implies $`d_{E_2^*}(w) \ge (\beta - K/s)\binom{N - 1}{r - 2} \ge \frac{\beta}{2}\binom{N - 1}{r - 2}`$ (since $`s \ge 2K/\beta`$). For any fixed $`a \in A_U^\prime \subseteq A_{\mathrm{full}}`$ and any $`w \in C^* \setminus C_a`$, we have $`d_{L_a^*}(w) \le (r - 2)v_{G^r}\binom{N - 2}{r - 3} = o(N^{r - 2})`$, so $`w`$ is incident to at least $`\frac{\beta}{3}\binom{N - 1}{r - 2}`$ hyperedges of $`E_2^* \setminus L_a^*`$ for large $`N`$. Double-counting incidences in $`E_2^* \setminus L_a^*`$ gives

```math
\lvert C^* \setminus C_a\rvert \cdot \frac{\beta}{3}\binom{N - 1}{r - 2} \le (r - 1)\lvert E_2^* \setminus L_a^*\rvert \le (r - 1)\varepsilon_1\binom{N}{r - 1} = \varepsilon_1 N\binom{N - 1}{r - 2},
```

whence $`\lvert C^* \setminus C_a\rvert \le \frac{3\varepsilon_1}{\beta} N`$. Summing over $`a \in A_U^\prime`$ yields $`\lvert C^* \setminus S(A_U^\prime)\rvert \le \frac{3 u \varepsilon_1}{\beta} N`$. Set $`D_j^{\mathrm{good}} := (D_j \cap S(A_U^\prime)) \setminus Z^{\prime\prime}`$. Using Lemma 5(1), $`\tau \le \frac{1}{24 k^2} \lt \frac{1}{4q}`$, and $`\varepsilon_1 = \frac{\beta c_{\mathrm{univ}}}{12 u q}`$, we have $`\lvert C_j\rvert \ge (\frac{1}{q} - \tau) N \ge \frac{3 N}{4 q}`$ and $`\frac{3 u \varepsilon_1}{\beta} N = \frac{c_{\mathrm{univ}}}{4q} N`$, so for large $`N`$,

```math
\lvert D_j^{\mathrm{good}}\rvert \ge c_{\mathrm{univ}}\lvert C_j\rvert - \frac{3 u \varepsilon_1}{\beta} N - v_G \ge \frac{c_{\mathrm{univ}}}{2 q} N - v_G \ge \frac{c_{\mathrm{univ}}}{4 q} N \ge \frac{c_{\mathrm{univ}}}{4 k} N \qquad (1 \le j \le q).
```

Pick $`v_G`$ vertices independently and uniformly at random from each $`D_j^{\mathrm{good}}`$ to form tuples $`W_1, \dots, W_q`$. The probability that any two chosen vertices coincide is $`O(1/N) = o(1)`$. By Lemma 5(2), $`\lvert E(T(\mathcal{P})) \setminus E(\Gamma)\rvert \le \tau N^2`$, so for any fixed pair of indices from distinct parts $`i \neq j`$, the probability that the corresponding pair of chosen vertices fails to be an edge of $`\Gamma`$ is at most $`\tau N^2 / (\lvert D_i^{\mathrm{good}}\rvert \lvert D_j^{\mathrm{good}}\rvert) \le 16 k^2 \tau / c_{\mathrm{univ}}^2`$. By a union bound over all $`\binom{q}{2} v_G^2`$ cross-pairs and our choice $`\tau \le c_{\mathrm{univ}}^2 / (32 k^4 v_G^2)`$, the total failure probability is at most

```math
\binom{q}{2} v_G^2 \cdot \frac{16 k^2 \tau}{c_{\mathrm{univ}}^2} + o(1) \lt \frac{1}{2} + o(1) \lt 1
```

for large $`N`$. Thus there exist pairwise disjoint $`v_G`$-sets $`W_1 \subseteq D_1^{\mathrm{good}}, \dots, W_q \subseteq D_q^{\mathrm{good}}`$ (also disjoint from $`Z^{\prime\prime}`$) forming a complete $`q`$-partite subgraph in $`\Gamma`$. Because every vertex of $`W_j \subseteq D_j`$ is adjacent in $`\Gamma`$ to every vertex of $`Z^{\prime\prime}`$, the sets $`Z^{\prime\prime}, W_1, \dots, W_q`$ form a copy of $`K(k - 1; v_G)`$ in $`\Gamma[S(A_U^\prime)]`$, contradicting Lemma 4. $`\square`$

### Lemma 7 (Cleanliness and refined partition of $`C^\#`$)
*Set $`C^\# := C^* \setminus (B_{\mathrm{shadow}} \cup Z_{\mathrm{univ}})`$ and $`N^\prime := \lvert C^\#\rvert`$. For all sufficiently large $`n`$, there is a partition $`C^\# = C_1^\# \sqcup \cdots \sqcup C_q^\#`$ such that:*

1. *$`\lvert C_i^\#\rvert \ge \frac{N}{2k}`$ for every $`i \in \{1, \dots, q\}`$,*
2. *for every $`i \in \{1, \dots, q\}`$, every $`v \in C_i^\#`$, and every $`j \in \{1, \dots, q\} \setminus \{i\}`$,*
   $`\displaystyle \lvert N_\Gamma(v) \cap C_j^\#\rvert \ge (1 - 2\theta_1)\lvert C_j^\#\rvert,`$
3. *for every $`v \in C^\#`$, the set of low-degree core vertices $`T(v) := \bigl\{a \in A : d_{L_a^*}(v) \lt \frac{\beta}{2}\binom{N - 1}{r - 2}\bigr\}`$ satisfies $`\lvert T(v)\rvert \le \frac{s}{10 v_G}`$.*

*Proof.* Fix any vertex $`v \in C^\#`$, and write $`x_j := x_j(v) = \lvert N_\Gamma(v) \cap C_j\rvert / \lvert C_j\rvert`$. By Lemma 2(2), edges $`e \notin E_2^*`$ incident to $`v`$ contribute at most $`(K - 1)\binom{N - 1}{d}`$ to $`w_{C^*}(v)`$, so $`d_{E_2^*}(v) \ge (\beta - K/s)\binom{N - 1}{d}`$. Since $`v \notin B_{\mathrm{shadow}}`$,

```math
d_{E_2^\prime}(v) = d_{E_2^*}(v) - d_{E_2^* \setminus E_2^\prime}(v) \ge \left(\beta - \frac{K}{s} - \tau\right)\binom{N - 1}{d}.
```

On the other hand, for every $`e \in E_2^\prime`$ containing $`v`$, the $`d`$-set $`T = e \setminus \{v\}`$ is a $`d`$-clique in $`\Gamma[N_\Gamma(v)]`$. Partition such $`d`$-cliques into:
- *transversal* $`d`$-sets meeting each $`C_j`$ in at most one vertex, whose number is at most
  $`\displaystyle \sum_{1 \le j_1 \lt \cdots \lt j_d \le q}\prod_{t = 1}^d \bigl(x_{j_t}\lvert C_{j_t}\rvert\bigr) \le e_d(x_1, \dots, x_q)\left(\frac{1}{q} + \tau\right)^d N^d;`$
- *non-transversal* $`d`$-cliques containing at least two vertices in some common part $`C_t`$, which therefore contain an edge of $`E(\Gamma) \setminus E(T(\mathcal{P}))`$. When $`r = 3`$ ($`d = 1`$) there are none; when $`r \ge 4`$ ($`d \ge 2`$) their number is at most $`\lvert E(\Gamma) \setminus E(T(\mathcal{P}))\rvert \binom{N}{d - 2} \le \tau N^2 \cdot N^{d - 2} = \tau N^d`$ by Lemma 5(2).

Using $`\tau \le 1/q`$, we have $`(1/q + \tau)^d - 1/q^d = \sum_{m = 1}^d \binom{d}{m} \tau^m / q^{d - m} \le 2^d \tau`$, and $`\beta\binom{N - 1}{d} = \binom{q - 1}{d}(N/q)^d - O(N^{d - 1})`$. Comparing the upper and lower bounds on $`d_{E_2^\prime}(v)`$ and multiplying by $`q^d / N^d`$ gives, for large $`N`$,

```math
e_d(x_1, \dots, x_q) \ge \binom{q - 1}{d} - q^d\left(\frac{K}{s} + \left(3 + 2^d\binom{q}{d}\right)\tau\right) \ge \binom{q - 1}{d} - C_{k, r}\left(\frac{K}{s} + \tau\right).
```

Because $`v \notin Z_{\mathrm{univ}}`$, there exists at least one index $`i^*(v) \in \{1, \dots, q\}`$ with $`x_{i^*(v)} \lt c_3`$. Write $`e_t^{(-i^*)}(x)`$ for the $`t`$-th elementary symmetric polynomial in the $`q - 1`$ variables $`\{x_j : j \neq i^*(v)\}`$ (with $`e_0^{(-i^*)} = 1`$). Then

```math
e_d(x_1, \dots, x_q) = e_d^{(-i^*)}(x) + x_{i^*} e_{d - 1}^{(-i^*)}(x) \le e_d^{(-i^*)}(x) + c_3\binom{q - 1}{d - 1}.
```

Two consequences follow immediately:

- **Degree upper bound:** Since $`e_d^{(-i^*)}(x) \le \binom{q - 1}{d}`$ and $`\frac{d!}{q^d}\binom{q - 1}{d - 1} = \beta\frac{d}{q - d} \le d \le k`$ (as $`q - d = k - r \ge 1`$), for large $`N`$ we obtain
  $`\displaystyle d_{E_2^*}(v) = d_{E_2^\prime}(v) + d_{E_2^* \setminus E_2^\prime}(v) \le \left(\beta + k c_3 + C^\prime_{k, r}\tau\right)\binom{N - 1}{d} \le (\beta + \alpha)\binom{N - 1}{d}`$
  by our choices $`c_3 \le \alpha / (4k)`$ and $`\tau \le \alpha / (4 C^\prime_{k, r})`$.
- **Cleanliness:** Fix any $`j \neq i^*(v)`$. Exactly $`\binom{q - 2}{d - 1}`$ of the $`d`$-subsets of $`\{1, \dots, q\} \setminus \{i^*(v)\}`$ contain $`j`$, and $`\binom{q - 2}{d - 1} \ge 1`$ since $`q - 2 = k - 4 \ge r - 3 = d - 1 \ge 0`$. Bounding each term containing $`x_j`$ by $`x_j`$ and each remaining term by $`1`$ yields $`e_d^{(-i^*)}(x) \le \binom{q - 1}{d} - \binom{q - 2}{d - 1}(1 - x_j)`$. Combining with the lower bound on $`e_d(x)`$ and using $`\binom{q - 1}{d - 1} / \binom{q - 2}{d - 1} = \frac{q - 1}{q - d} \le q - 1 \lt k`$ gives
  $`\displaystyle 1 - x_j \le \frac{c_3\binom{q - 1}{d - 1} + C_{k, r}(K/s + \tau)}{\binom{q - 2}{d - 1}} \le k c_3 + C_{k, r}\left(\frac{K}{s} + \tau\right) \le \theta_1,`$
  by our choices $`c_3 \le \theta_1 / (3k)`$, $`\tau \le \theta_1 / (3 C_{k, r})`$, and $`s \ge s_0 \ge 3 C_{k, r} K / \theta_1`$.

Since $`1 - \theta_1 \gt 3/4 \gt c_3`$, the index $`i^*(v)`$ is uniquely determined for every $`v \in C^\#`$. Define the refined partition $`C_i^\# := \{v \in C^\# : i^*(v) = i\}`$ for $`i = 1, \dots, q`$.

To verify (1) and (2), let $`M_{\mathrm{move}} := \bigcup_{i = 1}^q (C_i \cap C^\# \setminus C_i^\#)`$ be the set of vertices of $`C^\#`$ whose part changed. Every $`v \in M_{\mathrm{move}} \cap C_i`$ has $`i^*(v) \neq i`$, hence $`\lvert N_\Gamma(v) \cap C_i\rvert \ge (1 - \theta_1)\lvert C_i\rvert \ge \frac{3}{4}\bigl(\frac{1}{q} - \tau\bigr) N \ge \frac{N}{2k}`$. Every edge between $`v`$ and $`N_\Gamma(v) \cap C_i`$ belongs to $`E(\Gamma) \setminus E(T(\mathcal{P}))`$, and summing over $`v \in M_{\mathrm{move}}`$ counts each edge at most twice. Thus $`\lvert M_{\mathrm{move}}\rvert \cdot \frac{N}{2k} \le 2\tau N^2`$, so $`\lvert M_{\mathrm{move}}\rvert \le 4k\tau N`$. By Lemma 6, $`\lvert C^* \setminus C^\#\rvert = O_{G,r,s}(1) \le k\tau N`$ for large $`N`$, whence $`\lvert C_j \setminus C_j^\#\rvert \le 5k\tau N`$ and $`\lvert C_j^\# \setminus C_j\rvert \le 4k\tau N`$ for every $`j`$. Using $`\tau \le \frac{1}{24 k^2}`$,

```math
\lvert C_j^\#\rvert \ge \lvert C_j\rvert - 5k\tau N \ge \left(\frac{1}{q} - \tau - 5k\tau\right) N \ge \frac{N}{2k},
```

proving (1). Moreover, for any $`v \in C_i^\#`$ and $`j \neq i`$, using $`\tau \le \theta_1 / (20 k^2)`$,

```math
\lvert N_\Gamma(v) \cap C_j^\#\rvert \ge (1 - \theta_1)\lvert C_j\rvert - 5k\tau N \ge (1 - \theta_1)(\lvert C_j^\#\rvert - 4k\tau N) - 5k\tau N \ge (1 - \theta_1)\lvert C_j^\#\rvert - 9k\tau N \ge (1 - 2\theta_1)\lvert C_j^\#\rvert,
```

proving (2).

Finally, for (3), fix $`v \in C^\#`$. By Lemma 2(2), $`\sum_{a \in A} d_{L_a^* \cap E_2^*}(v) \ge w_{C^*}(v) - (K - 1)\binom{N - 1}{d} \ge (s\beta - K)\binom{N - 1}{d}`$. Since $`d_{L_a^* \cap E_2^*}(v) \le d_{E_2^*}(v) \le (\beta + \alpha)\binom{N - 1}{d}`$ for every $`a \in A`$, we have

```math
\sum_{a \in A}\bigl(d_{E_2^*}(v) - d_{L_a^* \cap E_2^*}(v)\bigr) = s d_{E_2^*}(v) - \sum_{a \in A} d_{L_a^* \cap E_2^*}(v) \le (\alpha s + K)\binom{N - 1}{d}.
```

Every $`a \in T(v)`$ satisfies $`d_{E_2^*}(v) - d_{L_a^* \cap E_2^*}(v) \ge d_{E_2^*}(v) - d_{L_a^*}(v) \ge (\beta - K/s - \beta/2)\binom{N - 1}{d} \ge \frac{\beta}{3}\binom{N - 1}{d}`$ (since $`s \ge 6K/\beta`$). By Markov's inequality, our choice $`\alpha = \beta / (100 v_G)`$, and $`s \ge s_0 \ge 100 K v_G / \beta`$,

```math
\lvert T(v)\rvert \le \frac{3\alpha}{\beta} s + \frac{3K}{\beta} \le \frac{3}{100 v_G} s + \frac{3}{100 v_G} s = \frac{6}{100 v_G} s \lt \frac{s}{10 v_G},
```

proving (3). $`\square`$

---

## 7. Completion of the proof of Theorem 1

We now finish the upper bound using the cleaned set $`C^\# = C_1^\# \sqcup \cdots \sqcup C_q^\#`$ of size $`N^\prime = \lvert C^\#\rvert`$ from Lemma 7.

By Lemma 6, $`\lvert C^* \setminus C^\#\rvert = O_{G,r,s}(1)`$, so deleting $`C^* \setminus C^\#`$ removes at most $`O_{G,r,s}(N^{r - 2})`$ from $`\sum_{e \in \binom{C^*}{r - 1}} d(e)`$. From Lemma 2(1), for all sufficiently large $`n`$,

```math
\sum_{e \in \binom{C^\#}{r - 1}} d(e) \ge \left(\lambda + \frac{\gamma}{3}\right)\binom{N^\prime}{r - 1}.
```

Let $`E_{\mathrm{rb}}^\# := \mathcal{K}_{r - 1}(C_1^\#, \dots, C_q^\#)`$ be the complete $`q`$-partite $`(r - 1)`$-graph on $`(C_1^\#, \dots, C_q^\#)`$, and let

```math
E_1^\# := \left\{e \in \binom{C^\#}{r - 1} : d(e) \ge \mu\right\}.
```

By Maclaurin's inequality,

```math
\lvert E_{\mathrm{rb}}^\#\rvert = e_{r - 1}\bigl(\lvert C_1^\#\rvert, \dots, \lvert C_q^\#\rvert\bigr) \le \binom{q}{r - 1}\left(\frac{N^\prime}{q}\right)^{r - 1} = \beta\binom{N^\prime}{r - 1} + O_{k,r}\bigl((N^\prime)^{r - 2}\bigr).
```

Bounding $`d(e)`$ by $`s`$ on $`E_{\mathrm{rb}}^\# \cup E_1^\#`$ and by $`\mu - 1`$ on $`\binom{C^\#}{r - 1} \setminus (E_{\mathrm{rb}}^\# \cup E_1^\#)`$ gives

```math
\sum_{e \in \binom{C^\#}{r - 1}} d(e) \le (\mu - 1)\binom{N^\prime}{r - 1} + (s - \mu + 1)\lvert E_{\mathrm{rb}}^\#\rvert + (s - \mu + 1)\lvert E_1^\# \setminus E_{\mathrm{rb}}^\#\rvert \le \lambda\binom{N^\prime}{r - 1} + O_{G,r,s}\bigl((N^\prime)^{r - 2}\bigr) + s\lvert E_1^\# \setminus E_{\mathrm{rb}}^\#\rvert.
```

Comparing with the lower bound yields, for large $`n`$,

```math
\lvert E_1^\# \setminus E_{\mathrm{rb}}^\#\rvert \ge \frac{\gamma}{4 s}\binom{N^\prime}{r - 1}.
```

Every hyperedge $`e \in E_1^\# \setminus E_{\mathrm{rb}}^\#`$ meets at least one part $`C_i^\#`$ ($`1 \le i \le q`$) in at least two vertices, and belongs to $`\bigcap_{a \in A_0} L_a^*`$ for at least one $`\mu`$-subset $`A_0 \in \binom{A}{\mu}`$. By the pigeonhole principle, relabelling the parts of $`C^\#`$ if necessary, there exists an $`\mu`$-subset $`A_0 \in \binom{A}{\mu}`$ such that the family

```math
\mathcal{F} := \left\{e \in \bigcap_{a \in A_0} L_a^*[C^\#] : \lvert e \cap C_1^\#\rvert \ge 2\right\}
```

satisfies

```math
\lvert\mathcal{F}\rvert \ge \frac{\gamma}{4 s q \binom{s}{\mu}}\binom{N^\prime}{r - 1} \ge c_4 (N^\prime)^{r - 1},
```

where $`c_4 := \frac{\gamma}{8 (r - 1)! s q \binom{s}{\mu}} \gt 0`$ depends only on $`G, r, s, \gamma`$.

Define a graph $`J`$ on vertex set $`C_1^\#`$ by putting $`\{x, y\} \in E(J)`$ if and only if $`\{x, y\}`$ is $`a`$-heavy for **every** $`a \in A_0`$.
- If $`r = 3`$, then every $`e \in \mathcal{F}`$ is a pair in $`C_1^\#`$ belonging to $`\bigcap_{a \in A_0} L_a^*`$, so $`E(J) = \mathcal{F}`$ and $`\lvert E(J)\rvert \ge c_4 (N^\prime)^2`$.
- If $`r \ge 4`$, call a hyperedge $`e \in \mathcal{F}`$ *bad* if some pair $`\{x, y\} \in \binom{e \cap C_1^\#}{2}`$ does not lie in $`E(J)`$. For each pair $`\{x, y\} \in \binom{C_1^\#}{2} \setminus E(J)`$, there exists $`a \in A_0`$ with $`\nu(L_a^*(\{x, y\})) \lt v_{G^r}`$, so as in Lemma 3(1) at most $`(r - 3)v_{G^r}\binom{N^\prime}{r - 4}`$ hyperedges of $`\mathcal{F}`$ contain $`\{x, y\}`$. Summing over all $`a \in A_0`$ and $`\{x, y\} \in \binom{C_1^\#}{2}`$ shows that at most $`\mu \binom{N^\prime}{2} (r - 3) v_{G^r} \binom{N^\prime - 3}{r - 4} \le \mu (r - 3) v_{G^r} (N^\prime)^{r - 2} = o((N^\prime)^{r - 1})`$ hyperedges of $`\mathcal{F}`$ are bad. Each of the remaining at least $`\frac{c_4}{2}(N^\prime)^{r - 1}`$ hyperedges of $`\mathcal{F}`$ contains an edge of $`J`$, and each edge of $`J`$ lies in at most $`\binom{N^\prime}{r - 3} \le (N^\prime)^{r - 3}`$ hyperedges of $`\mathcal{F}`$, giving $`\lvert E(J)\rvert \ge \frac{c_4}{2}(N^\prime)^2`$.

Thus in all cases $`\lvert E(J)\rvert \ge \frac{c_4}{2}(N^\prime)^2 \ge \frac{c_4}{2}\lvert C_1^\#\rvert^2`$, and $`\lvert C_1^\#\rvert \ge \frac{N}{2k} \to \infty`$ by Lemma 7(1). By the Kővári–Sós–Turán Theorem, for all sufficiently large $`n`$ the graph $`J`$ contains a complete bipartite subgraph $`K(W_1, W_2)`$ with disjoint $`v_G`$-subsets $`W_1, W_2 \subseteq C_1^\#`$.

We next select $`v_G`$-subsets $`W_3 \subseteq C_2^\#, W_4 \subseteq C_3^\#, \dots, W_{k - 1} \subseteq C_q^\#`$ inductively so that for every $`3 \le t \le k - 1`$, every vertex of $`W_t`$ is adjacent in $`\Gamma`$ to every vertex of $`W_1 \cup \cdots \cup W_{t - 1}`$. Given $`W_1, \dots, W_{t - 1}`$ ($`3 \le t \le k - 1`$), every vertex $`w \in W_1 \cup \cdots \cup W_{t - 1}`$ lies in $`C_1^\# \cup \cdots \cup C_{t - 2}^\#`$, hence outside $`C_{t - 1}^\#`$. By Lemma 7(2), each such $`w`$ has at most $`2\theta_1 \lvert C_{t - 1}^\#\rvert`$ non-neighbours in $`\Gamma`$ inside $`C_{t - 1}^\#`$. Since $`\lvert W_1 \cup \cdots \cup W_{t - 1}\rvert = (t - 1) v_G \le (k - 2) v_G`$ and $`\theta_1 = \frac{1}{8 k v_G}`$, the common $`\Gamma`$-neighbourhood of $`W_1 \cup \cdots \cup W_{t - 1}`$ in $`C_{t - 1}^\#`$ has size at least

```math
\bigl(1 - 2(k - 2)v_G\theta_1\bigr)\lvert C_{t - 1}^\#\rvert \ge \frac{3}{4}\lvert C_{t - 1}^\#\rvert \ge v_G
```

for large $`n`$, so we may pick $`W_t`$ of size $`v_G`$ inside it. Notice that $`W_1, W_2, \dots, W_{k - 1}`$ are pairwise disjoint subsets of $`C^\#`$ such that:
- every pair in $`W_1 \times W_2`$ belongs to $`E(J)`$ (hence is $`a`$-heavy for every $`a \in A_0`$), and
- every pair in $`W_i \times W_j`$ with $`1 \le i \lt j \le k - 1`$ and $`(i, j) \neq (1, 2)`$ belongs to $`E(\Gamma)`$ (hence is $`a`$-heavy for at least $`K`$ vertices $`a \in A`$).

Now embed $`V(G_0) = V_1 \sqcup V_2 \sqcup \cdots \sqcup V_{k - 1}`$ injectively into $`W_1 \sqcup W_2 \sqcup \cdots \sqcup W_{k - 1}`$ with $`\varphi(V_i) \subseteq W_i`$ for each $`1 \le i \le k - 1`$, where $`V_1, V_2`$ are the two colour classes of $`G_0`$ with $`\lvert E_{G_0}(V_1, V_2)\rvert = \lvert Z\rvert = \mu`$. Write $`X_0 := \varphi(V(G_0)) \subseteq C^\#`$. By Lemma 7(3), each $`w \in X_0`$ has $`\lvert T(w)\rvert \le \frac{s}{10 v_G}`$, so the set

```math
A_{\mathrm{avail}} := (A \setminus A_0) \setminus \bigcup_{w \in X_0} T(w)
```

has cardinality at least

```math
s - \mu - \lvert X_0\rvert\frac{s}{10 v_G} \ge \frac{9}{10} s - \mu \ge \frac{s}{2} \ge u
```

because $`s \ge s_0 \ge 4(\mu + u)`$. Pick any $`u`$-subset $`A_U \subseteq A_{\mathrm{avail}}`$ and embed $`U`$ bijectively onto $`A_U`$. Note that for every $`a \in A_U`$ and every $`w \in X_0`$, since $`a \notin T(w)`$, we have $`d_{L_a^*}(w) \ge \frac{\beta}{2}\binom{N - 1}{r - 2}`$, which for large $`N`$ implies $`\nu(L_a^*(w)) \ge v_{G^r}`$.

Finally, we expand all edges of $`G`$ to a copy of $`G^r`$ in $`H`$, maintaining the set $`R`$ of all vertices used so far (initially $`R = A_U \cup X_0`$, and before the final edge is expanded we always have $`\lvert R\rvert \le v_{G^r} - (r - 2) \lt v_{G^r}`$):

1. *Edges in $`Z = E_{G_0}(V_1, V_2)`$:* Since $`\lvert Z\rvert = \mu = \lvert A_0\rvert`$ and $`A_0 \cap R = \emptyset`$, pair the $`\mu`$ edges of $`Z`$ bijectively with the $`\mu`$ vertices of $`A_0`$, assigning $`a_{xy} \in A_0`$ to each $`xy \in Z`$. Since $`\{\varphi(x), \varphi(y)\} \in W_1 \times W_2 \subseteq E(J)`$, the pair $`\{\varphi(x), \varphi(y)\}`$ is $`a_{xy}`$-heavy. If $`r = 3`$, add $`\{a_{xy}, \varphi(x), \varphi(y)\} \in E(H)`$ and add $`a_{xy}`$ to $`R`$. If $`r \ge 4`$, pick an $`(r - 3)`$-edge $`T_{xy} \in L_{a_{xy}}^*(\{\varphi(x), \varphi(y)\})`$ disjoint from $`R`$ (possible since $`\nu(L_{a_{xy}}^*(\{\varphi(x), \varphi(y)\})) \ge v_{G^r} \gt \lvert R\rvert`$), add $`\{a_{xy}, \varphi(x), \varphi(y)\} \cup T_{xy} \in E(H)`$, and add $`\{a_{xy}\} \cup T_{xy}`$ to $`R`$.
2. *Remaining edges in $`E(G_0) \setminus Z`$:* For each $`xy \in E(G_0) \setminus Z`$, its endpoints lie in distinct colour classes $`V_i, V_j`$ with $`\{i, j\} \neq \{1, 2\}`$, so $`\{\varphi(x), \varphi(y)\} \in E(\Gamma)`$ is $`a`$-heavy for at least $`K`$ vertices $`a \in A`$. At most $`u + \lvert E(G_0)\rvert - 1 \lt K`$ vertices of $`A`$ currently lie in $`R`$, so pick a fresh vertex $`a_{xy} \in A \setminus R`$ for which $`\{\varphi(x), \varphi(y)\}`$ is $`a_{xy}`$-heavy, and expand $`\{\varphi(x), \varphi(y)\}`$ using $`a_{xy}`$ (and a matching $`(r - 3)`$-edge in $`L_{a_{xy}}^*(\{\varphi(x), \varphi(y)\})`$ disjoint from $`R`$ when $`r \ge 4`$), updating $`R`$.
3. *Edges between $`U`$ and $`V(G_0)`$:* For each $`xy \in E(G)`$ with $`x \in U`$ and $`y \in V(G_0)`$, we have $`\varphi(x) \in A_U`$ and $`\varphi(y) \in X_0`$, so $`\nu(L_{\varphi(x)}^*(\varphi(y))) \ge v_{G^r} \gt \lvert R\rvert`$. Pick an $`(r - 2)`$-edge $`T_{xy} \in L_{\varphi(x)}^*(\varphi(y))`$ disjoint from $`R`$, add $`\{\varphi(x), \varphi(y)\} \cup T_{xy} \in E(H)`$, and update $`R`$.

Because $`U`$ is independent in $`G`$, all edges of $`G`$ have been expanded by pairwise disjoint $`(r - 2)`$-sets outside $`\varphi(V(G))`$, producing a copy of $`G^r`$ in $`H`$. This contradiction shows that for every $`s \ge s_0(G, r)`$ and every $`\gamma \gt 0`$,

```math
\mathop{\mathrm{ex}}_r\bigl(n, \{G^r, M_{s+1}^r\}\bigr) \lt \bigl(\lambda + \gamma\bigr)\binom{n}{r - 1} = f_{m^*(G)}(n, s) + \gamma\binom{n}{r - 1} + O_{G,r,s}(n^{r - 2})
```

for all sufficiently large $`n`$. Combined with the lower bound from Section 2, this completes the proof of Theorem 1. $`\square`$

---

## 8. Examples and limits

Corollary 2 applies with every pair $`\lvert U\rvert \ge m^\prime(G) \ge 1`$. Given $`k \gt r \ge 3`$, $`m \ge 1`$ and $`u \ge m`$, let $`G`$ be the complete $`k`$-partite graph with one part $`\{v_0\}`$, then $`k - 2`$ parts of size $`m`$ and one part $`U`$ of size $`u`$. We show that $`m^\prime(G) = m`$ and that $`U`$ satisfies the hypothesis.

*Upper bound.* Delete $`U`$ and the $`m`$ edges between $`v_0`$ and one part of size $`m`$. The rest is $`(k - 2)`$-colourable. These $`m`$ edges join two classes of the colouring of $`G \setminus U`$ by its parts.

*Lower bound.* Let $`U^\prime`$ be independent. It lies in one part. We show that every $`(k - 2)`$-colouring of $`G \setminus U^\prime`$ has at least $`m`$ monochromatic edges.

- If $`U^\prime \subseteq \{v_0\}`$, the other $`k - 1`$ parts have size at least $`m`$. They contain $`m`$ disjoint copies of $`K_{k - 1}`$, and each has a monochromatic edge.
- Otherwise $`v_0`$ remains, together with $`k - 2`$ full parts of size at least $`m`$. Suppose $`t`$ other vertices have the colour of $`v_0`$. This gives $`t`$ monochromatic edges at $`v_0`$. If $`t \lt m`$, the remaining vertices of the $`k - 2`$ parts contain $`m - t`$ disjoint copies of $`K_{k - 2}`$ that use at most $`k - 3`$ colours. Each has a monochromatic edge, which gives $`m - t`$ more.

The value of $`s_0(G, r)`$ depends on the constant in the graph removal lemma, so it is very large. No attempt is made to find the true threshold. For cliques, exact values are known for large $`s`$ from [Zhao, Wang and Zhou, Theorem 1.10](https://arxiv.org/pdf/2605.01768v2#page=5) and [Liu, Guo and Wang, Theorem 1.10](https://arxiv.org/abs/2609.24353v2). When $`m^\prime(G) \lt m^*(G)`$, Theorem 1 leaves a gap in the term that does not depend on $`s`$.

## References

1. P. Erdős, *On extremal problems of graphs and generalized graphs*, Israel J. Math. **2** (1964), 183–190.
2. P. Erdős, *On some new inequalities concerning extremal properties of graphs*, in Theory of Graphs (Proc. Colloq., Tihany, 1966), Academic Press, 1968, 77–81.
3. P. Erdős, P. Frankl, and V. Rödl, *The asymptotic number of graphs not containing a fixed subgraph and a problem for hypergraphs having no exponent*, Graphs and Combinatorics **2** (1986), 113–121.
4. D. C. Fisher and J. Ryan, *Bounds on the number of complete subgraphs*, Discrete Mathematics **103** (1992), 313–320.
5. D. Gerbner, C. Tompkins, and J. Zhou, *On hypergraph Turán problems with bounded matching number*, European Journal of Combinatorics **127** (2025), 104155 ([DOI 10.1016/j.ejc.2025.104155](https://doi.org/10.1016/j.ejc.2025.104155); [arXiv:2410.07455](https://arxiv.org/abs/2410.07455)).
6. T. Kővári, V. T. Sós, and P. Turán, *On a problem of K. Zarankiewicz*, Colloq. Math. **3** (1954), 50–57.
7. J. Liu, M. Guo, and X. Wang, *Turán problems with bounded matching number in $`k`$-uniform hypergraphs*, [arXiv:2609.24353](https://arxiv.org/abs/2609.24353) (2026).
8. M. Simonovits, *A method for solving extremal problems in graph theory, stability problems*, in Theory of Graphs (Proc. Colloq., Tihany, 1966), Academic Press, 1968, 279–319.
9. X. Zhao, Y. Wang, and J. Zhou, *Hypergraph extensions of the Alon–Frankl Theorem and rainbow hyper-Turán problems*, [arXiv:2605.01768](https://arxiv.org/abs/2605.01768) (2026).
