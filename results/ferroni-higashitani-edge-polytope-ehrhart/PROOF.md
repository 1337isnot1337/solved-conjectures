# Disproof of the Ehrhart Positivity Conjecture for Edge Polytopes

## 1. Conjecture Statement and Primary Source

We disprove Part (i) of **Conjecture 4.9** of L. Ferroni and A. Higashitani, *"Examples and counterexamples in Ehrhart theory"*, arXiv:2307.10852 (v4, August 2024; published in *EMS Surveys in Mathematical Sciences*, 2024, DOI `10.4171/EMSS/86`; identically Conjecture 4.9 in v3, September 2023).

> **Conjecture 4.9 (Ferroni–Higashitani, 2023/2024).**
> Let $`G`$ be a graph.
> - **(i)** The edge polytope of $`G`$ is Ehrhart positive.
> - **(ii)** The symmetric edge polytope of $`G`$ is Ehrhart positive.

### Definitions and Conventions

- For a finite simple graph $`G = (V, E)`$ on $`n = |V|`$ vertices, the **edge polytope** of $`G`$ is the $`0/1`$-lattice polytope
  

```math
P_G := \mathop{\mathrm{conv}}\{e_u + e_v : \{u, v\} \in E(G)\} \subseteq \mathbb{R}^V,
```

  where $`\{e_v : v \in V\}`$ denotes the standard basis of $`\mathbb{R}^V`$.
- For a $`d`$-dimensional lattice polytope $`P \subseteq \mathbb{R}^n`$, its **Ehrhart polynomial** $`E_P(t) = \sum_{i=0}^d c_i t^i \in \mathbb{Q}[t]`$ is the unique polynomial of degree $`d`$ satisfying
  

```math
E_P(m) = \#(mP \cap \mathbb{Z}^n) \qquad \text{for all integers } m \ge 0
```

  (with $`E_P(0) = 1`$). Its **$`h^*`$-polynomial** $`h^*_P(x) = \sum_{j=0}^d h_j x^j \in \mathbb{Z}_{\ge 0}[x]`$ is uniquely defined by
  

```math
\sum_{m=0}^{\infty} E_P(m)\, x^m = \frac{h^*_P(x)}{(1 - x)^{d + 1}}, \qquad \text{equivalently} \qquad E_P(t) = \sum_{j=0}^d h_j \binom{t + d - j}{d}.
```

- A lattice polytope $`P`$ is **Ehrhart positive** if every coefficient of $`E_P(t)`$ is non-negative, i.e., $`c_i \ge 0`$ for all $`0 \le i \le d`$.

Ferroni and Higashitani verified Conjecture 4.9(i) exhaustively for all graphs on at most $`9`$ vertices, and noted that Ehrhart positivity was proved for complete multipartite graphs (which coincide with base polytopes of loopless rank-$`2`$ matroids) by Ferroni, Jochemko, and Schröter (2022).

---

## 2. Main Results

We construct two explicit infinite families of finite simple graphs—one disconnected and one **connected**—whose edge polytopes fail Ehrhart positivity (having strictly negative linear Ehrhart coefficient $`[t^1] E_{P_G}(t) < 0`$, and for larger parameters negative higher coefficients as well).

- Let $`k K_a`$ denote the disjoint union of $`k`$ copies of the complete graph $`K_a`$.
- Let $`G_{\mathrm{conn}}(a_1, \dots, a_k)`$ denote the **connected** simple graph on $`1 + \sum_{r=1}^k a_r`$ vertices obtained from vertex-disjoint complete graphs $`K_{a_1}, \dots, K_{a_k}`$ by adding a single hub vertex $`v_0`$ adjacent to one chosen vertex $`u_r \in V(K_{a_r})`$ in each clique ($`1 \le r \le k`$). Write $`G_{\mathrm{conn}}(k, a) := G_{\mathrm{conn}}(\underbrace{a, \dots, a}_{k})`$.

**Main Theorem (Disproof of Conjecture 4.9(i)).**
1. *(Infinite family of disjoint cliques.)* For every integer $`a \ge 14`$, the edge polytope $`P_{4 K_a}`$ (on $`4a`$ vertices, of dimension $`d = 4a - 1`$) is **not Ehrhart positive**: its linear Ehrhart coefficient satisfies
   

```math
[t^1] E_{P_{4 K_a}}(t) < 0, \qquad \text{and in fact} \qquad [t^1] E_{P_{4 K_a}}(t) = -\frac{1}{16} a^2 + O(a^{3/2}) \longrightarrow -\infty \quad (a \to \infty).
```

   In particular, $`4 K_{14}`$ ($`56`$ vertices, dimension $`55`$) has
   

```math
[t^1] E_{P_{4 K_{14}}}(t) = -\frac{44540345206323063105829}{82124679362518912719600} \approx -0.5423503087 < 0,
```

   and the unbalanced four-clique graph $`K_{14} \sqcup K_{14} \sqcup K_{14} \sqcup K_{13}`$ ($`55`$ vertices, dimension $`54`$) has
   

```math
[t^1] E_{P_{K_{14} \sqcup K_{14} \sqcup K_{14} \sqcup K_{13}}}(t) = -\frac{470512422240278156693}{4830863491912877218800} \approx -0.0973971678 < 0.
```

   For $`4 K_{15}`$ ($`60`$ vertices, dimension $`59`$), both the linear and quadratic coefficients are strictly negative: $`[t^1] E \approx -2.280130`$ and $`[t^2] E \approx -3.331555`$.

2. *(Infinite family of connected graphs.)* For every integer $`a \ge 15`$, the edge polytope $`P_{G_{\mathrm{conn}}(4, a)}`$ of the **connected** simple graph $`G_{\mathrm{conn}}(4, a)`$ (on $`4a + 1`$ vertices, of dimension $`d = 4a`$) is **not Ehrhart positive**: its linear Ehrhart coefficient satisfies
   

```math
[t^1] E_{P_{G_{\mathrm{conn}}(4, a)}}(t) < 0, \qquad \text{and in fact} \qquad [t^1] E_{P_{G_{\mathrm{conn}}(4, a)}}(t) = -\frac{1}{16} a^2 + O(a^{3/2}) \longrightarrow -\infty \quad (a \to \infty).
```

   In particular, $`G_{\mathrm{conn}}(4, 15)`$ ($`61`$ vertices, dimension $`60`$) has
   

```math
[t^1] E_{P_{G_{\mathrm{conn}}(4, 15)}}(t) = -\frac{870459552167710813339397}{1384387452111033100130400} \approx -0.6287687387 < 0,
```

   and the connected graph $`G_{\mathrm{conn}}(15, 15, 15, 14)`$ ($`60`$ vertices, dimension $`59`$) has
   

```math
[t^1] E_{P_{G_{\mathrm{conn}}(15, 15, 15, 14)}}(t) = -\frac{4179611989172140587767}{21534915921727181557584} \approx -0.1940853637 < 0.
```

   For $`G_{\mathrm{conn}}(4, 16)`$ ($`65`$ vertices, dimension $`64`$), both the linear and quadratic coefficients are strictly negative: $`[t^1] E \approx -2.349123`$ and $`[t^2] E \approx -4.359351`$.

### Geometric Mechanism and Lattice Conventions ($`\mathbb{Z}^n`$ vs. $`\mathbb{Z}A_G`$)

By Ohsugi–Hibi (1998) and Simis–Vasconcelos–Villarreal (1994), for a connected graph $`G`$ the edge ring $`K[G]`$ is normal (equivalently, $`P_G`$ has the integer decomposition property relative to the vertex-generated lattice $`\mathbb{Z}A_G := \mathbb{Z}\{e_u + e_v : \{u, v\} \in E(G)\}`$) precisely when $`G`$ satisfies the *odd cycle condition* (every pair of vertex-disjoint odd cycles is joined by an edge); over the ambient lattice $`\mathbb{Z}^n`$, the integer decomposition property (IDP) fails whenever $`G`$ contains two vertex-disjoint odd cycles with no edge between them (whether $`G`$ is connected or disconnected). In both $`4 K_a`$ and $`G_{\mathrm{conn}}(4, a)`$, the four copies of $`K_a`$ are pairwise at distance $`\ge 2`$ (no direct edges between distinct cliques), allowing lattice points in $`t P_G`$ whose degree sums $`S_r`$ on individual cliques are *odd* (half-integer dilates $`\frac{S_r}{2} P_{K_a}`$), provided an even number of cliques have odd sum. In the Ehrhart generating function, this produces a fourth power of a half-integer-scaled series whose imaginary component at $`z = i \tan \theta`$ has amplitude $`\sim \sqrt{a}`$; because $`(-i)^4 = +1`$, the resulting interference drives $`[t^1] E_{P_G}(t)`$ down as $`-\frac{1}{16} a^2`$. By contrast, the IDP join $`(\Delta_{2, a})^{*4}`$ has positive linear coefficient $`O(\log a)`$.

**Spanningness and lattice invariance for $`G_{\mathrm{conn}}(a_1, \dots, a_k)`$ vs. $`4 K_a`$:**
- For every **connected** hub-clique graph $`G = G_{\mathrm{conn}}(a_1, \dots, a_k)`$ ($`k \ge 1`$, $`a_r \ge 3`$, $`n = 1 + \sum_{r=1}^k a_r`$), the edge polytope $`P_G`$ is **spanning** (see Proposition 2 below): $`\mathop{\mathrm{aff}}_{\mathbb{Z}}(V(P_G)) = \mathop{\mathrm{aff}}(P_G) \cap \mathbb{Z}^n`$ and $`\mathbb{Z}A_G = L_{\mathrm{even}} := \{x \in \mathbb{Z}^n : \sum_{v \in V(G)} x_v \equiv 0 \pmod{2}\}`$. Consequently, $`t P_G \cap \mathbb{Z}^n = t P_G \cap \mathbb{Z}A_G`$ for every integer $`t \ge 0`$, so our connected infinite family $`G_{\mathrm{conn}}(4, a)`$ ($`a \ge 15`$) disproves Conjecture 4.9(i) identically under **both** the ambient-lattice convention $`\mathbb{Z}^n`$ of Ferroni–Higashitani and the vertex-generated sublattice convention $`\mathbb{Z}A_G`$ of toric commutative algebra.
- For the **disconnected** graph $`G = 4 K_a`$ ($`a \ge 3`$, $`n = 4a`$), every edge generator $`e_u + e_v`$ has coordinate sum $`2`$ on one clique and $`0`$ on the other three, so $`\mathbb{Z}A_{4 K_a} = \{x \in \mathbb{Z}^{4a} : \sum_{v \in V_r} x_v \equiv 0 \pmod{2}\ \forall r \in \{1, 2, 3, 4\}\}`$ has index $`[L_{\mathrm{even}} : \mathbb{Z}A_{4 K_a}] = 2^{4 - 1} = 8`$ inside $`L_{\mathrm{even}}`$. Thus $`P_{4 K_a}`$ is **not spanning**: it refutes Conjecture 4.9(i) under the literal ambient-lattice definition $`E_P(m) = \#(mP \cap \mathbb{Z}^{4a})`$ used in Ferroni–Higashitani, whereas counting relative to the sublattice $`\mathbb{Z}A_{4 K_a}`$ restricts all $`S_r`$ to be even and yields the IDP join $`(\Delta_{2, a})^{*4}`$ (which has positive linear coefficient).

---

## 3. Exact $`h^*`$-Polynomials for Disjoint Cliques and Hub-Clique Graphs

### Lemma 1 (Real dilates of $`P_{K_a}`$ and degree-sum generating function)

1. For every integer $`a \ge 3`$ and every real number $`t \ge 0`$,
   

```math
t P_{K_a} = \left\{x \in \mathbb{R}_{\ge 0}^a : \sum_{i=1}^a x_i = 2t \text{ and } 2 x_i \le \sum_{j=1}^a x_j \text{ for all } 1 \le i \le a\right\}.
```

2. For every integer $`b \ge 2`$ and every integer $`S \ge 0`$, let
   

```math
c_b(S) := \#\left\{x \in \mathbb{Z}_{\ge 0}^b : \sum_{i=1}^b x_i = S \text{ and } 2 x_i \le S \text{ for all } 1 \le i \le b\right\}.
```

   Then
   

```math
c_b(S) = \binom{S + b - 1}{b - 1} - b \binom{S - \lfloor S/2 \rfloor + b - 2}{b - 1}
```

   (with the convention $`\binom{m}{k} = 0`$ for $`0 \le m < k`$), and its generating function is
   

```math
F_b(z) := \sum_{S=0}^{\infty} c_b(S)\, z^S = \frac{P_b(z)}{(1 - z^2)^b}, \qquad \text{where } P_b(z) := (1 + z)^b - b z (1 + z).
```

**Proof.**
*(1)* For $`t = 0`$, both sides equal $`\{0\}`$. For $`t > 0`$, dividing by $`t`$ reduces to $`t = 1`$. Let $`Q := \{y \in \mathbb{R}_{\ge 0}^a : \sum_{i=1}^a y_i = 2,\; y_i \le 1 \text{ for all } i\}`$. Every vertex $`e_u + e_v`$ ($`1 \le u < v \le a`$) of $`P_{K_a}`$ clearly lies in $`Q`$, so $`P_{K_a} \subseteq Q`$ by convexity. Conversely, let $`y`$ be any vertex (extreme point) of the compact polytope $`Q \subseteq \mathbb{R}^a`$. Then $`y`$ satisfies $`a`$ linearly independent defining inequalities with equality, among $`0 \le y_i \le 1`$ ($`1 \le i \le a`$) and $`\sum_{i=1}^a y_i = 2`$. Hence at least $`a - 1`$ coordinates of $`y`$ lie in $`\{0, 1\}`$. Since $`\sum_{i=1}^a y_i = 2 \in \mathbb{Z}`$, the remaining coordinate is also an integer, and since $`0 \le y_i \le 1`$, we have $`y \in \{0, 1\}^a`$ with $`\sum_{i=1}^a y_i = 2`$. Thus every vertex of $`Q`$ is of the form $`e_u + e_v`$ ($`u < v`$), giving $`Q \subseteq P_{K_a}`$ by the Minkowski–Weyl theorem.

*(2)* Let $`m := \lfloor S/2 \rfloor`$. For $`S = 0`$, the unique vector is $`0`$, and the formula yields $`\binom{b-1}{b-1} - b \binom{b-2}{b-1} = 1 - 0 = 1`$. For $`S = 1`$, $`m = 0`$, so $`c_b(1) = 0`$, and the formula yields $`\binom{b}{b-1} - b \binom{b-1}{b-1} = b - b = 0`$. For $`S \ge 2`$, the total number of vectors $`x \in \mathbb{Z}_{\ge 0}^b`$ with $`\sum x_i = S`$ is $`\binom{S + b - 1}{b - 1}`$. A vector violates $`x_i \le m`$ iff $`x_i \ge m + 1`$ for some $`i`$. Since $`2(m + 1) = 2\lfloor S/2 \rfloor + 2 \ge (S - 1) + 2 = S + 1 > S`$, at most one coordinate can satisfy $`x_i \ge m + 1`$. Thus the violating vectors partition disjointly by the unique index $`i \in \{1, \dots, b\}`$ with $`x_i \ge m + 1`$; substituting $`x_i' = x_i - (m + 1) \ge 0`$ yields $`\binom{(S - m - 1) + b - 1}{b - 1} = \binom{S - \lfloor S/2 \rfloor + b - 2}{b - 1}`$ violating vectors for each $`i`$. Subtracting $`b`$ times this count gives the claimed formula for $`c_b(S)`$.

For the generating function, first note

```math
\sum_{S=0}^{\infty} \binom{S + b - 1}{b - 1} z^S = \frac{1}{(1 - z)^b} = \frac{(1 + z)^b}{(1 - z^2)^b}.
```

For the subtracted sum, split into even $`S = 2r`$ ($`r \ge 0`$; the $`r = 0`$ term $`\binom{b-2}{b-1}`$ vanishes) and odd $`S = 2r + 1`$ ($`r \ge 0`$):

```math
\sum_{r=1}^{\infty} \binom{r + b - 2}{b - 1} z^{2r} = z^2 \sum_{q=0}^{\infty} \binom{q + b - 1}{b - 1} z^{2q} = \frac{z^2}{(1 - z^2)^b},
```

```math
\sum_{r=0}^{\infty} \binom{r + b - 1}{b - 1} z^{2r + 1} = \frac{z}{(1 - z^2)^b}.
```

Combining gives $`F_b(z) = \frac{(1 + z)^b - b z(1 + z)}{(1 - z^2)^b}`$. $`\square`$

---

### Proposition 1 (Dimension and exact $`h^*`$-polynomial of disjoint cliques)

Let $`k \ge 1`$ and $`a_1, \dots, a_k \ge 3`$ be integers, let $`G = K_{a_1} \sqcup \dots \sqcup K_{a_k}`$ on $`n = \sum_{r=1}^k a_r`$ vertices, and let $`d = n - 1`$. Then $`\dim P_G = d`$, and the $`h^*`$-polynomial of $`P_G`$ satisfies

```math
h^*_{P_G}(z^2) = \frac{1}{2}\left(\prod_{r=1}^k P_{a_r}(z) + \prod_{r=1}^k P_{a_r}(-z)\right), \qquad P_a(z) = (1 + z)^a - a z(1 + z).
```

In particular, for $`G = 4 K_a`$ ($`a \ge 3`$, $`d = 4a - 1`$),

```math
h^*_{P_{4 K_a}}(z^2) = \frac{P_a(z)^4 + P_a(-z)^4}{2}, \qquad h_j(P_{4 K_a}) = \sum_{r=0}^4 (-1)^r \binom{4}{r} a^r \binom{(4 - r)a + r}{2j - r}
```

for $`0 \le j \le 2a`$ (with $`\binom{N}{k} = 0`$ outside $`0 \le k \le N`$), and $`h_j(P_{4 K_a}) = 0`$ for $`j > 2a`$.

**Proof.**
*Dimension.* Every vertex $`e_u + e_v`$ of $`P_G`$ lies on the hyperplane $`\sum_{w \in V(G)} x_w = 2`$, so $`\dim P_G \le n - 1`$. Conversely, for each clique $`V_r`$ (since $`a_r \ge 3`$) and each $`i \in V_r`$, pick two other vertices $`j, \ell \in V_r`$; then

```math
e_i = \frac{1}{2}\big((e_i + e_j) + (e_i + e_\ell) - (e_j + e_\ell)\big) \in \mathop{\mathrm{span}}_{\mathbb{R}}\{e_u + e_v : \{u, v\} \in E(G)\}.
```

Thus the vertices of $`P_G`$ linearly span $`\mathbb{R}^n`$, so their affine span is the entire hyperplane $`\{\sum x_w = 2\}`$, giving $`\dim P_G = n - 1 = d`$.

*Ehrhart series.* Write $`x = (x^{(1)}, \dots, x^{(k)}) \in \mathbb{Z}^{a_1} \times \dots \times \mathbb{Z}^{a_k}`$ and $`S_r := \sum_{v \in V_r} x^{(r)}_v`$. By definition of $`t P_G`$, we have $`x \in t P_G`$ iff there exist real edge weights $`w_e \ge 0`$ ($`e \in E(G)`$) with $`\sum_{e \in E(G)} w_e = t`$ and degree vector $`x`$. Setting $`t_r := \sum_{e \in E(K_{a_r})} w_e \ge 0`$, we have $`\sum_{r=1}^k t_r = t`$ and $`2 t_r = S_r`$ (so $`t_r = S_r / 2`$, automatically ensuring $`\sum_{r=1}^k S_r = 2t`$). On each component $`K_{a_r}`$, nonnegative edge weights of sum $`t_r = S_r/2`$ realizing $`x^{(r)}`$ exist iff $`x^{(r)} \in \frac{S_r}{2} P_{K_{a_r}}`$. By Lemma 1(1)–(2), for each integer $`t \ge 0`$,

```math
E_{P_G}(t) = \sum_{\substack{S_1, \dots, S_k \ge 0 \\ S_1 + \dots + S_k = 2t}} \prod_{r=1}^k c_{a_r}(S_r) = [z^{2t}] \prod_{r=1}^k F_{a_r}(z) = [z^{2t}] \frac{\prod_{r=1}^k P_{a_r}(z)}{(1 - z^2)^n}.
```

Because $`(1 - z^2)^{-n}`$ is an even power series in $`z`$, extracting the even powers of $`z`$ and substituting $`x = z^2`$ gives

```math
\sum_{t=0}^{\infty} E_{P_G}(t)\, x^t = \frac{\frac{1}{2}\left(\prod_{r=1}^k P_{a_r}(\sqrt{x}) + \prod_{r=1}^k P_{a_r}(-\sqrt{x})\right)}{(1 - x)^n}.
```

Since $`\deg_z \prod_{r=1}^k P_{a_r}(z) = \sum_{r=1}^k a_r = n`$, the numerator is a polynomial in $`x`$ of degree at most $`\lfloor n/2 \rfloor \le n - 1 = d`$, and the denominator is $`(1 - x)^{d + 1}`$, so the numerator is precisely $`h^*_{P_G}(x)`$. For $`4 K_a`$, expanding $`P_a(z)^4 = \big((1 + z)^a - a z(1 + z)\big)^4 = \sum_{r=0}^4 (-1)^r \binom{4}{r} a^r z^r (1 + z)^{(4 - r)a + r}`$ and reading off $`[z^{2j}]`$ yields the stated binomial formula. $`\square`$

---

### Lemma 2 (Exact characterization of $`t P_{G_{\mathrm{conn}}(a_1, \dots, a_k)}`$)

Let $`k \ge 1`$ and $`a_1, \dots, a_k \ge 3`$ be integers, and let $`G = G_{\mathrm{conn}}(a_1, \dots, a_k)`$ on $`n = 1 + \sum_{r=1}^k a_r`$ vertices $`V(G) = \{v_0\} \sqcup V_1 \sqcup \dots \sqcup V_k`$, with distinguished hub-adjacent vertex $`u_r \in V_r`$ in each clique. For any vector $`x^{(r)} \in \mathbb{R}_{\ge 0}^{V_r}`$ with $`S_r := \sum_{v \in V_r} x^{(r)}_v`$, define

```math
L(x^{(r)}) := \max\!\big(0,\; 2 x^{(r)}_{u_r} - S_r\big), \qquad U(x^{(r)}) := \min\!\left(x^{(r)}_{u_r},\;\; \min_{v \in V_r \setminus \{u_r\}} \big(S_r - 2 x^{(r)}_v\big)\right).
```

Call $`x^{(r)} \in \mathbb{R}_{\ge 0}^{V_r}`$ *valid* if $`2 x^{(r)}_v \le S_r`$ for every $`v \in V_r \setminus \{u_r\}`$. Then:
1. For every valid $`x^{(r)}`$, we have $`0 \le L(x^{(r)}) \le U(x^{(r)})`$.
2. For any real $`t \ge 0`$ and any $`x = (x_{v_0}; x^{(1)}, \dots, x^{(k)}) \in \mathbb{R}_{\ge 0}^n`$ satisfying $`x_{v_0} + \sum_{r=1}^k S_r = 2t`$, we have $`x \in t P_G`$ if and only if every $`x^{(r)}`$ is valid and
   

```math
\sum_{r=1}^k L(x^{(r)}) \le x_{v_0} \le \sum_{r=1}^k U(x^{(r)}).
```

3. Setting $`A(x^{(r)}) := S_r + L(x^{(r)}) = \max(S_r,\; 2 x^{(r)}_{u_r})`$ and $`B(x^{(r)}) := S_r + U(x^{(r)})`$, we have for every integer $`t \ge 1`$:
   

```math
E_{P_G}(t) = \#\!\left\{(x^{(1)}, \dots, x^{(k)}) \in \prod_{r=1}^k \mathbb{Z}_{\ge 0}^{V_r} \text{ valid} : \sum_{r=1}^k A(x^{(r)}) \le 2t\right\} - \#\!\left\{(x^{(1)}, \dots, x^{(k)}) \in \prod_{r=1}^k \mathbb{Z}_{\ge 0}^{V_r} \text{ valid} : \sum_{r=1}^k B(x^{(r)}) \le 2t - 1\right\}.
```

**Proof.**
*(1)* Assume $`x^{(r)} \in \mathbb{R}_{\ge 0}^{V_r}`$ is valid. Clearly $`L(x^{(r)}) \ge 0`$. To verify $`L(x^{(r)}) \le U(x^{(r)})`$, check all four termwise pairs:
- $`0 \le x^{(r)}_{u_r}`$ (since $`x^{(r)} \ge 0`$);
- $`0 \le S_r - 2 x^{(r)}_v`$ for all $`v \in V_r \setminus \{u_r\}`$ (validity);
- $`2 x^{(r)}_{u_r} - S_r \le x^{(r)}_{u_r} \iff x^{(r)}_{u_r} \le S_r`$ (since $`x^{(r)} \ge 0`$);
- $`2 x^{(r)}_{u_r} - S_r \le S_r - 2 x^{(r)}_v \iff x^{(r)}_{u_r} + x^{(r)}_v \le S_r`$ for all $`v \in V_r \setminus \{u_r\}`$ (since $`u_r \neq v`$ and $`x^{(r)} \ge 0`$).

*(2)* Since $`x_{v_0} + \sum_{r=1}^k S_r = 2t`$, any nonnegative edge weighting on $`E(G)`$ whose degree vector equals $`x`$ automatically has total weight sum $`\frac{1}{2}\sum_{v \in V(G)} x_v = t`$. Denote the weights on the $`k`$ hub edges $`\{v_0, u_r\}`$ by $`w_1, \dots, w_k \ge 0`$. Fixing $`(w_1, \dots, w_k)`$, the degree constraint at $`v_0`$ is $`\sum_{r=1}^k w_r = x_{v_0}`$. After removing the hub edges, the residual degree vector on clique $`V_r`$ is $`y^{(r)} := x^{(r)} - w_r e_{u_r}`$, with coordinate sum $`S_r - w_r`$. By Lemma 1(1) (applicable since $`a_r \ge 3`$), nonnegative edge weights on $`\binom{V_r}{2}`$ realizing $`y^{(r)}`$ exist iff:
- $`y^{(r)}_v \ge 0`$ for all $`v \in V_r`$, which (given $`x^{(r)} \ge 0`$) reduces to $`w_r \le x^{(r)}_{u_r}`$; and
- $`2 y^{(r)}_v \le S_r - w_r`$ for all $`v \in V_r`$, which gives $`2(x^{(r)}_{u_r} - w_r) \le S_r - w_r \iff w_r \ge 2 x^{(r)}_{u_r} - S_r`$ at $`v = u_r`$, and $`2 x^{(r)}_v \le S_r - w_r \iff w_r \le S_r - 2 x^{(r)}_v`$ for $`v \neq u_r`$.

Together with $`w_r \ge 0`$, such clique edge weights exist iff $`L(x^{(r)}) \le w_r \le U(x^{(r)})`$. Note that if $`L(x^{(r)}) \le U(x^{(r)})`$, then $`0 \le L(x^{(r)}) \le U(x^{(r)}) \le S_r - 2 x^{(r)}_v`$ for all $`v \neq u_r`$, so $`x^{(r)}`$ is valid. Conversely, if every $`x^{(r)}`$ is valid, then every real interval $`[L(x^{(r)}), U(x^{(r)})]`$ is nonempty by (1), so there exist real numbers $`w_r \in [L(x^{(r)}), U(x^{(r)})]`$ summing to $`x_{v_0}`$ iff $`\sum_{r=1}^k L(x^{(r)}) \le x_{v_0} \le \sum_{r=1}^k U(x^{(r)})`$ (indeed, take $`w_r = L_r`$ if $`\sum L_r = \sum U_r`$, else $`w_r = (1-\lambda)L_r + \lambda U_r`$ with $`\lambda = \frac{x_{v_0} - \sum L_r}{\sum U_r - \sum L_r} \in [0, 1]`$).

*(3)* Let $`t \ge 1`$ be an integer. For any valid integer tuple $`(x^{(1)}, \dots, x^{(k)}) \in \prod_{r=1}^k \mathbb{Z}_{\ge 0}^{V_r}`$, setting $`x_{v_0} := 2t - \sum_{r=1}^k S_r`$ uniquely determines $`x_{v_0} \in \mathbb{Z}`$. Moreover, the inequality $`\sum_{r=1}^k L(x^{(r)}) \le 2t - \sum_{r=1}^k S_r`$ automatically implies $`x_{v_0} \ge \sum_{r=1}^k L(x^{(r)}) \ge 0`$, and the double inequality in (2) is equivalent to

```math
\sum_{r=1}^k A(x^{(r)}) \le 2t \le \sum_{r=1}^k B(x^{(r)}).
```

By (1), $`S_r \le A(x^{(r)}) \le B(x^{(r)})`$ for every valid $`x^{(r)}`$. Hence $`\sum A(x^{(r)}) \le \sum B(x^{(r)})`$ always holds, and both sets

```math
\mathcal{A}_t := \left\{\text{valid } (x^{(1)},\dots,x^{(k)}) : \sum_{r=1}^k A(x^{(r)}) \le 2t\right\}, \qquad \mathcal{B}_t := \left\{\text{valid } (x^{(1)},\dots,x^{(k)}) : \sum_{r=1}^k B(x^{(r)}) \le 2t - 1\right\}
```

are finite (since $`\sum S_r \le 2t`$ in both) and satisfy $`\mathcal{B}_t \subseteq \mathcal{A}_t`$. Because $`2t`$ and $`\sum B(x^{(r)})`$ are integers, $`\sum B(x^{(r)}) \ge 2t`$ iff $`\sum B(x^{(r)}) \not\le 2t - 1`$, so the set of valid tuples with $`\sum A \le 2t \le \sum B`$ is precisely $`\mathcal{A}_t \setminus \mathcal{B}_t`$, of cardinality $`|\mathcal{A}_t| - |\mathcal{B}_t|`$. $`\square`$

---

### Proposition 2 (Dimension and exact $`h^*`$-polynomial of connected hub-clique graphs)

Let $`k \ge 1`$ and $`a_1, \dots, a_k \ge 3`$ be integers, and let $`G = G_{\mathrm{conn}}(a_1, \dots, a_k)`$ on $`n = 1 + \sum_{r=1}^k a_r`$ vertices, with $`d = n - 1 = \sum_{r=1}^k a_r`$. Define

```math
Q_a(z) := (1 + z)^a - a z - (a - 1) z^2, \qquad R_a(z) := (1 + z)^{a - 1} - (a - 1) z,
```

```math
S(z) := (1 + z)\left(\prod_{r=1}^k Q_{a_r}(z) - z \prod_{r=1}^k R_{a_r}(z)\right).
```

Then $`\dim P_G = d`$, $`P_G`$ is spanning with $`\mathop{\mathrm{aff}}_{\mathbb{Z}}(V(P_G)) = \mathop{\mathrm{aff}}(P_G) \cap \mathbb{Z}^n`$ and $`\mathbb{Z}A_G = \{x \in \mathbb{Z}^n : \sum_{v \in V(G)} x_v \equiv 0 \pmod{2}\}`$ (so $`t P_G \cap \mathbb{Z}^n = t P_G \cap \mathbb{Z}A_G`$ for every integer $`t \ge 0`$), and the $`h^*`$-polynomial of $`P_G`$ satisfies

```math
h^*_{P_G}(z^2) = \frac{S(z) + S(-z)}{2}.
```

In particular, for $`G = G_{\mathrm{conn}}(4, a)`$ ($`a \ge 3`$, $`n = 4a + 1`$, $`d = 4a`$),

```math
h_j\big(P_{G_{\mathrm{conn}}(4, a)}\big) = \sum_{r=0}^4 (-1)^r \binom{4}{r} \left[\sum_{u=0}^r \binom{r}{u} a^{r - u}(a - 1)^u \binom{(4 - r)a + 1}{2j - r - u} - (a - 1)^r \binom{(4 - r)(a - 1) + 1}{2j - r - 1}\right]
```

for $`0 \le j \le 2a`$, and $`h_j = 0`$ for $`j > 2a`$.

**Proof.**
*Dimension and spanningness.* As in Proposition 1, the clique edges linearly span $`\mathbb{R}^{V_r}`$ for every $`r = 1, \dots, k`$, and then $`e_{v_0} = (e_{v_0} + e_{u_1}) - e_{u_1}`$ also lies in the linear span of the vertices of $`P_G`$. Hence the vertices span $`\mathbb{R}^n`$ linearly and lie on $`\{\sum x_w = 2\}`$, so $`\dim P_G = n - 1 = d`$.

Moreover, inside the difference lattice $`M_G := \mathbb{Z}\{v - w : v, w \in V(P_G)\} \subseteq \{y \in \mathbb{Z}^n : \sum_{v \in V(G)} y_v = 0\}`$, for every clique $`V_r`$ ($`a_r \ge 3`$) and any distinct $`j, \ell \in V_r`$, picking a third vertex $`i \in V_r \setminus \{j, \ell\}`$ gives $`e_j - e_\ell = (e_i + e_j) - (e_i + e_\ell) \in M_G`$; and for the hub $`v_0`$ and any $`w_r \in V_r \setminus \{u_r\}`$, we have $`e_{v_0} - e_{w_r} = (e_{v_0} + e_{u_r}) - (e_{u_r} + e_{w_r}) \in M_G`$. Because $`G`$ is connected, differences $`e_v - e_w`$ for all $`v, w \in V(G)`$ lie in $`M_G`$, forcing $`M_G = \{y \in \mathbb{Z}^n : \sum_{v \in V(G)} y_v = 0\}`$. Fixing any vertex $`v_* \in V(P_G)`$ (which has coordinate sum $`2`$), we obtain $`\mathop{\mathrm{aff}}_{\mathbb{Z}}(V(P_G)) = v_* + M_G = \{x \in \mathbb{Z}^n : \sum_v x_v = 2\} = \mathop{\mathrm{aff}}(P_G) \cap \mathbb{Z}^n`$ (so $`P_G`$ is spanning). Furthermore, since $`2 e_i = (e_i + e_j) + (e_i + e_\ell) - (e_j + e_\ell) \in \mathbb{Z}A_G`$ for every $`i \in V_1`$ and $`M_G \subseteq \mathbb{Z}A_G`$, every $`x \in \mathbb{Z}^n`$ with even coordinate sum $`2m`$ satisfies $`x = m(2e_i) + (x - 2m e_i) \in \mathbb{Z}A_G`$, proving $`\mathbb{Z}A_G = \{x \in \mathbb{Z}^n : \sum_v x_v \equiv 0 \pmod{2}\}`$. Since every point $`x \in t P_G`$ satisfies $`\sum_v x_v = 2t \equiv 0 \pmod{2}`$, it follows that $`t P_G \cap \mathbb{Z}^n = t P_G \cap \mathbb{Z}A_G`$ for every integer $`t \ge 0`$.

*Single-clique generating functions $`f_A(z)`$ and $`f_B(z)`$.* Fix $`a \ge 3`$, label the vertices of $`K_a`$ by $`0`$ (the hub-adjacent vertex $`u_r`$) and $`1, \dots, a - 1`$, and write $`x = (x_0, y) \in \mathbb{Z}_{\ge 0} \times \mathbb{Z}_{\ge 0}^{a - 1}`$, $`S_o := \sum_{j=1}^{a-1} y_j`$, $`S := x_0 + S_o`$, and $`M := \max_{1 \le j \le a - 1} y_j`$. Validity means $`2 M \le S`$.

1. **Generating function* $`f_A(z) := \sum_{x \text{ valid}} z^{A(x)}`$*, where $`A(x) = \max(S, 2 x_0)`$.
   Partition valid $`x`$ into two disjoint cases:
   - *Case 1: $`2 x_0 \le S`$.* Then $`2 x_v \le S`$ holds for all $`v \in \{0, \dots, a - 1\}`$, and $`A(x) = S`$. By Lemma 1(2), the generating function is $`F_a(z) = \frac{(1 + z)^a - a z(1 + z)}{(1 - z^2)^a}`$.
   - *Case 2: $`2 x_0 > S`$ (i.e., $`x_0 > S_o`$).* Then $`x_0 \ge 1`$ and $`2 M \le 2 S_o < S_o + x_0 = S`$, so validity holds automatically for every $`y \in \mathbb{Z}_{\ge 0}^{a - 1}`$ with $`S_o \le x_0 - 1`$, and $`A(x) = 2 x_0`$. By stars-and-bars (adding a slack coordinate), the number of $`y \in \mathbb{Z}_{\ge 0}^{a - 1}`$ with $`\sum_{j=1}^{a-1} y_j \le x_0 - 1`$ is $`\binom{(x_0 - 1) + (a - 1)}{a - 1} = \binom{x_0 + a - 2}{a - 1}`$. Summing over $`x_0 \ge 1`$ gives
     

```math
\sum_{x_0 = 1}^{\infty} \binom{x_0 + a - 2}{a - 1} z^{2 x_0} = \frac{z^2}{(1 - z^2)^a}.
```

   Adding both cases yields
   

```math
f_A(z) = \frac{(1 + z)^a - a z(1 + z) + z^2}{(1 - z^2)^a} = \frac{Q_a(z)}{(1 - z^2)^a}.
```

2. **Generating function* $`f_B(z) := \sum_{x \text{ valid}} z^{B(x)}`$*, where $`B(x) = \min(S + x_0,\; 2 S - 2 M)`$.
   Notice $`S + x_0 \le 2 S - 2 M \iff 2 M \le S - x_0 = S_o`$. Partition valid $`x`$ into two disjoint cases:
   - *Case 1: $`2 M \le S_o`$.* Then $`2 M \le S_o \le S_o + x_0 = S`$ holds automatically for every $`x_0 \ge 0`$, and $`B(x) = S + x_0 = 2 x_0 + S_o`$. Since $`a - 1 \ge 2`$, the number of $`y \in \mathbb{Z}_{\ge 0}^{a - 1}`$ with sum $`S_o`$ and $`2 M \le S_o`$ is $`c_{a-1}(S_o)`$, whose generating function is $`F_{a-1}(z)`$ by Lemma 1(2). Summing independently over $`x_0 \ge 0`$ multiplies by $`(1 - z^2)^{-1}`$, giving $`\frac{F_{a-1}(z)}{1 - z^2}`$.
   - *Case 2: $`2 M > S_o`$.* Since $`2 M > S_o`$, at most one coordinate of $`y \in \mathbb{Z}_{\ge 0}^{a - 1}`$ can exceed $`S_o / 2`$, so there is a unique index $`j^* \in \{1, \dots, a - 1\}`$ achieving $`y_{j^*} = M`$ ($`a - 1`$ choices). Let $`S' := S_o - M \ge 0`$ be the sum of the remaining $`a - 2 \ge 1`$ coordinates of $`y`$. Then $`2 M > S_o = M + S' \iff M > S'`$, so set $`q := M - S' \ge 1`$. Validity $`2 M \le S = x_0 + M + S'`$ is equivalent to $`M - S' \le x_0`$, i.e., $`q \le x_0`$, so set $`e := x_0 - q \ge 0`$. Under this bijection, the remaining $`a - 2`$ coordinates of $`y`$ are arbitrary nonnegative integers summing to $`S'`$ (count $`\binom{S' + a - 3}{a - 3}`$), $`q \ge 1`$ and $`e \ge 0`$ are free integers, and
     

```math
B(x) = 2 S - 2 M = 2(x_0 + M + S') - 2 M = 2 x_0 + 2 S' = 2(q + e + S').
```

     Summing over $`j^*, S' \ge 0, q \ge 1, e \ge 0`$ gives
     

```math
(a - 1) \left(\sum_{S' = 0}^{\infty} \binom{S' + a - 3}{a - 3} z^{2 S'}\right)\left(\sum_{q = 1}^{\infty} z^{2q}\right)\left(\sum_{e = 0}^{\infty} z^{2e}\right) = \frac{(a - 1) z^2}{(1 - z^2)^{a - 2}(1 - z^2)(1 - z^2)} = \frac{(a - 1) z^2}{(1 - z^2)^a}.
```

   Adding Cases 1 and 2 and applying Lemma 1(2) for $`F_{a-1}(z)`$ yields
   

```math
f_B(z) = \frac{(1 + z)^{a - 1} - (a - 1) z (1 + z) + (a - 1) z^2}{(1 - z^2)^a} = \frac{(1 + z)^{a - 1} - (a - 1) z}{(1 - z^2)^a} = \frac{R_a(z)}{(1 - z^2)^a}.
```

*Ehrhart series.* By Lemma 2(3), for every integer $`t \ge 1`$,

```math
E_{P_G}(t) = \sum_{m=0}^{2t} [z^m] \prod_{r=1}^k f_{A, a_r}(z) - \sum_{m=0}^{2t - 1} [z^m] \prod_{r=1}^k f_{B, a_r}(z) = [z^{2t}] \frac{\prod_{r=1}^k f_{A, a_r}(z) - z \prod_{r=1}^k f_{B, a_r}(z)}{1 - z}.
```

At $`t = 0`$, the right-hand side equals $`[z^0] \prod_{r=1}^k f_{A, a_r}(z) = 1 = E_{P_G}(0)`$, so the identity holds for all $`t \ge 0`$. Substituting $`f_{A, a}(z) = Q_a(z)/(1 - z^2)^a`$, $`f_{B, a}(z) = R_a(z)/(1 - z^2)^a`$, and $`\frac{1}{1 - z} = \frac{1 + z}{1 - z^2}`$, we obtain (with $`d = \sum_{r=1}^k a_r`$)

```math
E_{P_G}(t) = [z^{2t}] \frac{S(z)}{(1 - z^2)^{d + 1}}.
```

Extracting the even part in $`z`$ and setting $`x = z^2`$ gives $`\sum_{t \ge 0} E_{P_G}(t)\, x^t = \frac{h^*_{P_G}(x)}{(1 - x)^{d + 1}}`$ with $`h^*_{P_G}(z^2) = \frac{S(z) + S(-z)}{2}`$ (note $`\deg_z S(z) \le 1 + \max(d,\; 1 + d - k) = d + 1`$, with equality for $`k \ge 2`$ and $`\deg_z S(z) = d`$ for $`k = 1`$ due to leading-term cancellation in $`Q_a(z) - z R_a(z)`$, so $`\deg_x h^*_{P_G}(x) \le \lfloor (d + 1)/2 \rfloor \le d`$). Expanding $`Q_a(z)^4 = ((1+z)^a - z(a + (a-1)z))^4`$ and $`R_a(z)^4 = ((1+z)^{a-1} - (a-1)z)^4`$ by the binomial theorem and extracting $`[z^{2j}]`$ yields the explicit formula for $`G_{\mathrm{conn}}(4, a)`$. $`\square`$

---

## 4. Integral Representation of the Linear Ehrhart Coefficient

### Lemma 3 (Exact Beta-integral formula for $`[t^1] E_P(t)`$)

Let $`P`$ be a $`d`$-dimensional lattice polytope ($`d \ge 1`$) with $`h^*`$-polynomial $`h^*_P(x) = \sum_{j=0}^d h_j x^j`$ ($`h_0 = 1`$). Then:
1. 

```math
[t^1] E_P(t) = H_d + \sum_{j=1}^d (-1)^{j - 1} \frac{h_j}{j \binom{d}{j}}, \qquad \text{where } H_d := \sum_{m=1}^d \frac{1}{m}.
```

2. 

```math
[t^1] E_P(t) = \int_0^1 \frac{1 - (1 - u)^d\, h^*_P\!\left(-\frac{u}{1 - u}\right)}{u}\, du = 2 \int_0^{\pi/2} \big(1 - \cos^{2d}\theta\, h^*_P\big(-\tan^2\theta\big)\big) \cot\theta\, d\theta.
```

3. Moreover, if $`h^*_P(z^2) = \frac{S(z) + S(-z)}{2}`$ for a polynomial $`S(z) \in \mathbb{R}[z]`$ with real coefficients, then
   

```math
[t^1] E_P(t) = 2 \int_0^{\pi/2} \big(1 - \cos^{2d}\theta\, \mathop{\mathrm{Re}}\big(S(i\tan\theta)\big)\big) \cot\theta\, d\theta.
```

4. *(Linearity for zero-constant summands.)* For any real polynomial $`T(z) \in \mathbb{R}[z]`$ with $`T(0) = 0`$ whose even part $`f(x) = \sum_{j=1}^d f_j x^j`$ ($`f(z^2) = \frac{T(z) + T(-z)}{2}`$) has degree at most $`d`$,
   

```math
-2 \int_0^{\pi/2} \cos^{2d}\theta\, \mathop{\mathrm{Re}}\big(T(i\tan\theta)\big) \cot\theta\, d\theta = \sum_{j=1}^d (-1)^{j - 1} \frac{f_j}{j \binom{d}{j}}.
```

**Proof.**
*(1)* In $`E_P(t) = \sum_{j=0}^d h_j \binom{t + d - j}{d}`$, the $`j = 0`$ term is $`\binom{t + d}{d} = \frac{1}{d!}\prod_{m=1}^d (t + m) = 1 + H_d t + O(t^2)`$. For $`1 \le j \le d`$, the product $`\binom{t + d - j}{d} = \frac{t}{d!}\prod_{m=1}^{d-j}(t + m)\prod_{r=1}^{j-1}(t - r)`$ has linear coefficient

```math
[t^1]\binom{t + d - j}{d} = \frac{(d - j)!\, (-1)^{j - 1} (j - 1)!}{d!} = \frac{(-1)^{j - 1}}{j \binom{d}{j}}.
```

*(2)* Use $`H_d = \int_0^1 \frac{1 - (1 - u)^d}{u}\, du`$ and the Beta integral $`\frac{(j - 1)!\,(d - j)!}{d!} = \int_0^1 u^{j - 1} (1 - u)^{d - j}\, du`$ for $`1 \le j \le d`$:

```math
[t^1] E_P(t) = \int_0^1 \frac{1 - (1 - u)^d - \sum_{j=1}^d h_j (-u)^j (1 - u)^{d - j}}{u}\, du = \int_0^1 \frac{1 - (1 - u)^d h^*_P\!\left(-\frac{u}{1 - u}\right)}{u}\, du.
```

(The numerator is a polynomial in $`u`$ vanishing at $`u = 0`$, so the integrand is a polynomial in $`u`$.) Substituting $`u = \sin^2\theta`$ ($`\theta \in [0, \pi/2]`$) gives $`1 - u = \cos^2\theta`$, $`-\frac{u}{1 - u} = -\tan^2\theta`$, and $`\frac{du}{u} = \frac{2\sin\theta\cos\theta}{\sin^2\theta}\, d\theta = 2\cot\theta\, d\theta`$, proving (2).
*(3)–(4)* Since $`S`$ and $`T`$ have real coefficients, $`S(-i\tan\theta) = \overline{S(i\tan\theta)}`$, so $`h^*_P(-\tan^2\theta) = h^*_P((i\tan\theta)^2) = \frac{1}{2}(S(i\tan\theta) + S(-i\tan\theta)) = \mathop{\mathrm{Re}}(S(i\tan\theta))`$, proving (3). The identical substitution $`u = \sin^2\theta`$ and Beta integral applied term-by-term to $`-f(-\frac{u}{1-u})(1-u)^d / u = -\sum_{j=1}^d f_j (-1)^j u^{j-1}(1-u)^{d-j}`$ gives (4). $`\square`$

We will also use the following standard elementary inequalities on $`[0, \pi/2]`$:
- $`\cos\theta \le e^{-\theta^2 / 2}`$ for all $`\theta \in [0, \pi/2]`$ (since $`g(\theta) := \ln\cos\theta + \frac{1}{2}\theta^2`$ has $`g(0) = 0`$ and $`g'(\theta) = \theta - \tan\theta \le 0`$ on $`[0, \pi/2)`$), and $`\sin\theta \le \theta`$ for $`\theta \ge 0`$.
- Consequently, for every real $`M > 0`$:
  

```math
\begin{aligned}
2\int_0^{\pi/2} \cos^M\theta\, d\theta &\le 2\int_0^{\infty} e^{-M\theta^2 / 2}\, d\theta = \sqrt{\frac{2\pi}{M}},
\\ 2\int_0^{\pi/2} \sin^2\theta \cos^M\theta\, d\theta &\le 2\int_0^{\infty} \theta^2 e^{-M\theta^2 / 2}\, d\theta = \frac{\sqrt{2\pi}}{M^{3/2}},
\\ 2\int_0^{\pi/2} \sin^4\theta \cos^M\theta\, d\theta &\le 2\int_0^{\infty} \theta^4 e^{-M\theta^2 / 2}\, d\theta = \frac{3\sqrt{2\pi}}{M^{5/2}},
\end{aligned}
```

  together with the exact evaluations $`2\int_0^{\pi/2} \sin\theta \cos^M\theta\, d\theta = \frac{2}{M + 1}`$ and $`2\int_0^{\pi/2} \sin^3\theta \cos^M\theta\, d\theta = 2\left(\frac{1}{M + 1} - \frac{1}{M + 3}\right) = \frac{4}{(M + 1)(M + 3)}`$.
- For every positive integer $`N`$, $`H_N = 1 + \sum_{m=2}^N \frac{1}{m} \le 1 + \int_1^N \frac{dx}{x} = 1 + \ln N`$.
- Pure rational bounds for constants:
  - $`\sqrt{2\pi} < \frac{251}{100}`$ (since $`\left(\frac{251}{100}\right)^2 = 6.3001 > 6.2832 > 2\pi`$);
  - $`\ln 2 < \frac{7}{10}`$ (since $`e^{7/10} > 1 + \frac{7}{10} + \frac{1}{2}\left(\frac{7}{10}\right)^2 + \frac{1}{6}\left(\frac{7}{10}\right)^3 = \frac{12013}{6000} > 2`$), whence $`\ln N < 10\ln 2 < 7`$ for all $`N \le 1024 = 2^{10}`$.

---

## 5. Proof of Main Theorem, Part 1: Infinite Family $`4 K_a`$ ($`a \ge 14`$)

Let $`a \ge 4`$ and $`d = 4a - 1`$. By Proposition 1 and Lemma 3(3) with $`S(z) = P_a(z)^4 = \big((1 + z)^a - a z(1 + z)\big)^4`$,

```math
[t^1] E_{P_{4 K_a}}(t) = 2 \int_0^{\pi/2} \left(1 - \frac{\mathop{\mathrm{Re}}\!\big((A(\theta) - i B(\theta))^4\big)}{\cos^2\theta}\right) \cot\theta\, d\theta,
```

where using $`1 + i\tan\theta = \frac{e^{i\theta}}{\cos\theta}`$ and $`\cos^{2d}\theta = \cos^{8a - 2}\theta = \frac{\cos^{8a}\theta}{\cos^2\theta}`$ we set

```math
A(\theta) := \cos^a\theta\, e^{i a \theta}, \qquad B(\theta) := a \sin\theta \cos^{2a - 2}\theta\, e^{i\theta}.
```

Expanding $`(A - i B)^4 = \sum_{r=0}^4 \binom{4}{r} A^{4 - r} (-i B)^r`$ splits $`[t^1] E_{P_{4 K_a}}(t) = R_0(a) + R_1(a) + R_2(a) + R_3(a) + R_4(a)`$:

1. **Term $`r = 0`$:** The $`r = 0`$ part corresponds to $`S_0(z) = (1 + z)^{4a}`$, i.e., $`[z^{2t}] \frac{(1+z)^{4a}}{(1-z^2)^{4a}} = [z^{2t}] \frac{1}{(1-z)^{4a}} = \binom{2t + 4a - 1}{4a - 1}`$, whose linear coefficient is exactly
   

```math
R_0(a) = 2 H_{4a - 1} \le 2\big(1 + \ln(4a - 1)\big).
```

2. **Term $`r = 4`$:** The $`r = 4`$ part corresponds to $`S_4(z) = \big(-a z (1 + z)\big)^4 = a^4 z^4 (1 + 4z + 6z^2 + 4z^3 + z^4)`$, whose even part in $`x = z^2`$ is $`a^4 (x^2 + 6 x^3 + x^4)`$. By Lemma 3(4),
   

```math
R_4(a) = a^4 \left(-\frac{1}{2\binom{4a - 1}{2}} + \frac{6}{3\binom{4a - 1}{3}} - \frac{1}{4\binom{4a - 1}{4}}\right) < -\frac{a^4}{(4a - 1)(4a - 2)} + \frac{12 a^4}{(4a - 1)(4a - 2)(4a - 3)} = -\frac{a^4 (4a - 15)}{(4a - 1)(4a - 2)(4a - 3)}.
```

   Since $`\frac{4a}{4a-1} > 1`$ and $`\frac{4a}{4a-2} > 1`$ and $`4a - 15 > 0`$ for all $`a \ge 4`$,
   

```math
\frac{R_4(a)}{a^2} < -\frac{1}{16} \cdot \frac{4a - 15}{4a - 3} = -\frac{1}{16}\left(1 - \frac{12}{4a - 3}\right).
```

3. **Terms $`r = 1, 2, 3`$:** Since $`|A(\theta)| = \cos^a\theta`$, $`|B(\theta)| = a \sin\theta \cos^{2a - 2}\theta`$, and $`\frac{\cot\theta}{\cos^2\theta} = \frac{1}{\sin\theta\cos\theta}`$, the triangle inequality gives
   

```math
|R_r(a)| \le 2 \binom{4}{r} a^r \int_0^{\pi/2} \sin^{r - 1}\theta \cos^{(4 + r)a - 2r - 1}\theta\, d\theta.
```

   Applying the elementary integral bounds of Section 4:
   - $`|R_1(a)| \le 4 a \sqrt{\frac{2\pi}{5a - 3}}`$,
   - $`|R_2(a)| \le 6 a^2 \cdot \frac{2}{6a - 4} = \frac{6 a^2}{3a - 2}`$,
   - $`|R_3(a)| \le 4 a^3 \cdot \frac{\sqrt{2\pi}}{(7a - 7)^{3/2}}`$.

Combining all five bounds and dividing by $`a^2`$ yields, for every integer $`a \ge 4`$:

```math
\frac{[t^1] E_{P_{4 K_a}}(t)}{a^2} < \Phi_1(a) := \frac{2\big(1 + \ln(4a - 1)\big)}{a^2} + \frac{4\sqrt{2\pi}}{a\sqrt{5a - 3}} + \frac{6}{3a - 2} + \frac{4\sqrt{2\pi}\, a}{(7a - 7)^{3/2}} - \frac{1}{16}\left(1 - \frac{12}{4a - 3}\right).
```

**Monotonicity of $`\Phi_1(a)`$ for $`a \ge 4`$.** Every term of $`\Phi_1(a)`$ is strictly decreasing in $`a`$ on $`[4, \infty)`$:
- $`\frac{d}{da}\left(\frac{1 + \ln(4a - 1)}{a^2}\right) = \frac{\frac{4a}{4a - 1} - 2(1 + \ln(4a - 1))}{a^3} < 0`$ (since $`\frac{4a}{4a-1} < 2 < 2(1 + \ln(4a-1))`$);
- $`\frac{4\sqrt{2\pi}}{a\sqrt{5a - 3}}`$, $`\frac{6}{3a - 2}`$, and $`\frac{12}{16(4a - 3)}`$ have positive constant numerators and strictly increasing denominators;
- $`\frac{d}{da}\left(\frac{a}{(a - 1)^{3/2}}\right) = -\frac{a + 2}{2 (a - 1)^{5/2}} < 0`$.

**Evaluation at $`a = 160`$.** Using $`\sqrt{2\pi} < \frac{251}{100}`$, $`\ln(639) < 7`$, $`5(160) - 3 = 797 > 28^2`$, and $`7(160) - 7 = 1113 > 33^2`$:

```math
\Phi_1(160) < \frac{16}{160^2} + \frac{4 \cdot 251}{100 \cdot 160 \cdot 28} + \frac{6}{478} + \frac{4 \cdot 251 \cdot 160}{100 \cdot 1113 \cdot 33} - \frac{1}{16}\left(1 - \frac{12}{637}\right) = -\frac{27705297437}{12781104336000} \approx -0.00216768 < 0.
```

By monotonicity, $`[t^1] E_{P_{4 K_a}}(t) < a^2 \Phi_1(160) < 0`$ for **all integers* $`a \ge 160`$*.

**Finite range $`14 \le a \le 160`$.** Using Proposition 1 and Lemma 3(1), exact unrounded rational arithmetic (verified by `verify.py`) certifies $`[t^1] E_{P_{4 K_a}}(t) < 0`$ for every integer $`14 \le a \le 160`$. Together with the analytic bound for $`a \ge 160`$, this proves $`[t^1] E_{P_{4 K_a}}(t) < 0`$ for **every integer* $`a \ge 14`$*. Moreover, the bounds above immediately imply $`[t^1] E_{P_{4 K_a}}(t) = -\frac{1}{16} a^2 + O(a^{3/2})`$. $`\square`$

---

## 6. Proof of Main Theorem, Part 2: Connected Infinite Family $`G_{\mathrm{conn}}(4, a)`$ ($`a \ge 15`$)

Let $`a \ge 4`$ and $`d = 4a`$. By Proposition 2 and Lemma 3(3) with $`S(z) = (1 + z)\big(Q_a(z)^4 - z R_a(z)^4\big)`$,

```math
[t^1] E_{P_{G_{\mathrm{conn}}(4, a)}}(t) = 2 \int_0^{\pi/2} \big(1 - \cos^{8a}\theta\, \mathop{\mathrm{Re}}\big(S(i\tan\theta)\big)\big) \cot\theta\, d\theta.
```

Set $`b := a - 1`$. At $`z = i\tan\theta`$, using $`1 + i\tan\theta = \frac{e^{i\theta}}{\cos\theta}`$, we have:

```math
\cos^{2a}\theta\, Q_a(i\tan\theta) = \cos^{2a}\theta \left(\frac{e^{i a \theta}}{\cos^a\theta} - i a \frac{\sin\theta}{\cos\theta} + b \frac{\sin^2\theta}{\cos^2\theta}\right) = A(\theta) - i \widetilde{B}(\theta),
```

where

```math
A(\theta) := \cos^a\theta\, e^{i a \theta}, \qquad \widetilde{B}(\theta) := \sin\theta \cos^{2a - 2}\theta\, \big(a \cos\theta + i b \sin\theta\big).
```

Since $`0 < b = a - 1 < a`$, we have $`|a\cos\theta + i b \sin\theta| = \sqrt{a^2\cos^2\theta + b^2\sin^2\theta} \le a`$, whence $`|\widetilde{B}(\theta)| \le a \sin\theta \cos^{2a - 2}\theta`$. Similarly,

```math
\cos^{2a}\theta\, R_a(i\tan\theta) = \cos^{a + 1}\theta\, e^{i b \theta} - i b \sin\theta \cos^{2a - 1}\theta.
```

Expanding $`\cos^{8a}\theta\, S(i\tan\theta) = \frac{e^{i\theta}}{\cos\theta}(A - i\widetilde{B})^4 - i\tan\theta \frac{e^{i\theta}}{\cos\theta} \big(\cos^{2a}\theta\, R_a(i\tan\theta)\big)^4`$ splits $`[t^1] E_{P_{G_{\mathrm{conn}}(4, a)}}(t)`$ into $`\widetilde{R}_0 + \widetilde{R}_1 + \widetilde{R}_2 + \widetilde{R}_3 + \widetilde{R}_4 + R_{\mathrm{hub}}`$:

1. **Term $`r = 0`$ of $`Q_a^4`$:** Corresponds to $`(1 + z)^{4a + 1}`$, i.e., $`[z^{2t}] \frac{(1+z)^{4a+1}}{(1-z^2)^{4a+1}} = [z^{2t}]\frac{1}{(1-z)^{4a+1}} = \binom{2t + 4a}{4a}`$, whose linear coefficient is exactly
   

```math
\widetilde{R}_0(a) = 2 H_{4a} \le 2\big(1 + \ln(4a)\big).
```

2. **Term $`r = 4`$ of $`Q_a^4`$:** Corresponds to $`(1 + z)\big(-a z - b z^2\big)^4 = (1 + z) z^4 (a + b z)^4`$, whose even part in $`x = z^2`$ is
   

```math
a^4 x^2 + \big(6 a^2 b^2 + 4 a^3 b\big) x^3 + \big(b^4 + 4 a b^3\big) x^4.
```

   By Lemma 3(4) (with $`d = 4a`$), dropping the strictly negative $`x^4`$ term and using $`b < a`$:
   

```math
\widetilde{R}_4(a) = -\frac{a^4}{2\binom{4a}{2}} + \frac{6 a^2 b^2 + 4 a^3 b}{3\binom{4a}{3}} - \frac{b^4 + 4 a b^3}{4\binom{4a}{4}} < -\frac{a^4}{4a(4a - 1)} + \frac{10 a^4}{3 \cdot \frac{4a(4a-1)(4a-2)}{6}} < -\frac{a^2}{16} + \frac{5 a^3}{(4a - 1)(4a - 2)}.
```

3. **Terms $`r = 1, 2, 3`$ of $`Q_a^4`$:** Since $`\left|\frac{e^{i\theta}}{\cos\theta}\right| \cot\theta = \frac{1}{\sin\theta}`$, the triangle inequality gives
   

```math
|\widetilde{R}_r(a)| \le 2\binom{4}{r} a^r \int_0^{\pi/2} \sin^{r - 1}\theta \cos^{(4 + r)a - 2r}\theta\, d\theta,
```

   yielding:
   - $`|\widetilde{R}_1(a)| \le 4 a \sqrt{\frac{2\pi}{5a - 2}}`$,
   - $`|\widetilde{R}_2(a)| \le 6 a^2 \cdot \frac{2}{6a - 3} = \frac{12 a^2}{6a - 3}`$,
   - $`|\widetilde{R}_3(a)| \le 4 a^3 \cdot \frac{\sqrt{2\pi}}{(7a - 6)^{3/2}}`$.
4. **Hub term $`R_{\mathrm{hub}}(a)`$ from $`-z(1 + z) R_a(z)^4`$:** Since $`\left|i\tan\theta \cdot \frac{e^{i\theta}}{\cos\theta}\right| \cot\theta = \frac{1}{\cos\theta}`$, the triangle inequality and binomial expansion of $`\big(\cos^{a+1}\theta + b \sin\theta \cos^{2a - 1}\theta\big)^4`$ give
   

```math
|R_{\mathrm{hub}}(a)| \le \sum_{r=0}^4 \binom{4}{r} b^r \cdot 2 \int_0^{\pi/2} \sin^r\theta \cos^{(4 + r)a + 3 - 2r}\theta\, d\theta.
```

   Applying the elementary integral bounds of Section 4 and $`b = a - 1 < a`$:
   - $`r = 0`$: $`\le \sqrt{\frac{2\pi}{4a + 3}}`$,
   - $`r = 1`$: $`= 4 b \cdot \frac{2}{5a + 2} < \frac{8 a}{5a + 2}`$,
   - $`r = 2`$: $`\le 6 b^2 \cdot \frac{\sqrt{2\pi}}{(6a - 1)^{3/2}} < \frac{6\sqrt{2\pi}\, a^2}{(6a - 1)^{3/2}}`$,
   - $`r = 3`$: $`= 4 b^3 \cdot \frac{4}{(7a - 2)(7a)} < \frac{16 a^2}{7(7a - 2)}`$,
   - $`r = 4`$: $`\le b^4 \cdot \frac{3\sqrt{2\pi}}{(8a - 5)^{5/2}} < \frac{3\sqrt{2\pi}\, a^4}{(8a - 5)^{5/2}}`$.

Combining all bounds and dividing by $`a^2`$ gives, for every integer $`a \ge 4`$:

```math
\begin{aligned}
\frac{[t^1] E_{P_{G_{\mathrm{conn}}(4, a)}}(t)}{a^2} < \Phi_2(a) :=\;& \frac{2\big(1 + \ln(4a)\big)}{a^2} + \frac{4\sqrt{2\pi}}{a\sqrt{5a - 2}} + \frac{12}{6a - 3} + \frac{4\sqrt{2\pi}\, a}{(7a - 6)^{3/2}} + \frac{5 a}{(4a - 1)(4a - 2)}
\\ &+ \frac{\sqrt{2\pi}}{a^2\sqrt{4a + 3}} + \frac{8}{a(5a + 2)} + \frac{6\sqrt{2\pi}}{(6a - 1)^{3/2}} + \frac{16}{7(7a - 2)} + \frac{3\sqrt{2\pi}\, a^2}{(8a - 5)^{5/2}} - \frac{1}{16}.
\end{aligned}
```

**Monotonicity of $`\Phi_2(a)`$ for $`a \ge 4`$.** Every non-constant term of $`\Phi_2(a)`$ is strictly decreasing on $`[4, \infty)`$:
- $`\frac{d}{da}\left(\frac{1 + \ln(4a)}{a^2}\right) = \frac{1 - 2(1 + \ln(4a))}{a^3} < 0`$;
- $`\frac{d}{da}\left(\frac{a}{(7a - 6)^{3/2}}\right) = -\frac{\frac{7}{2}a + 6}{(7a - 6)^{5/2}} < 0`$;
- $`\frac{5a}{(4a-1)(4a-2)} = \frac{5}{16a - 12 + 2/a}`$ has denominator derivative $`16 - 2/a^2 > 0`$;
- $`\frac{d}{da}\left(\frac{a^2}{(8a - 5)^{5/2}}\right) = -\frac{a(4a + 10)}{(8a - 5)^{7/2}} < 0`$;
- all remaining positive terms have constant numerators and strictly increasing denominators.

**Evaluation at $`a = 180`$.** Using $`\sqrt{2\pi} < \frac{251}{100}`$, $`\ln(720) < 7`$, and the integer square lower bounds $`5(180)-2 = 898 > 29^2`$, $`7(180)-6 = 1254 > 35^2`$, $`4(180)+3 = 723 > 26^2`$, $`6(180)-1 = 1079 > 32^2`$, and $`8(180)-5 = 1435 > 37^2`$:

```math
\begin{aligned}
\Phi_2(180) <\;& \frac{16}{180^2} + \frac{4 \cdot 251}{100 \cdot 180 \cdot 29} + \frac{12}{1077} + \frac{4 \cdot 251 \cdot 180}{100 \cdot 1254 \cdot 35} + \frac{5 \cdot 180}{719 \cdot 718}
\\ &+ \frac{251}{100 \cdot 180^2 \cdot 26} + \frac{8}{180 \cdot 902} + \frac{6 \cdot 251}{100 \cdot 1079 \cdot 32} + \frac{16}{7 \cdot 1258} + \frac{3 \cdot 251 \cdot 180^2}{100 \cdot 1435^2 \cdot 37} - \frac{1}{16}
\\ =\;& -\frac{22418418329596192105649}{43594847233294285661040000} \approx -0.00051424 < 0.
\end{aligned}
```

By monotonicity, $`[t^1] E_{P_{G_{\mathrm{conn}}(4, a)}}(t) < a^2 \Phi_2(180) < 0`$ for **all integers* $`a \ge 180`$*.

**Finite range $`15 \le a \le 180`$.** Using Proposition 2 and Lemma 3(1), exact unrounded rational arithmetic (verified by `verify.py`) certifies $`[t^1] E_{P_{G_{\mathrm{conn}}(4, a)}}(t) < 0`$ for every integer $`15 \le a \le 180`$. Combining both ranges proves $`[t^1] E_{P_{G_{\mathrm{conn}}(4, a)}}(t) < 0`$ for **every integer* $`a \ge 15`$*, and the bounds above show $`[t^1] E_{P_{G_{\mathrm{conn}}(4, a)}}(t) = -\frac{1}{16} a^2 + O(a^{3/2})`$. $`\square`$

---

## 7. Independent Computational Verification Summary

The standalone script `verify.py` performs three independent, exact verification passes (with zero floating-point trust):

1. **Raw convex-hull certification on small graphs:** On $`2 K_3`$ ($`t \le 3`$), $`2 K_4`$ ($`t \le 2`$), $`G_{\mathrm{conn}}(2, 3)`$ ($`t \le 3`$), $`G_{\mathrm{conn}}(2, 4)`$ ($`t \le 2`$), and $`G_{\mathrm{conn}}(3, 3)`$ ($`t \le 2`$), every integer point $`x \in \mathbb{Z}_{\ge 0}^n`$ with $`\sum x_i = 2t`$ and $`x_i \le t`$ is certified inside or outside $`t P_G`$ via an exact rational primal basic feasible solution ($`A w = x`$, $`w \in \mathbb{Q}_{\ge 0}^{|E|}`$) or an exact rational Farkas certificate ($`y^T A \ge 0`$, $`y^T x < 0`$, $`y \in \mathbb{Q}^n`$), matching Lemmas 1–2 point-for-point and matching Propositions 1–2 in exact count.
2. **Independent combinatorial count & full degree-$`d`$ Ehrhart interpolation:** For $`K_{14}\sqcup K_{14}\sqcup K_{14}\sqcup K_{13}`$, $`4 K_{14}`$, $`4 K_{15}`$, $`G_{\mathrm{conn}}(15,15,15,14)`$, $`G_{\mathrm{conn}}(4, 15)`$, and $`G_{\mathrm{conn}}(4, 16)`$, the full Ehrhart polynomial $`E_{P_G}(t)`$ is interpolated in exact rational arithmetic directly from raw combinatorial lattice-point counts (without invoking Propositions 1–2), verified at all $`t = 0, \dots, d + 4`$ (4 overdetermined points beyond degree $`d`$), cross-checked against Propositions 1–2, and confirmed to have exact negative Ehrhart coefficients.
3. **Complete infinite-family certification:** Exact unrounded rational arithmetic certifies $`[t^1] E_{P_{4 K_a}}(t) < 0`$ for all $`14 \le a \le 160`$ and $`[t^1] E_{P_{G_{\mathrm{conn}}(4, a)}}(t) < 0`$ for all $`15 \le a \le 180`$, and certifies all pure-rational constant bounds and the strictly negative rational values of the monotonic upper bounds at $`a = 160`$ and $`a = 180`$.
