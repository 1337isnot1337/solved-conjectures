# Complete Resolution of the Akbari–Ghandehari–Hadian–Mohammadian Conjecture on Commuting Graphs of Finite Matrix Rings

## 1. Conjecture Statement and Primary Sources

For a noncommutative ring $`R`$ with center $`Z(R)`$, its **commuting graph** $`\Gamma(R)`$ is the simple undirected graph with vertex set $`R \setminus Z(R)`$ in which two distinct vertices $`x, y`$ are adjacent if and only if $`xy = yx`$.

**Conjecture (Akbari–Ghandehari–Hadian–Mohammadian, 2004).**
*Let $`F`$ be a finite field and let $`m \ge 2`$. If $`R`$ is a ring with identity such that*

```math
\Gamma(R) \cong \Gamma(M_m(F)),
```

*then $`R \cong M_m(F)`$.*

**Primary sources and prior state of the art:**
- S. Akbari, M. Ghandehari, M. Hadian, and A. Mohammadian, *On commuting graphs of semisimple rings*, Linear Algebra Appl. **390** (2004), 345–355 (doi:10.1016/j.laa.2004.05.001): posed the conjecture.
- A. Abdollahi, *Commuting graphs of full matrix rings over finite fields*, Linear Algebra Appl. **428** (2008), no. 11–12, 2947–2954 (doi:10.1016/j.laa.2008.01.036): proved that $`\Gamma(R) \cong \Gamma(M_m(F))`$ implies $`|R| = |M_m(F)|`$ (and hence $`|Z(R)| = |F|`$) for every finite field $`F`$, every $`m \ge 2`$, and every ring $`R`$ with identity.
- A. Mohammadian, *On commuting graphs of finite matrix rings*, Comm. Algebra **38** (2010), no. 3, 988–994 (doi:10.1080/00927870902911771): proved the conjecture for $`m = 2`$.
- H. R. Dorbidi, *On a conjecture about the commuting graphs of finite matrix rings*, Finite Fields Appl. **56** (2019), 93–96: proved $`m = 2^a 3^b`$ ($`a \ge 1, b \ge 0`$).
- H. R. Dorbidi and R. Manaviyat, *The commuting graph of the ring* $`M_3(\mathbb{F}_q)`$, Linear Multilinear Algebra **72** (2024), no. 1, 25–30: proved $`m = 3`$ under the extra assumption that $`Z(R)`$ is a field.
- H. Shahverdi and V. Shahverdi, *Finite matrix rings of even size are determined by their commuting graphs*, arXiv:2610.37150 (Oct 2026): proved the conjecture for every even integer $`m = 2n \ge 2`$, and remarked that proving the conjecture for every odd prime $`m`$ resolves the conjecture for all $`m \ge 2`$.

---

## 2. Main Results

**Theorem 1 (Odd Prime Case).**
*Let $`F = \mathbb{F}_q`$ be a finite field ($`q = p^\ell`$, $`p`$ prime, $`\ell \ge 1`$) and let $`m \ge 3`$ be an odd prime. If $`R`$ is a ring with identity such that $`\Gamma(R) \cong \Gamma(M_m(F))`$, then $`R \cong M_m(F)`$.*

**Theorem 2 (Full Resolution of the AGHM Conjecture).**
*Let $`F = \mathbb{F}_q`$ be any finite field and let $`m \ge 2`$ be any integer. If $`R`$ is a ring with identity such that $`\Gamma(R) \cong \Gamma(M_m(F))`$, then $`R \cong M_m(F)`$.*

**Proof Architecture:**
1. **Commutative–Centralizer Dimension Bound (Lemma 2):** For every finite field $`F`$, every $`m \ge 2`$, and every commutative $`F`$-subalgebra $`U \subseteq M_m(F)`$ strictly containing $`F \cdot I_m`$, we prove $`\dim_F U + \dim_F C_{M_m(F)}(U) \le m^2`$. This yields an immediate ring-theoretic obstruction (Lemma 3): any central square-zero nilpotent $`\varepsilon \in Z(R) \cap J(R)`$ must satisfy $`\varepsilon R \subseteq Z(R)`$.
2. **Decomposition into an Indecomposable Noncommutative Factor:** For prime $`m \ge 3`$, $`\Gamma(M_m(F))`$ is disconnected with $`N_m(q) = \frac{|\mathrm{GL}_m(q)|}{m(q^m - 1)}`$ complete connected components of size $`q^m - q`$ (Lemma 1). This forces $`R \cong R_1 \times R_2`$ where $`R_1`$ is commutative of order $`p^a`$ ($`0 \le a \le \ell - 1`$) and $`R_2`$ is noncommutative and indecomposable with local center $`Z(R_2)`$ of order $`p^{\ell - a}`$.
3. **Three-Branch Elimination of $`J := J(R_2)`$ and $`R_1`$:**
   - **Branch 1 ($`J \subseteq Z(R_2)`$):** Central Jacobson radical splitting (Lemma 4(3)) forces $`R_2 \cong M_n(E)`$, and comparing $`|R_2|`$ and clique component sizes forces $`n = m`$, $`a = 0`$, $`R \cong M_m(F)`$.
   - **Branch 2 ($`J \not\subseteq Z(R_2)`$ and $`Z(R_2) \cap J = 0`$):** $`Z(R_2)`$ is a field, $`1 + J`$ acts freely on the clique-component subrings of $`R_2`$ with $`A_2 \cap J = 0`$ (whose complement has size $`\le 1`$, hence $`0`$ since $`p \mid N_m(q)`$), forcing $`v_p(|J|) \le \ell \frac{m(m-1)}{2}`$ and $`S_2 = R_2 / J \cong M_n(E)`$ simple. Lifting matrix units gives $`R_2 \cong M_n(L)`$ with $`J(L) \neq 0`$, and an explicit nilpotent matrix $`u E_{12}`$ (Lemma 6(3)) gives centralizer index $`|E|^{2n - 2} \ge q^{2m - 2}`$, contradicting $`|S_2| \le |R_2|`$.
   - **Branch 3 ($`J \not\subseteq Z(R_2)`$ and $`\mathfrak{m}_2 := Z(R_2) \cap J \neq 0`$):** Lemma 3 produces $`\varepsilon \in \mathfrak{m}_2 \setminus \{0\}`$ with $`\varepsilon J = 0`$ and $`\varepsilon R_2 \subseteq \mathfrak{m}_2`$, so $`R_2 / \mathop{\mathrm{Ann}}_{R_2}(\varepsilon)`$ is a nonzero commutative quotient of $`S_2 = R_2 / J = \prod_{i=1}^v M_{n_i}(E_i)`$, forcing at least one field factor ($`n_1 = 1`$) and $`v \ge 2`$. Taking the maximal $`s \ge 1`$ with $`J^s \not\subseteq Z(R_2)`$ and analyzing any nonzero Peirce block $`e_i J^s e_j \not\subseteq Z(R_2)`$ via bimodule commutator indices (Lemma 6) and the centralizer bound $`\prod_k |E_k|^{n_k} \le p^{\ell m - a}`$ yields a contradiction in every subcase ($`i \neq j`$; $`i = j, n_i = 1`$; $`i = j, n_i \ge 2`$).
4. **Composite Reduction (Theorem 2):** Every $`m \ge 2`$ is either even (settled by Mohammadian 2010 and Shahverdi–Shahverdi 2026), an odd prime (Theorem 1), or a composite odd integer $`m = rk`$ ($`r \ge 3`$ prime, $`k \ge 3`$ odd), which reduces to $`M_r(\mathbb{F}_{q^k})`$ via the exact Shahverdi–Shahverdi centralizer-orbit and double-centralizer method.

---

## 3. Preliminary Lemmas

Throughout, for a ring $`T`$ and $`X \subseteq T`$, $`C_T(X) = \{t \in T : tx = xt \text{ for all } x \in X\}`$ denotes the centralizer of $`X`$ in $`T`$, and $`C_T(x) := C_T(\{x\})`$. For a prime $`p`$ and nonzero integer $`k`$, $`v_p(k)`$ denotes the largest integer $`e \ge 0`$ with $`p^e \mid k`$. For a graph $`G`$ and vertex $`v \in V(G)`$, $`N_G[v]`$ denotes the closed neighborhood $`\{v\} \cup \{w \in V(G) : w \text{ adjacent to } v\}`$.

### Lemma 1 (Commuting Graph Structure of $`M_m(F)`$ for Prime $`m \ge 3`$)

*Let $`F = \mathbb{F}_q`$ ($`q = p^\ell`$) be a finite field, $`m \ge 3`$ a prime, and $`B = M_m(F)`$.*
1. *(Clique connected components.) A connected component of $`\Gamma(B)`$ is a complete graph if and only if it equals $`E \setminus F`$ for a subfield $`E \subseteq B`$ containing $`F = Z(B)`$ with $`[E : F] = m`$. In particular, every clique connected component has size $`q^m - q`$.*
2. *(Count and $`p`$-adic valuation.) The number of clique connected components of $`\Gamma(B)`$ is*
   

```math
N_m(q) = \frac{|\mathrm{GL}_m(F)|}{m(q^m - 1)} = \frac{q^{m(m-1)/2}\prod_{i=1}^{m-1}(q^i - 1)}{m}.
```

   *Moreover, $`N_m(q) \ge 8`$ (so $`\Gamma(B)`$ is disconnected) and $`v_p(N_m(q)) = \ell \frac{m(m-1)}{2} - v_p(m) \ge 2`$ (so $`p \mid N_m(q)`$).*
3. *(Maximum centralizer size.) For every $`x \in B \setminus F`$, $`\dim_F C_B(x) \le m^2 - 2m + 2`$, i.e., $`[B : C_B(x)] \ge q^{2m - 2}`$.*

**Proof.**
*(1)* Let $`E \subseteq B`$ be a subfield containing $`F`$ with $`[E : F] = m`$. For any $`x \in E \setminus F`$, since $`[E : F] = m`$ is prime, $`F[x] = E`$. Thus the minimal polynomial of $`x`$ over $`F`$ has degree $`m`$, which equals the degree of its characteristic polynomial, so $`x`$ is cyclic and $`C_B(x) = F[x] = E`$. Hence $`N_{\Gamma(B)}[x] = E \setminus F`$ for every $`x \in E \setminus F`$, showing that $`E \setminus F`$ is a connected component of $`\Gamma(B)`$ and a complete graph of size $`q^m - q`$.

Conversely, let $`K`$ be a connected component of $`\Gamma(B)`$ that is a complete graph, and pick $`x \in K`$. Then $`N_{\Gamma(B)}[y] = K`$ for every $`y \in K`$, so $`C_B(y) = K \cup F = C_B(x)`$ is commutative for every $`y \in C_B(x) \setminus F`$. Let $`g(t) \in F[t]`$ be the minimal polynomial of $`x`$.
- If $`g(t) = g_1(t) g_2(t)`$ with $`\gcd(g_1, g_2) = 1`$ and $`\deg g_1, \deg g_2 \ge 1`$, choose $`u, v \in F[t]`$ with $`u g_1 + v g_2 = 1`$ and set $`e = u(x) g_1(x) \in F[x]`$. Since $`g_1(x) \neq 0`$, $`g_2(x) \neq 0`$, and $`g_1(x) g_2(x) = 0`$, $`e`$ is a nontrivial idempotent ($`e^2 = e`$, $`e \neq 0, I_m`$), so $`e \in C_B(x) \setminus F`$. Then $`F^m = \mathop{\mathrm{im}}(e) \oplus \ker(e)`$ with dimensions $`d_1, d_2 \ge 1`$, $`d_1 + d_2 = m \ge 3`$, so $`\max(d_1, d_2) \ge 2`$, and $`C_B(e) \cong M_{d_1}(F) \times M_{d_2}(F)`$ is noncommutative, contradicting commutativity of $`C_B(e) = C_B(x)`$.
- If $`g(t) = h(t)^k`$ with $`h \in F[t]`$ irreducible and $`k \ge 2`$, set $`y = h(x)^{k-1} \in F[x]`$. Then $`y \neq 0`$ and $`y^2 = h(x)^{2k-2} = 0`$ (since $`2k - 2 \ge k`$), so $`y \in C_B(x) \setminus F`$. Let $`r = \mathop{\mathrm{rank}}(y) \ge 1`$; since $`\mathop{\mathrm{im}}(y) \subseteq \ker(y)`$, $`2r \le m`$. In a Jordan basis for $`y`$ (consisting of $`r`$ blocks of size $`2`$ and $`m - 2r`$ blocks of size $`1`$): if $`r \ge 2`$, $`C_B(y)`$ contains a copy of $`M_r(F)`$ acting diagonally across the $`r`$ blocks of size $`2`$; if $`r = 1`$, $`y`$ is conjugate to $`E_{12}`$ and since $`m \ge 3`$, $`E_{13}, E_{33} \in C_B(E_{12})`$ satisfy $`E_{13} E_{33} = E_{13} \neq 0 = E_{33} E_{13}`$. In either case $`C_B(y)`$ is noncommutative, contradiction.
- Hence $`g(t)`$ is irreducible of degree $`d`$. Since $`x \notin F`$, $`d > 1`$. Viewing $`F^m`$ as a vector space over the field $`F[x] \cong \mathbb{F}_{q^d}`$ gives $`d \mid m`$; since $`m`$ is prime, $`d = m`$. Thus $`E := F[x]`$ is a subfield of $`B`$ containing $`F`$ with $`[E : F] = m`$, and $`C_B(x) = E`$, so $`K = E \setminus F`$.

*(2)* Let $`f(t) \in F[t]`$ be an irreducible polynomial of degree $`m`$, and let $`P \in B`$ be its companion matrix; then $`E = F[P] \subseteq B`$ is a subfield containing $`F`$ with $`[E : F] = m`$. Any other such subfield $`E' \subseteq B`$ is $`F`$-isomorphic to $`E`$, so $`E' = F[P']`$ for an element $`P'`$ with the same irreducible characteristic polynomial $`f(t)`$; hence $`P'`$ has the same rational canonical form as $`P`$, so $`E'`$ is conjugate to $`E`$ in $`\mathrm{GL}_m(F)`$.

Let $`N = N_{\mathrm{GL}_m(F)}(E)`$. Conjugation by elements of $`N`$ fixes $`F = Z(B)`$ and preserves $`E`$, giving a homomorphism $`\pi : N \to \mathop{\mathrm{Gal}}(E/F)`$. Its kernel is $`C_{\mathrm{GL}_m(F)}(E) = C_B(E)^\times = E^\times`$, of order $`q^m - 1`$. Identifying $`F^m`$ with $`E`$ as an $`F`$-vector space (so $`E \subseteq \mathop{\mathrm{End}}_F(E)`$ acts by left multiplication), every $`\sigma \in \mathop{\mathrm{Gal}}(E/F)`$ is an invertible $`F`$-linear map $`T_\sigma \in \mathrm{GL}_m(F)`$ satisfying $`T_\sigma M_s T_\sigma^{-1} = M_{\sigma(s)}`$ for all $`s \in E`$, so $`\pi`$ is surjective. Hence $`|N| = m(q^m - 1)`$, giving

```math
N_m(q) = \frac{|\mathrm{GL}_m(F)|}{|N|} = \frac{q^{m(m-1)/2} \prod_{i=1}^m (q^i - 1)}{m(q^m - 1)} = \frac{q^{m(m-1)/2} \prod_{i=1}^{m-1}(q^i - 1)}{m}.
```

For $`q \ge 2`$ and prime $`m \ge 3`$, if $`m = 3`$ then $`N_3(q) \ge \frac{8 \cdot 1 \cdot 3}{3} = 8`$; if $`m \ge 5`$ then $`q^{m(m-1)/2}/m \ge 2^{10}/5 > 200`$ and $`\prod_{i=1}^{m-1}(q^i - 1) \ge 1`$, so $`N_m(q) \ge 8`$. Since $`p \nmid (q^i - 1)`$ for all $`i \ge 1`$ and $`v_p(m) \in \{0, 1\}`$, we have $`v_p(N_m(q)) = \ell \frac{m(m-1)}{2} - v_p(m) \ge 1 \cdot 3 - 1 = 2`$.

*(3)* Let $`x \in B \setminus F`$ and let $`\overline{F}`$ be an algebraic closure of $`F`$. Since $`C_B(x)`$ is the solution space of a homogeneous $`F`$-linear system, $`\dim_F C_B(x) = \dim_{\overline{F}} C_{M_m(\overline{F})}(x)`$.
- If $`x`$ has at least two distinct eigenvalues in $`\overline{F}`$, decompose $`\overline{F}^m = V_1 \oplus V_2`$ into nontrivial $`x`$-invariant subspaces with disjoint spectra ($`\dim V_i = d_i \ge 1`$, $`d_1 + d_2 = m`$). Every matrix commuting with $`x`$ preserves $`V_1`$ and $`V_2`$, so $`\dim C_{M_m(\overline{F})}(x) \le d_1^2 + d_2^2 \le 1^2 + (m-1)^2 = m^2 - 2m + 2`$.
- If $`x`$ has a single eigenvalue $`\lambda \in \overline{F}`$, then $`N := x - \lambda I_m \neq 0`$ is nilpotent with Jordan block sizes $`s_1, \dots, s_k`$ ($`\sum s_i = m`$). Since $`N \neq 0`$, at least one $`s_i \ge 2`$, so $`1 \le k \le m - 1`$. Writing $`\overline{F}^m \cong \bigoplus_{i=1}^k \overline{F}[t]/(t^{s_i})`$ as an $`\overline{F}[t]`$-module, an $`\overline{F}[t]`$-homomorphism $`\overline{F}[t]/(t^{s_i}) \to \overline{F}[t]/(t^{s_j})`$ is determined by the image of $`1`$, which must be divisible by $`t^{\max(0, s_j - s_i)}`$ modulo $`t^{s_j}`$; hence $`\dim_{\overline{F}} \mathop{\mathrm{Hom}}_{\overline{F}[t]}(\overline{F}[t]/(t^{s_i}), \overline{F}[t]/(t^{s_j})) = \min(s_i, s_j)`$. Setting $`\mu_r := |\{i : s_i \ge r\}|`$ (so $`\mu_1 = k \le m - 1`$, $`\mu_2 \ge 1`$, and $`\sum_{r \ge 1} \mu_r = m`$), we get
  

```math
\dim_{\overline{F}} C_{M_m(\overline{F})}(x) = \sum_{i,j=1}^k \min(s_i, s_j) = \sum_{r \ge 1} \mu_r^2 \le \mu_1^2 + \left(\sum_{r \ge 2} \mu_r\right)^2 = \mu_1^2 + (m - \mu_1)^2 \le (m-1)^2 + 1^2 = m^2 - 2m + 2. \qquad \square
```

---

### Lemma 2 (Commutative–Centralizer Dimension Bound)

*For every finite field $`F`$, every integer $`m \ge 2`$, and every commutative $`F`$-subalgebra $`U \subseteq M_m(F)`$ strictly containing $`F \cdot I_m`$,*

```math
\dim_F U + \dim_F C_{M_m(F)}(U) \le m^2.
```

**Proof.**
We proceed by strong induction on $`m \ge 2`$, simultaneously over all finite fields $`F`$. Note also that for any $`d \ge 1`$ and $`U = F \cdot I_d \subseteq M_d(F)`$, $`\dim_F U + \dim_F C_{M_d(F)}(U) = 1 + d^2`$; hence the inductive hypothesis implies that for every $`1 \le d < m`$, every finite field $`K`$, and every commutative $`K`$-subalgebra $`U' \subseteq M_d(K)`$ (including $`U' = K \cdot I_d`$), $`\dim_K U' + \dim_K C_{M_d(K)}(U') \le d^2 + 1`$.

*Base case $`m = 2`$:* Pick $`x \in U \setminus F \cdot I_2`$. Its minimal polynomial has degree $`2`$, so $`x`$ is cyclic and $`C_{M_2(F)}(x) = F[x]`$ has dimension $`2`$. Since $`F[x] \subseteq U \subseteq C_{M_2(F)}(U) \subseteq C_{M_2(F)}(x) = F[x]`$, we obtain $`\dim_F U + \dim_F C_{M_2(F)}(U) = 2 + 2 = 4 = 2^2`$.

*Inductive step ($`m \ge 3`$):* Identify $`M_m(F)`$ with $`\mathop{\mathrm{End}}_F(V)`$ where $`V = F^m`$. Since $`U`$ is a finite-dimensional commutative $`F`$-algebra, it is Artinian, so it is a direct product of local commutative $`F`$-algebras. We consider three exhaustive cases.

**Case 1: $`U`$ is not local.**
Then $`U = U_1 \times U_2`$ with nontrivial orthogonal idempotents $`e_1 + e_2 = I_m`$ in $`U`$. Setting $`V_i = e_i V`$ gives $`V = V_1 \oplus V_2`$. Since $`U`$ acts faithfully on $`V`$, $`d_i := \dim_F V_i \ge 1`$ ($`i = 1, 2`$), $`d_1 + d_2 = m`$, and $`U_i`$ embeds faithfully in $`\mathop{\mathrm{End}}_F(V_i)`$. Every $`X \in C_{\mathop{\mathrm{End}}_F(V)}(U)`$ commutes with $`e_1, e_2`$, hence preserves $`V_1`$ and $`V_2`$, giving $`C_{\mathop{\mathrm{End}}_F(V)}(U) = C_{\mathop{\mathrm{End}}_F(V_1)}(U_1) \times C_{\mathop{\mathrm{End}}_F(V_2)}(U_2)`$. By the inductive bound on $`d_1, d_2 < m`$,

```math
\dim_F U + \dim_F C_{\mathop{\mathrm{End}}_F(V)}(U) \le (d_1^2 + 1) + (d_2^2 + 1) = m^2 - 2(d_1 d_2 - 1) \le m^2 - 2 < m^2,
```

since $`d_1, d_2 \ge 1`$ and $`d_1 + d_2 = m \ge 3`$ imply $`d_1 d_2 \ge m - 1 \ge 2`$.

**Case 2: $`U`$ is local with maximal ideal $`\mathfrak{m}`$ and residue field $`K = U / \mathfrak{m}`$ satisfying $`e := [K : F] \ge 2`$.**
We first lift $`K`$ to a subfield of $`U`$. Let $`|F| = q = p^\ell`$, so $`|K| = q^e`$. Since $`\mathfrak{m}`$ is nilpotent and finite of $`p`$-power order $`p^N`$, $`1 + \mathfrak{m}`$ is a subgroup of $`U^\times`$ of order $`p^N`$, which is coprime to $`q^e - 1`$. Pick $`u \in U^\times`$ mapping to a generator of $`K^\times`$, and set $`\alpha := u^{p^N}`$. Since $`u^{q^e - 1} \in 1 + \mathfrak{m}`$, Lagrange's theorem gives $`\alpha^{q^e - 1} = 1`$. Since $`\gcd(p^N, q^e - 1) = 1`$, $`\bar{\alpha} = \bar{u}^{p^N}`$ still generates $`K^\times`$. Let $`g(t) \in F[t]`$ be the minimal polynomial of $`\bar{\alpha}`$ over $`F`$ (of degree $`e`$), and write $`t^{q^e - 1} - 1 = g(t) h(t)`$ in $`F[t]`$. Because the derivative of $`t^{q^e - 1} - 1`$ is $`-t^{q^e - 2}`$, which is coprime to $`t^{q^e - 1} - 1`$ in $`F[t]`$ (equivalently, $`t^{q^e - 1} - 1`$ divides $`t^{q^e} - t`$, whose derivative is $`-1`$), $`t^{q^e - 1} - 1`$ has no repeated roots, so $`\gcd(g, h) = 1`$ in $`F[t]`$; hence $`h(\bar{\alpha}) \neq 0`$ in $`K`$, which means $`h(\alpha) \in U \setminus \mathfrak{m} = U^\times`$ is invertible in $`U`$. Multiplying $`g(\alpha) h(\alpha) = \alpha^{q^e - 1} - 1 = 0`$ by $`h(\alpha)^{-1}`$ gives $`g(\alpha) = 0`$. Therefore $`K' := F[\alpha] \cong F[t]/(g(t)) \cong K`$ is a subfield of $`U`$ containing $`F \cdot I_m`$.

Now $`V`$ is a $`K'`$-vector space of dimension $`d := m / e`$ (so $`e \mid m`$ and $`1 \le d < m`$). Since $`K' \subseteq U`$, we have $`U \subseteq C_{\mathop{\mathrm{End}}_F(V)}(U) \subseteq C_{\mathop{\mathrm{End}}_F(V)}(K') = \mathop{\mathrm{End}}_{K'}(V) \cong M_d(K')`$, and $`C_{\mathop{\mathrm{End}}_F(V)}(U) = C_{\mathop{\mathrm{End}}_{K'}(V)}(U)`$. Applying the inductive bound over the finite field $`K'`$ (with $`d < m`$) gives $`\dim_{K'} U + \dim_{K'} C_{\mathop{\mathrm{End}}_{K'}(V)}(U) \le d^2 + 1`$. Multiplying by $`e = [K' : F]`$,

```math
\dim_F U + \dim_F C_{\mathop{\mathrm{End}}_F(V)}(U) \le e(d^2 + 1) = \frac{m^2}{e} + e.
```

Since $`e \mid m`$ and $`e \ge 2`$: if $`e = m`$ then $`\frac{m^2}{e} + e = 2m < m^2`$ (as $`m \ge 3`$); if $`2 \le e \le m/2`$ (so $`m \ge 4`$) then $`\frac{m^2}{e} + e \le \frac{m^2}{2} + \frac{m}{2} < m^2`$.

**Case 3: $`U`$ is local with $`U / \mathfrak{m} = F`$, so $`U = F \cdot I_m \oplus \mathfrak{m}`$ with $`\mathfrak{m} \neq 0`$ nilpotent.**
Let $`W_0 := \ker(\mathfrak{m}) = \bigcap_{A \in \mathfrak{m}} \ker(A)`$. Since $`\mathfrak{m}`$ is nilpotent and nonzero, picking the maximal $`k \ge 1`$ with $`\mathfrak{m}^k V \neq 0`$ yields $`0 \neq \mathfrak{m}^k V \subseteq W_0`$, while $`\mathfrak{m} \neq 0`$ gives $`W_0 \neq V`$. Thus $`a := \dim_F W_0`$ satisfies $`1 \le a \le m - 1`$, and $`r := m - a \ge 1`$.

Every $`X \in C_{\mathop{\mathrm{End}}_F(V)}(U)`$ preserves $`W_0`$ (for $`v \in W_0`$ and $`A \in \mathfrak{m}`$, $`AXv = XAv = 0`$). In a basis of $`V`$ adapted to $`0 \subset W_0 \subset V`$ (blocks of sizes $`a, r`$), every $`A \in \mathfrak{m}`$ and $`X \in C_{\mathop{\mathrm{End}}_F(V)}(U)`$ have block forms

```math
A = \begin{pmatrix} 0 & A_{12} \\ 0 & A_{22} \end{pmatrix}, \qquad X = \begin{pmatrix} X_{11} & X_{12} \\ 0 & X_{22} \end{pmatrix}.
```

Let $`\bar{\mathfrak{m}} := \{A_{22} : A \in \mathfrak{m}\} \subseteq M_r(F)`$ and $`\mathfrak{m}_0 := \{A \in \mathfrak{m} : A_{22} = 0\}`$. Then $`\dim_F \mathfrak{m} = \dim_F \mathfrak{m}_0 + \dim_F \bar{\mathfrak{m}}`$, and $`\dim_F \mathfrak{m}_0 \le ar`$.

- *Subcase 3a: $`\bar{\mathfrak{m}} \neq 0`$.* Then $`\bar{\mathfrak{m}}`$ is a nonzero commutative nilpotent subalgebra of $`M_r(F)`$, so $`2 \le r < m`$ and $`\bar{U} := F \cdot I_r \oplus \bar{\mathfrak{m}} \supsetneq F \cdot I_r`$. By the inductive hypothesis for $`r < m`$, $`\dim_F \bar{U} + \dim_F C_{M_r(F)}(\bar{U}) \le r^2`$, hence $`\dim_F \bar{\mathfrak{m}} + \dim_F C_{M_r(F)}(\bar{\mathfrak{m}}) \le r^2 - 1`$. The projection $`\pi_{22} : C_{\mathop{\mathrm{End}}_F(V)}(U) \to M_r(F)`$, $`X \mapsto X_{22}`$, maps into $`C_{M_r(F)}(\bar{\mathfrak{m}})`$, and $`\ker(\pi_{22})`$ consists of matrices $`\begin{pmatrix} X_{11} & X_{12} \\ 0 & 0 \end{pmatrix}`$, so $`\dim_F \ker(\pi_{22}) \le a^2 + ar`$. Therefore
  

```math
\dim_F U + \dim_F C_{\mathop{\mathrm{End}}_F(V)}(U) = 1 + \dim_F \mathfrak{m}_0 + \dim_F \bar{\mathfrak{m}} + \dim_F \mathop{\mathrm{im}}(\pi_{22}) + \dim_F \ker(\pi_{22})
```

  

```math
\le 1 + ar + (r^2 - 1) + (a^2 + ar) = (a + r)^2 = m^2.
```

- *Subcase 3b: $`\bar{\mathfrak{m}} = 0`$ (i.e., $`\mathfrak{m}^2 = 0`$).* Let $`W_1 := \sum_{A \in \mathfrak{m}} \mathop{\mathrm{im}}(A) \subseteq W_0`$. Since $`\mathfrak{m} \neq 0`$, $`s := \dim_F W_1 \ge 1`$; set $`t := a - s \ge 0`$, so $`s + t + r = m`$. Every $`X \in C_{\mathop{\mathrm{End}}_F(V)}(U)`$ preserves both $`W_1`$ and $`W_0`$. In a basis adapted to $`0 \subset W_1 \subseteq W_0 \subset V`$ (blocks of sizes $`s, t, r`$), each $`A \in \mathfrak{m}`$ has only its $`(1,3)`$-block $`M_A \in M_{s \times r}(F)`$ nonzero (so $`\dim_F \mathfrak{m} \le sr`$), and each $`X \in C_{\mathop{\mathrm{End}}_F(V)}(U)`$ is block upper triangular with blocks $`X_{11}, X_{12}, X_{13}, X_{22}, X_{23}, X_{33}`$ satisfying $`X_{11} M_A = M_A X_{33}`$ for all $`A \in \mathfrak{m}`$.

  Let $`P := \{(X_{11}, X_{33}) \in M_s(F) \times M_r(F) : X_{11} M_A = M_A X_{33} \text{ for all } A \in \mathfrak{m}\}`$.
  If $`(0, X_{33}) \in P`$, then $`M_A X_{33} = 0`$ for all $`A \in \mathfrak{m}`$; since $`W_0 = \ker(\mathfrak{m})`$, $`\bigcap_{A \in \mathfrak{m}} \ker(M_A) = 0`$, forcing $`X_{33} = 0`$.
  If $`(X_{11}, 0) \in P`$, then $`X_{11} M_A = 0`$ for all $`A \in \mathfrak{m}`$; since $`W_1 = \sum_{A \in \mathfrak{m}} \mathop{\mathrm{im}}(A)`$, $`\sum_{A \in \mathfrak{m}} \mathop{\mathrm{im}}(M_A) = F^s`$, forcing $`X_{11} = 0`$.
  Thus both projections $`P \to M_s(F)`$ and $`P \to M_r(F)`$ are injective, so $`\dim_F P \le \min(s^2, r^2)`$. Counting the remaining blocks $`(X_{12}, X_{13}, X_{22}, X_{23})`$ gives
  

```math
\dim_F U + \dim_F C_{\mathop{\mathrm{End}}_F(V)}(U) \le 1 + sr + \min(s^2, r^2) + st + sr + t^2 + tr
```

  

```math
= (s + t + r)^2 - \bigl(\max(s^2, r^2) + (s + r)t - 1\bigr) \le m^2,
```

  since $`s, r \ge 1`$ and $`t \ge 0`$ imply $`\max(s^2, r^2) + (s + r)t - 1 \ge 0`$. $`\square`$

---

### Lemma 3 (Annihilation of Central Square-Zero Nilpotents)

*Let $`F = \mathbb{F}_q`$ be a finite field, $`m \ge 2`$, and $`R`$ a ring with identity such that $`\Gamma(R) \cong \Gamma(M_m(F))`$. If $`\varepsilon \in Z(R) \cap J(R)`$ satisfies $`\varepsilon^2 = 0`$, then $`\varepsilon R \subseteq Z(R)`$.*

**Proof.**
By Abdollahi (2008), $`|R| = |M_m(F)| = q^{m^2}`$, and since $`|R \setminus Z(R)| = |M_m(F) \setminus F|`$, $`|Z(R)| = q`$. Suppose for contradiction that $`\varepsilon R \not\subseteq Z(R)`$. Consider the additive subgroup $`U := Z(R) + \varepsilon R \subseteq R`$. Since $`\varepsilon \in Z(R)`$ and $`\varepsilon^2 = 0`$, for any $`z_1, z_2 \in Z(R)`$ and $`r_1, r_2 \in R`$,

```math
(z_1 + \varepsilon r_1)(z_2 + \varepsilon r_2) = z_1 z_2 + \varepsilon(z_1 r_2 + z_2 r_1) = (z_2 + \varepsilon r_2)(z_1 + \varepsilon r_1),
```

so $`U`$ is a commutative subring of $`R`$ strictly containing $`Z(R)`$. Thus $`K := U \setminus Z(R)`$ is a nonempty clique in $`\Gamma(R)`$.

Let $`I := \mathop{\mathrm{Ann}}_R(\varepsilon) = \{x \in R : \varepsilon x = 0\}`$. For every $`x \in I`$ and $`z + \varepsilon r \in U`$, we have $`x(z + \varepsilon r) = xz + (\varepsilon x)r = zx = zx + r(\varepsilon x) = (z + \varepsilon r)x`$, so $`I \subseteq C_R(U) = C_R(K)`$. Since $`\varepsilon \in J(R)`$, $`\varepsilon R \subseteq J(R)`$ does not contain $`1_R`$, so $`\varepsilon R \cap Z(R)`$ is a proper subgroup of $`Z(R)`$, whence $`|Z(R)| / |\varepsilon R \cap Z(R)| \ge 2`$. By the first and second isomorphism theorems for additive groups,

```math
|U| \cdot |C_R(K)| \ge |U| \cdot |I| = \frac{|Z(R)| \cdot |\varepsilon R|}{|\varepsilon R \cap Z(R)|} \cdot \frac{|R|}{|\varepsilon R|} = \frac{|Z(R)|}{|\varepsilon R \cap Z(R)|} \cdot |R| \ge 2 |R| = 2 q^{m^2}.
```

Now let $`\phi : \Gamma(R) \to \Gamma(B)`$ ($`B := M_m(F)`$) be a graph isomorphism, and set $`K' := \phi(K)`$. Then $`K'`$ is a nonempty clique in $`\Gamma(B)`$ of size $`|K| = |U| - q`$, and

```math
\phi(C_R(K) \setminus Z(R)) = \phi\left(\bigcap_{y \in K} N_{\Gamma(R)}[y]\right) = \bigcap_{y' \in K'} N_{\Gamma(B)}[y'] = C_B(K') \setminus F,
```

so $`|C_B(K')| = |C_R(K)|`$. Let $`U_B := F[K'] \subseteq B`$ be the commutative $`F`$-subalgebra generated by $`K'`$. Then $`U_B \supsetneq F \cdot I_m`$, $`|U_B| \ge |K' \cup F| = |K| + q = |U|`$, and $`C_B(U_B) = C_B(K')`$. By Lemma 2,

```math
|U| \cdot |C_R(K)| \le |U_B| \cdot |C_B(U_B)| = q^{\dim_F U_B + \dim_F C_B(U_B)} \le q^{m^2},
```

contradicting $`|U| \cdot |C_R(K)| \ge 2 q^{m^2}`$. $`\square`$

---

### Lemma 4 (Lifting Idempotents and Matrix Units; Central Radical Splitting)

*Let $`T`$ be a finite ring with identity and Jacobson radical $`J = J(T)`$.*
1. *(Orthogonal idempotent lifting.) Any finite set of pairwise orthogonal idempotents $`\bar{e}_1, \dots, \bar{e}_k \in T / J`$ summing to $`\bar{1}`$ lifts to pairwise orthogonal idempotents $`e_1, \dots, e_k \in T`$ summing to $`1`$.*
2. *(Matrix unit lifting.) If $`T / J \cong M_n(E)`$ for a finite field $`E`$ and $`n \ge 1`$, then $`T \cong M_n(L)`$ for a finite local ring $`L`$ with $`L / J(L) \cong E`$ and $`J(T) \cong M_n(J(L))`$.*
3. *(Central radical splitting.) If $`J \subseteq Z(T)`$, then $`T \cong C \times M_{n_1}(F_1) \times \dots \times M_{n_k}(F_k)`$ where $`C`$ is a finite commutative ring (possibly zero), $`k \ge 0`$, each $`n_i \ge 2`$, and each $`F_i`$ is a finite field.*

**Proof.**
Since $`T`$ is finite, $`J`$ is nilpotent ($`J^N = 0`$ for some $`N \ge 1`$).

*(1)* For a single idempotent $`\bar{e} \in T/J`$, pick a lift $`a \in T`$ and set $`x := a^2 - a \in J`$. Note $`ax = xa`$. Setting $`f(a) := 3a^2 - 2a^3 \in \mathbb{Z}[a]`$, the exact polynomial identities in $`\mathbb{Z}[a]`$ give

```math
f(a) - a = (1 - 2a)(a^2 - a) \in J, \qquad f(a)^2 - f(a) = (a^2 - a)^2\bigl(4(a^2 - a) - 3\bigr) \in J^2.
```

Iterating $`a \mapsto f(a)`$ produces an idempotent $`e \in \mathbb{Z}[a]`$ lifting $`\bar{e}`$ after $`\lceil \log_2 N \rceil`$ steps. For $`k`$ orthogonal idempotents $`\bar{e}_1, \dots, \bar{e}_k`$ summing to $`\bar{1}`$, induct on $`k`$: lift $`\bar{e}_1`$ to an idempotent $`e_1 \in T`$, then in $`T' := (1 - e_1) T (1 - e_1)`$ (with identity $`1 - e_1`$ and nilpotent ideal $`J' := (1 - e_1) J (1 - e_1)`$), $`T'/J' \cong (1 - \bar{e}_1)(T/J)(1 - \bar{e}_1)`$ contains the $`k - 1`$ orthogonal idempotents $`\bar{e}_2, \dots, \bar{e}_k`$ summing to $`1 - \bar{e}_1`$; lifting them inside $`T'`$ gives $`e_2, \dots, e_k`$ orthogonal to $`e_1`$ and summing to $`1 - e_1`$.

*(2)* Lift the diagonal matrix units $`\bar{e}_{11}, \dots, \bar{e}_{nn} \in M_n(E) = T/J`$ to pairwise orthogonal idempotents $`e_{11}, \dots, e_{nn} \in T`$ summing to $`1`$. For each $`i \in \{2, \dots, n\}`$, pick $`u_i \in e_{11} T e_{ii}`$ lifting $`\bar{e}_{1i}`$ and $`v_i \in e_{ii} T e_{11}`$ lifting $`\bar{e}_{i1}`$. Then $`u_i v_i \in e_{11} + e_{11} J e_{11}`$ is invertible in the ring $`e_{11} T e_{11}`$ (as $`e_{11} J e_{11}`$ is nilpotent); let $`w_i \in e_{11} T e_{11}`$ be its inverse, and set $`e_{1i} := w_i u_i \in e_{11} T e_{ii}`$ and $`e_{i1} := v_i \in e_{ii} T e_{11}`$. Then $`e_{1i} e_{i1} = e_{11}`$, and $`(e_{i1} e_{1i})^2 = e_{i1} e_{11} e_{1i} = e_{i1} e_{1i}`$, so $`e_{ii} - e_{i1} e_{1i}`$ is an idempotent in the nilpotent ideal $`e_{ii} J e_{ii}`$, forcing $`e_{i1} e_{1i} = e_{ii}`$. Setting $`e_{ij} := e_{i1} e_{1j}`$ for all $`1 \le i, j \le n`$ gives a complete set of $`n \times n`$ matrix units in $`T`$. Hence $`T \cong M_n(L)`$ where $`L := C_T(\{e_{ij}\}) \cong e_{11} T e_{11}`$. Since $`J(T) = M_n(J(L))`$ and $`L / J(L) \cong e_{11} T e_{11} / e_{11} J e_{11} \cong E`$, $`L`$ is a finite local ring.

*(3)* By the Artin–Wedderburn theorem and Wedderburn's little theorem, $`T / J \cong \prod_{j=1}^r M_{m_j}(K_j)`$ for finite fields $`K_j`$. Lift the central orthogonal idempotents of $`T/J`$ to pairwise orthogonal idempotents $`e_1, \dots, e_r \in T`$ summing to $`1`$. For each $`j`$ and each $`x \in T`$, $`e_j x - x e_j \in J \subseteq Z(T)`$. Multiplying on the left by $`e_j`$ and on the right by $`1 - e_j`$ gives

```math
e_j x (1 - e_j) = e_j (e_j x - x e_j)(1 - e_j) = (e_j x - x e_j) e_j (1 - e_j) = 0,
```

and similarly $`(1 - e_j) x e_j = 0`$, so $`e_j x = e_j x e_j = x e_j`$. Thus every $`e_j \in Z(T)`$, so $`T \cong \prod_{j=1}^r T_j`$ where $`T_j = e_j T e_j`$, $`J(T_j) = e_j J \subseteq Z(T_j)`$, and $`T_j / J(T_j) \cong M_{m_j}(K_j)`$. By (2), $`T_j \cong M_{m_j}(L_j)`$ where $`L_j`$ is local with $`L_j / J(L_j) \cong K_j`$ and $`J(T_j) = M_{m_j}(J(L_j))`$.
- If $`m_j \ge 2`$ and $`a \in J(L_j)`$ is nonzero, then $`a E_{12} \in J(T_j)`$ does not commute with $`E_{11}`$, contradicting $`J(T_j) \subseteq Z(T_j)`$. Hence $`J(L_j) = 0`$ and $`T_j \cong M_{m_j}(K_j)`$.
- If $`m_j = 1`$, then $`T_j = L_j`$ has $`L_j / J(L_j) \cong K_j`$ and $`J(L_j) \subseteq Z(L_j)`$. Pick $`\alpha \in L_j`$ lifting a generator of $`K_j^\times`$; then every element of $`L_j`$ has the form $`z`$ or $`\alpha^t + z`$ ($`t \ge 0`$, $`z \in J(L_j)`$), so all elements of $`L_j`$ commute.
Grouping all $`m_j = 1`$ factors into $`C`$ gives the result. $`\square`$

---

### Lemma 5 (Centralizer Orders in $`M_n(E)`$)

*Let $`E`$ be a finite field, $`n \ge 1`$, and $`X \in M_n(E)`$.*
1. $`|C_{M_n(E)}(X)| \ge |E|^n`$.
2. *If $`C_{M_n(E)}(X)`$ is commutative, then $`|C_{M_n(E)}(X)| = |E|^n`$.*

**Proof.**
By the Frobenius rational canonical form, $`E^n \cong \bigoplus_{i=1}^k E[t]/(f_i(t))`$ as an $`E[t]`$-module (with $`t`$ acting as $`X`$), where $`f_1, \dots, f_k \in E[t]`$ are non-constant monic polynomials with $`f_1 \mid f_2 \mid \dots \mid f_k`$ and $`\sum_{i=1}^k \deg f_i = n`$. Every $`E[t]`$-homomorphism $`E[t]/(f_i) \to E[t]/(f_j)`$ is uniquely determined by the image of $`1`$, which may be any element of $`E[t]/(f_j)`$ divisible by $`f_j / \gcd(f_i, f_j)`$; hence $`\dim_E \mathop{\mathrm{Hom}}_{E[t]}(E[t]/(f_i), E[t]/(f_j)) = \deg \gcd(f_i, f_j) = \min(\deg f_i, \deg f_j)`$. Therefore

```math
\dim_E C_{M_n(E)}(X) = \dim_E \mathop{\mathrm{End}}_{E[t]}(E^n) = \sum_{i,j=1}^k \min(\deg f_i, \deg f_j) \ge \sum_{i=1}^k \deg f_i = n,
```

proving (1). If $`k \ge 2`$, write $`f_2 = f_1 g`$ ($`\deg g < \deg f_2`$), let $`\alpha \in \mathop{\mathrm{End}}_{E[t]}(E^n)`$ be the projection onto $`E[t]/(f_1)`$, and let $`\beta \in \mathop{\mathrm{End}}_{E[t]}(E^n)`$ map $`1 \in E[t]/(f_1)`$ to $`g \in E[t]/(f_2)`$ and annihilate all other summands (well-defined since $`f_1 g = f_2`$). Then $`\alpha \beta = 0`$ whereas $`\beta \alpha = \beta \neq 0`$, so $`C_{M_n(E)}(X)`$ is noncommutative. Hence commutativity of $`C_{M_n(E)}(X)`$ forces $`k = 1`$, $`\deg f_1 = n`$, and $`\dim_E C_{M_n(E)}(X) = n`$, proving (2). $`\square`$

---

### Lemma 6 (Bimodule Decomposition and Commutator Indices)

*Let $`p`$ be a prime and let $`E, E_1, E_2`$ be finite fields of characteristic $`p`$.*
1. *Every unital $`(E, E)`$-bimodule $`W`$ decomposes as $`W = \bigoplus_{\sigma \in \mathop{\mathrm{Gal}}(E/\mathbb{F}_p)} W^{(\sigma)}`$, where $`a w = w \sigma(a)`$ for all $`a \in E`$ and $`w \in W^{(\sigma)}`$.*
2. *Let $`n_1, n_2 \ge 1`$ and let $`M`$ be a nonzero unital $`(M_{n_1}(E_1), M_{n_2}(E_2))`$-bimodule. There exists $`x \in M \setminus \{0\}`$ such that the subgroup $`H := \{(A, B) \in M_{n_1}(E_1) \times M_{n_2}(E_2) : Ax = xB\}`$ has index*
   

```math
[M_{n_1}(E_1) \times M_{n_2}(E_2) : H] \le \frac{|E_1|^{n_1} |E_2|^{n_2}}{p}.
```

3. *Let $`L`$ be a finite local ring with $`L / J(L) \cong E`$, let $`n \ge 2`$, and let $`U`$ be a nonzero two-sided ideal of $`L`$ with $`J(L) U = U J(L) = 0`$. Then there exists $`x \in M_n(U) \setminus Z(M_n(L))`$ such that*
   

```math
[M_n(L) : C_{M_n(L)}(x)] = |E|^{2n - 2}.
```

**Proof.**
*(1)* Write $`E = \mathbb{F}_p(\alpha) \cong \mathbb{F}_p[t]/(f(t))`$ where $`f`$ is irreducible over $`\mathbb{F}_p`$. Over $`E`$, $`f(t)`$ splits into distinct linear factors $`f(t) = \prod_{\sigma \in \mathop{\mathrm{Gal}}(E/\mathbb{F}_p)} (t - \sigma(\alpha))`$. By the Chinese Remainder Theorem,

```math
E \otimes_{\mathbb{F}_p} E \cong E[t]/(f(t)) \cong \prod_{\sigma \in \mathop{\mathrm{Gal}}(E/\mathbb{F}_p)} E[t]/(t - \sigma(\alpha)).
```

Viewing $`W`$ as a unital module over $`E \otimes_{\mathbb{F}_p} E^{\text{op}} = E \otimes_{\mathbb{F}_p} E`$ (where $`(a \otimes b) \cdot w = a w b`$), the central orthogonal idempotents of the product decompose $`W = \bigoplus_{\sigma} W^{(\sigma)}`$. On $`W^{(\sigma)}`$, $`t \otimes 1`$ equals $`1 \otimes \sigma(\alpha)`$, i.e., $`\alpha w = w \sigma(\alpha)`$, which implies $`g(\alpha) w = w g(\sigma(\alpha)) = w \sigma(g(\alpha))`$ for all $`g \in \mathbb{F}_p[t]`$, hence $`a w = w \sigma(a)`$ for all $`a \in E`$.

*(2)* Let $`\{E_{pq}^{(1)}\}`$ and $`\{E_{rs}^{(2)}\}`$ be the standard matrix units of $`M_{n_1}(E_1)`$ and $`M_{n_2}(E_2)`$. Since $`\sum_p E_{pp}^{(1)} = 1`$, $`\sum_r E_{rr}^{(2)} = 1`$, and $`M \neq 0`$, there exist $`p, r`$ with $`E_{pp}^{(1)} M E_{rr}^{(2)} \neq 0`$; multiplying on the left by $`E_{1p}^{(1)}`$ and on the right by $`E_{r1}^{(2)}`$ gives $`M_{11} := E_{11}^{(1)} M E_{11}^{(2)} \neq 0`$. Note that $`M_{11}`$ is a nonzero unital $`(E_1, E_2)`$-bimodule via $`a \mapsto a E_{11}^{(1)}`$ and $`b \mapsto b E_{11}^{(2)}`$. Writing $`E_1 = \mathbb{F}_p[t]/(f(t))`$ with $`f`$ irreducible over $`\mathbb{F}_p`$, $`f`$ is separable and factors over $`E_2`$ into distinct monic irreducibles $`f = f_1 \cdots f_g`$, so $`E_1 \otimes_{\mathbb{F}_p} E_2 \cong \prod_{r=1}^g L_r`$ where each $`L_r := E_2[t]/(f_r(t))`$ is a finite field. Hence $`M_{11}`$ contains an irreducible $`(E_1, E_2)`$-sub-bimodule isomorphic to some $`L := L_r`$, on which $`E_1`$ acts on the left by a field embedding $`\iota_1 : E_1 \hookrightarrow L`$ and $`E_2`$ acts on the right by a field embedding $`\iota_2 : E_2 \hookrightarrow L`$.

Let $`x \in L \subseteq M_{11} \subseteq M`$ correspond to $`1_L \neq 0`$. For $`A = (a_{pq}) \in M_{n_1}(E_1)`$ and $`B = (b_{rs}) \in M_{n_2}(E_2)`$, since $`x = E_{11}^{(1)} x E_{11}^{(2)}`$,

```math
Ax - xB = \bigl((a_{11} E_{11}^{(1)}) x - x (b_{11} E_{11}^{(2)})\bigr) + \sum_{p=2}^{n_1} E_{p1}^{(1)} \bigl((a_{p1} E_{11}^{(1)}) x\bigr) - \sum_{q=2}^{n_2} \bigl(x (b_{1q} E_{11}^{(2)})\bigr) E_{1q}^{(2)}.
```

The terms lie in distinct Peirce summands $`E_{pp}^{(1)} M E_{qq}^{(2)}`$ of $`M`$. Since $`\iota_1, \iota_2`$ are injective, $`Ax = xB`$ holds if and only if $`a_{p1} = 0`$ for all $`p \ge 2`$ ($`n_1 - 1`$ coordinates in $`E_1`$), $`b_{1q} = 0`$ for all $`q \ge 2`$ ($`n_2 - 1`$ coordinates in $`E_2`$), and $`\iota_1(a_{11}) = \iota_2(b_{11})`$ in $`L`$. The additive map $`\tau : E_1 \times E_2 \to L`$, $`(a, b) \mapsto \iota_1(a) - \iota_2(b)`$, vanishes on $`\{(c, c) : c \in \mathbb{F}_p\}`$ (since $`\iota_1(1) = 1_L = \iota_2(1)`$), so $`|\ker \tau| \ge p`$ and $`|\mathop{\mathrm{im}} \tau| \le \frac{|E_1| |E_2|}{p}`$. Because these coordinates are independent in $`M_{n_1}(E_1) \times M_{n_2}(E_2)`$,

```math
[M_{n_1}(E_1) \times M_{n_2}(E_2) : H] = |E_1|^{n_1 - 1} |E_2|^{n_2 - 1} |\mathop{\mathrm{im}} \tau| \le \frac{|E_1|^{n_1} |E_2|^{n_2}}{p}.
```

*(3)* Since $`L / J(L) \cong E`$ has characteristic $`p`$, $`p \cdot 1_L \in J(L)`$, so $`p U \subseteq J(L) U = 0`$; hence $`U`$ is a nonzero unital $`(E, E)`$-bimodule. By (1), pick a nonzero $`u \in U^{(\sigma)}`$ for some $`\sigma \in \mathop{\mathrm{Gal}}(E / \mathbb{F}_p)`$, so $`a u = u \sigma(\bar{a})`$ for all $`a \in L`$ (well-defined since $`u J(L) = 0`$). Note that for any $`a \in L`$, $`au = 0 \iff a \in J(L)`$ (if $`a \notin J(L)`$, then $`a \in L^\times`$ since $`L`$ is local, so $`au = 0 \implies u = 0`$), and similarly $`ua = 0 \iff a \in J(L)`$.

Set $`x := u E_{12} \in M_n(U)`$. Since $`n \ge 2`$ and $`u \neq 0`$, $`E_{11} x = x \neq 0 = x E_{11}`$, so $`x \notin Z(M_n(L))`$. For $`X = (x_{rs}) \in M_n(L)`$, the $`(r, s)`$-entry of $`Xx - xX`$ is $`\delta_{s, 2} x_{r1} u - \delta_{r, 1} u x_{2s}`$. Thus $`X \in C_{M_n(L)}(x)`$ if and only if:
- $`x_{r1} \in J(L)`$ for $`r = 2, \dots, n`$ ($`n - 1`$ entries),
- $`x_{2s} \in J(L)`$ for $`s = 1, 3, \dots, n`$ ($`n - 1`$ entries, overlapping with the previous list only at $`(2, 1)`$, giving $`2n - 3`$ independent off-diagonal entries modulo $`J(L)`$), and
- $`x_{11} u = u x_{22}`$, i.e., $`\sigma(\bar{x}_{11}) = \bar{x}_{22}`$ ($`1`$ linear constraint on $`(\bar{x}_{11}, \bar{x}_{22}) \in E^2`$, disjoint from the $`2n - 3`$ entries above).

All other entries of $`\bar{X} \in M_n(E)`$ and all of $`M_n(J(L))`$ are unconstrained. Hence $`[M_n(L) : C_{M_n(L)}(x)] = |E|^{2n - 3} \cdot |E| = |E|^{2n - 2}`$. $`\square`$

---

## 4. Proof of Theorem 1 (Odd Prime $`m \ge 3`$)

Let $`F = \mathbb{F}_q`$ ($`q = p^\ell`$), $`m \ge 3`$ an odd prime, $`B = M_m(F)`$, and let $`R`$ be a ring with identity such that $`\phi : \Gamma(B) \to \Gamma(R)`$ is a graph isomorphism. By Abdollahi (2008) and equality of vertex counts,

```math
|R| = q^{m^2} = p^{\ell m^2}, \qquad |Z(R)| = q = p^\ell.
```

### Step 1: Reduction to an Indecomposable Noncommutative Factor

Since $`R`$ is finite, $`R \cong \prod_{j=1}^k T_j`$ where each $`T_j`$ is a nonzero indecomposable ring with identity. We observe that if $`A`$ and $`A'`$ are any two noncommutative rings, then $`\Gamma(A \times A')`$ is connected: fixing $`a_0 \in A \setminus Z(A)`$ and $`b_0 \in A' \setminus Z(A')`$, any vertex $`(a, b)`$ with $`a \notin Z(A)`$ is equal or adjacent to $`(a, 0)`$, which is adjacent to $`(0, b_0)`$, while any vertex $`(a, b)`$ with $`b \notin Z(A')`$ is equal or adjacent to $`(0, b)`$, which is adjacent to $`(a_0, 0)`$, which is adjacent to $`(0, b_0)`$.

By Lemma 1(2), $`\Gamma(R) \cong \Gamma(B)`$ is disconnected; hence at most one $`T_j`$ is noncommutative, and since $`R`$ is noncommutative, **exactly one** $`T_j`$ is noncommutative. Grouping all commutative factors into $`R_1`$ (possibly the zero ring of order $`1`$) and letting $`R_2`$ be the unique noncommutative indecomposable factor, we write

```math
R \cong R_1 \times R_2,
```

with the following exact parameters:
- $`R_1`$ is commutative of order $`c := |R_1| = p^a`$ with $`0 \le a \le \ell - 1`$ (since $`|Z(R)| = |R_1| \cdot |Z(R_2)| = p^\ell`$ and $`|Z(R_2)| \ge 2`$ as $`1_{R_2} \neq 0_{R_2}`$);
- $`R_2`$ is noncommutative and indecomposable of order $`|R_2| = q^{m^2}/c = p^{\ell m^2 - a}`$;
- $`Z(R_2)`$ has no nontrivial idempotents (since any central idempotent of $`R_2`$ splits $`R_2`$), so $`Z(R_2)`$ is a **finite local commutative ring** of order $`p^{\ell - a}`$;
- Under $`R \cong R_1 \times R_2`$, $`(r_1, r_2) \in R \setminus Z(R) \iff r_2 \in R_2 \setminus Z(R_2)`$, and $`(r_1, r_2)`$ commutes with $`(r_1', r_2')`$ iff $`r_2`$ commutes with $`r_2'`$. Hence $`\Gamma(R)`$ is a $`c`$-blowup of $`\Gamma(R_2)`$.

In particular, we immediately transport the invariants of Lemma 1 to $`R_2`$:
1. For every $`x \in R_2 \setminus Z(R_2)`$, $`C_R((0, x)) = R_1 \times C_{R_2}(x)`$, so by Lemma 1(3),
   

```math
[R_2 : C_{R_2}(x)] = [R : C_R((0, x))] \ge q^{2m - 2} = p^{\ell(2m - 2)}, \qquad |C_{R_2}(x)| \le \frac{q^{m^2 - 2m + 2}}{c} = p^{\ell(m^2 - 2m + 2) - a}.
```

2. The clique connected components of $`\Gamma(R_2)`$ are in bijection with those of $`\Gamma(R)`$ (since a connected component of a $`c`$-blowup is a clique iff the corresponding component of the base graph is a clique); each has size $`(q^m - q)/c = p^{\ell m - a} - p^{\ell - a}`$. Adding $`Z(R_2)`$ (size $`p^{\ell - a}`$) to each clique component yields a family $`\mathcal{A}(R_2)`$ of $`|\mathcal{A}(R_2)| = N_m(q)`$ commutative subrings $`A_2 \subseteq R_2`$ of order $`p^{\ell m - a}`$ such that:
   - $`C_{R_2}(x) = A_2`$ for every $`x \in A_2 \setminus Z(R_2)`$, and
   - $`A_2 \cap A_2' = Z(R_2)`$ for all distinct $`A_2, A_2' \in \mathcal{A}(R_2)`$.

Let $`J := J(R_2)`$ be the Jacobson radical of $`R_2`$, and set $`\mathfrak{m}_2 := Z(R_2) \cap J`$. We partition into three exhaustive branches.

---

### Step 2: Branch 1 — $`J \subseteq Z(R_2)`$

By Lemma 4(3), $`R_2 \cong C \times M_{n_1}(F_1) \times \dots \times M_{n_k}(F_k)`$ with $`C`$ commutative and $`n_i \ge 2`$. Since $`R_2`$ is indecomposable and noncommutative, $`C = 0`$ and $`k = 1`$, so $`R_2 \cong M_n(E)`$ for some $`n \ge 2`$ and finite field $`E`$ of order $`|E| = |Z(R_2)| = p^{\ell - a}`$.

Pick any $`A_2 \in \mathcal{A}(R_2)`$ and $`x \in A_2 \setminus Z(R_2)`$. Then $`C_{M_n(E)}(x) = A_2`$ is commutative, so Lemma 5(2) gives $`|E|^n = |A_2| = p^{\ell m - a}`$, i.e., $`(\ell - a) n = \ell m - a`$. Subtracting $`\ell - a`$ from both sides yields

```math
(\ell - a)(n - 1) = \ell(m - 1).
```

Similarly, $`|M_n(E)| = |R_2|`$ gives $`(\ell - a) n^2 = \ell m^2 - a`$, and subtracting $`\ell - a`$ yields

```math
(\ell - a)(n^2 - 1) = \ell(m^2 - 1).
```

Since $`\ell - a \ge 1`$ and $`n \ge 2`$, both left-hand sides are positive; dividing the second equation by the first gives $`n + 1 = m + 1`$, hence $`n = m`$. Substituting back gives $`\ell - a = \ell`$, so $`a = 0`$, $`R_1 = 0`$, and $`R \cong R_2 \cong M_m(F)`$.

---

### Step 3: Branch 2 — $`J \not\subseteq Z(R_2)`$ and $`\mathfrak{m}_2 = 0`$

We show this branch is impossible. Since $`Z(R_2)`$ is a finite local commutative ring and any nilpotent element $`z \in Z(R_2)`$ generates a nilpotent two-sided ideal $`z R_2 \subseteq J(R_2)`$, the hypothesis $`Z(R_2) \cap J = 0`$ implies that $`Z(R_2)`$ has no nonzero nilpotent elements and is therefore a field $`F_2 \cong \mathbb{F}_{p^{\ell - a}}`$.

Let $`t \ge 1`$ be maximal such that $`J^t \neq 0`$ (so $`J^{t+1} = 0`$). Since $`J \cap Z(R_2) = 0`$, pick a nonzero element $`y \in J^t`$; then $`y \notin Z(R_2)`$ and $`jy = 0 = yj`$ for all $`j \in J`$. Partition $`\mathcal{A}(R_2) = \mathcal{A}_0 \sqcup \mathcal{A}_1`$, where $`\mathcal{A}_0 := \{A_2 \in \mathcal{A}(R_2) : A_2 \cap J = 0\}`$ and $`\mathcal{A}_1 := \mathcal{A}(R_2) \setminus \mathcal{A}_0`$.

- If $`A_2 \in \mathcal{A}_1`$, pick a nonzero $`j \in A_2 \cap J`$. Since $`J \cap Z(R_2) = 0`$, $`j \notin Z(R_2)`$, so $`C_{R_2}(j) = A_2`$. As $`jy = 0 = yj`$, we get $`y \in A_2`$. Because distinct subrings in $`\mathcal{A}(R_2)`$ intersect only in $`Z(R_2)`$ and $`y \notin Z(R_2)`$, we have $`|\mathcal{A}_1| \le 1`$.
- The finite $`p`$-group $`1 + J \le R_2^\times`$ (of order $`|J|`$) acts by conjugation on $`\mathcal{A}_0`$. This action is **free**: if $`u \in 1 + J`$ normalizes $`A_2 \in \mathcal{A}_0`$, then for every $`x \in A_2`$, $`u x u^{-1} - x = (ux - xu)u^{-1} \in A_2 \cap J = 0`$, so $`u \in C_{R_2}(x) = A_2`$ (taking any $`x \in A_2 \setminus Z(R_2)`$), whence $`u - 1 \in A_2 \cap J = 0`$ and $`u = 1`$. Therefore $`|J| \mid |\mathcal{A}_0|`$.

By Lemma 1(2), $`p \mid N_m(q) = |\mathcal{A}_0| + |\mathcal{A}_1|`$. Since $`J \neq 0`$ is a $`p`$-group, $`p \mid |J| \mid |\mathcal{A}_0|`$, so $`p \mid |\mathcal{A}_1|`$. Combined with $`|\mathcal{A}_1| \le 1`$, this forces $`|\mathcal{A}_1| = 0`$. Hence $`\mathcal{A}_0 = \mathcal{A}(R_2)`$ is nonempty and $`|J| \mid N_m(q)`$, giving

```math
v_p(|J|) \le v_p(N_m(q)) \le \ell \frac{m(m-1)}{2}. \tag{1}
```

Now fix $`A_2 \in \mathcal{A}(R_2)`$ (so $`A_2 \cap J = 0`$) and let $`S_2 := R_2 / J`$. For every $`x \in A_2 \setminus Z(R_2)`$, the additive homomorphism $`J \to J`$, $`j \mapsto jx - xj`$, has kernel $`C_{R_2}(x) \cap J = A_2 \cap J = 0`$, so it is bijective. Thus if $`b + J \in C_{S_2}(\bar{x})`$, then $`bx - xb \in J`$, so $`bx - xb = jx - xj`$ for some $`j \in J`$, whence $`b - j \in C_{R_2}(x) = A_2`$ and $`b + J \in \bar{A}_2 := (A_2 + J)/J`$. Therefore

```math
C_{S_2}(\bar{x}) = \bar{A}_2 \cong A_2 \qquad \text{for every } x \in A_2 \setminus Z(R_2).
```

We claim that $`S_2`$ is **simple**. Suppose to the contrary that $`S_2 \cong T_1 \times T_2`$ with $`T_1, T_2 \neq 0`$. Pick any $`x \in A_2 \setminus Z(R_2)`$; then $`(1_{T_1}, 0) \in Z(S_2) \subseteq C_{S_2}(\bar{x}) = \bar{A}_2`$. Since $`F_2 \cap J = 0`$, $`\overline{Z(R_2)} \cong F_2`$ is a field and contains no nontrivial idempotents, so $`(1_{T_1}, 0) \notin \overline{Z(R_2)}`$. Lifting $`(1_{T_1}, 0)`$ to $`w \in A_2 \setminus Z(R_2)`$ yields $`S_2 = C_{S_2}(\bar{w}) = \bar{A}_2`$, so $`|S_2| = |\bar{A}_2| = p^{\ell m - a}`$ and

```math
v_p(|J|) = (\ell m^2 - a) - (\ell m - a) = \ell m(m - 1) > \ell \frac{m(m-1)}{2},
```

contradicting (1).

Hence $`S_2`$ is simple, so by Artin–Wedderburn and Wedderburn's little theorem, $`S_2 \cong M_n(E)`$ for a finite field $`E = \mathbb{F}_{p^e}`$ containing $`F_2 = \overline{Z(R_2)}`$ (thus $`e \ge \ell - a`$). Fix $`x \in A_2 \setminus Z(R_2)`$. If $`\bar{x} \in Z(S_2)`$, then $`S_2 = C_{S_2}(\bar{x}) = \bar{A}_2`$, again contradicting (1). Therefore $`\bar{x} \notin Z(S_2)`$, which forces $`n \ge 2`$. Because $`C_{M_n(E)}(\bar{x}) = \bar{A}_2`$ is commutative, Lemma 5(2) yields $`|E|^n = |\bar{A}_2| = p^{\ell m - a}`$, i.e.,

```math
e n = \ell m - a. \tag{2}
```

By Lemma 4(2), $`R_2 \cong M_n(L)`$ for a finite local ring $`L`$ with $`L / J(L) \cong E`$ and $`J = M_n(J(L))`$. Since $`J \neq 0`$, $`J(L) \neq 0`$; let $`k \ge 1`$ be maximal with $`J(L)^k \neq 0`$ (so $`J(L)^{k+1} = 0`$). Applying Lemma 6(3) to $`U := J(L)^k`$ produces $`x_0 \in R_2 \setminus Z(R_2)`$ with $`[R_2 : C_{R_2}(x_0)] = |E|^{2n - 2} = p^{e(2n - 2)}`$. By Step 1, $`[R_2 : C_{R_2}(x_0)] \ge p^{\ell(2m - 2)}`$, so

```math
e(n - 1) \ge \ell(m - 1). \tag{3}
```

Subtracting (3) from (2) gives $`e \le (\ell m - a) - \ell(m - 1) = \ell - a`$. Combined with $`e \ge \ell - a`$, this forces $`e = \ell - a`$ and $`e(n - 1) = \ell(m - 1)`$.
- If $`a = 0`$, then $`e = \ell`$ and $`n = m`$, so $`|S_2| = p^{\ell m^2} = |R_2|`$ and $`J = 0`$, contradicting $`J \not\subseteq Z(R_2)`$.
- If $`a \ge 1`$, then $`e = \ell - a < \ell`$, so $`e(n - 1) = \ell(m - 1)`$ forces $`n > m`$. Then
  

```math
\log_p |S_2| = e n^2 = n \cdot e(n - 1) + e n = n \ell(m - 1) + (\ell m - a) = (\ell m^2 - a) + \ell(m - 1)(n - m) > \ell m^2 - a = \log_p |R_2|,
```

  contradicting $`|S_2| \le |R_2|`$. This rules out Branch 2.

---

### Step 4: Branch 3 — $`J \not\subseteq Z(R_2)`$ and $`\mathfrak{m}_2 \neq 0`$

We show this branch is also impossible. Since $`\mathfrak{m}_2 = Z(R_2) \cap J`$ is a proper nonzero subgroup of $`Z(R_2)`$ (as $`1_{R_2} \notin J`$), we have $`\ell - a \ge 2`$ and $`|\mathfrak{m}_2| \le p^{\ell - a - 1} \le q / p`$.

#### Step 4.1: Extracting a Commutative Simple Factor of $`S_2 = R_2 / J`$

Since $`\mathfrak{m}_2 \neq 0`$ is nilpotent, choose the largest $`r_0 \ge 1`$ with $`\mathfrak{m}_2^{r_0} \neq 0`$ and pick a nonzero $`\varepsilon_0 \in \mathfrak{m}_2^{r_0}`$. Then $`\varepsilon_0^2 = 0`$, so $`(0, \varepsilon_0) \in Z(R) \cap J(R)`$ satisfies $`(0, \varepsilon_0)^2 = 0`$. By Lemma 3, $`(0, \varepsilon_0) R \subseteq Z(R)`$, hence $`\varepsilon_0 R_2 \subseteq Z(R_2) \cap J = \mathfrak{m}_2`$.

Next, since $`J`$ is nilpotent, choose the largest $`k_0 \ge 0`$ with $`\varepsilon_0 J^{k_0} \neq 0`$ (with the convention $`J^0 := R_2`$) and pick a nonzero $`\varepsilon \in \varepsilon_0 J^{k_0}`$. Then:
- $`\varepsilon \in \varepsilon_0 R_2 \subseteq \mathfrak{m}_2 \subseteq Z(R_2)`$,
- $`\varepsilon J \subseteq \varepsilon_0 J^{k_0 + 1} = 0`$,
- $`\varepsilon^2 = 0`$ (since $`\varepsilon \in \mathfrak{m}_2 \subseteq J`$), so applying Lemma 3 again to $`(0, \varepsilon)`$ gives $`\varepsilon R_2 \subseteq \mathfrak{m}_2 \subseteq Z(R_2)`$.

Let $`I_2 := \mathop{\mathrm{Ann}}_{R_2}(\varepsilon) = \{r \in R_2 : \varepsilon r = 0\}`$. Then $`J \subseteq I_2`$, and $`1_{R_2} \notin I_2`$ since $`\varepsilon \neq 0`$. For all $`r, r' \in R_2`$, $`\varepsilon(rr' - r'r) = (\varepsilon r)r' - r'(\varepsilon r) = 0`$ because $`\varepsilon r \in Z(R_2)`$, so $`R_2 / I_2`$ is a nonzero commutative quotient of $`S_2 := R_2 / J`$ of order $`|R_2 / I_2| = |\varepsilon R_2| \le |\mathfrak{m}_2| \le p^{\ell - a - 1}`$.

By Artin–Wedderburn and Wedderburn's little theorem, write

```math
S_2 = R_2 / J \cong \prod_{k=1}^v M_{n_k}(E_k), \qquad |E_k| = p^{e_k}.
```

Every quotient of $`S_2`$ is a subproduct of the factors $`M_{n_k}(E_k)`$. Because $`R_2 / I_2`$ is nonzero and commutative, at least one factor — after relabeling, factor $`1`$ — must satisfy $`n_1 = 1`$, so $`E_1`$ is a finite field of order $`p^f`$ ($`f := e_1 \ge 1`$) with $`|E_1| \le |R_2 / I_2| \le p^{\ell - a - 1}`$.

Let $`s \ge 1`$ be maximal such that $`J^s \not\subseteq Z(R_2)`$ (which exists since $`J \not\subseteq Z(R_2)`$ and $`J`$ is nilpotent); thus $`J^{s+1} \subseteq Z(R_2) \cap J = \mathfrak{m}_2`$.

We claim that $`v \ge 2`$. Suppose $`v = 1`$, so $`|S_2| = |E_1| \le p^{\ell - a - 1}`$ and $`|J| = |R_2| / |S_2| \ge p^{\ell(m^2 - 1) + 1}`$. Pick $`y \in J^s \setminus Z(R_2)`$. The additive homomorphism $`J \to J^{s+1} \subseteq \mathfrak{m}_2`$, $`j \mapsto jy - yj`$, has kernel $`C_J(y) := C_{R_2}(y) \cap J`$, so

```math
|C_J(y)| \ge \frac{|J|}{|\mathfrak{m}_2|} \ge \frac{p^{\ell(m^2 - 1) + 1}}{p^{\ell - a - 1}} = p^{\ell(m^2 - 2) + a + 2}.
```

On the other hand, since $`1_{R_2} \in C_{R_2}(y) \setminus J`$, $`C_J(y)`$ is a proper subgroup of the $`p`$-group $`C_{R_2}(y)`$, so by Step 1,

```math
|C_J(y)| \le \frac{|C_{R_2}(y)|}{p} \le p^{\ell(m^2 - 2m + 2) - a - 1}.
```

Comparing exponents of $`p`$ yields $`\ell(2m - 4) + 2a + 3 \le 0`$, impossible since $`m \ge 3`$, $`\ell \ge 2`$, and $`a \ge 0`$. Hence $`v \ge 2`$.

#### Step 4.2: Product Bound on the Factors of $`S_2`$

Fix any $`A_2 \in \mathcal{A}(R_2)`$ and any $`y \in A_2 \setminus Z(R_2)`$, and let $`T := \{b \in R_2 : by - yb \in J\}`$ be the preimage of $`C_{S_2}(\bar{y})`$ under $`R_2 \to S_2`$. Then $`|T| = |C_{S_2}(\bar{y})| \cdot |J|`$. The additive map $`T \to J`$, $`b \mapsto by - yb`$, has kernel $`C_{R_2}(y) = A_2`$, so $`|T| \le |A_2| \cdot |J|`$, whence $`|C_{S_2}(\bar{y})| \le |A_2| = p^{\ell m - a}`$. Writing $`\bar{y} = (\bar{y}_1, \dots, \bar{y}_v)`$ in $`S_2 = \prod_{k=1}^v M_{n_k}(E_k)`$, Lemma 5(1) gives $`|C_{M_{n_k}(E_k)}(\bar{y}_k)| \ge |E_k|^{n_k}`$ for every $`k`$, and therefore

```math
\prod_{k=1}^v |E_k|^{n_k} \le |C_{S_2}(\bar{y})| \le p^{\ell m - a} \le q^m. \tag{4}
```

#### Step 4.3: Peirce Analysis of $`J^s`$

By Lemma 4(1), lift the central orthogonal idempotents of $`S_2 = \prod_{k=1}^v M_{n_k}(E_k)`$ to pairwise orthogonal idempotents $`e_1, \dots, e_v \in R_2`$ summing to $`1_{R_2}`$. Note that for any $`u \neq w`$, $`e_u R_2 e_w \subseteq J`$ (since $`\bar{e}_u \bar{r} \bar{e}_w = \bar{r} \bar{e}_u \bar{e}_w = 0`$ in $`S_2`$), and $`e_u Z(R_2) e_w = Z(R_2) e_u e_w = 0`$. Moreover, $`e_k R_2 e_k / e_k J e_k \cong M_{n_k}(E_k)`$, so $`p e_k \in e_k J e_k`$ for all $`k`$.

Since $`J^s = \bigoplus_{i, j = 1}^v e_i J^s e_j`$ and $`J^s \not\subseteq Z(R_2)`$, there exist $`i, j \in \{1, \dots, v\}`$ such that $`e_i J^s e_j \not\subseteq Z(R_2)`$. We examine the three possible cases for $`(i, j)`$ and reach a contradiction in each.

**Subcase 3(i): $`i \neq j`$.**
Set $`M := e_i J^s e_j \neq 0`$. For $`y_1 \in e_i J e_i`$ and $`y_2 \in e_j J e_j`$, we have $`y_1 M \subseteq e_i J^{s+1} e_j \subseteq e_i Z(R_2) e_j = 0`$, $`M y_2 \subseteq e_i J^{s+1} e_j = 0`$, and $`p M = (p e_i) M = 0`$. Thus $`M`$ is a nonzero unital $`(M_{n_i}(E_i), M_{n_j}(E_j))`$-bimodule. By Lemma 6(2), there exists $`x \in M \setminus \{0\}`$ such that the subgroup $`H := \{r \in R_2 : r_{ii} x = x r_{jj}\}`$ (where $`r_{uw} := e_u r e_w`$) satisfies

```math
[R_2 : H] \le \frac{|E_i|^{n_i} |E_j|^{n_j}}{p}.
```

Since $`x \neq 0`$ and $`e_i x = x \neq 0 = x e_i`$, we have $`x \notin Z(R_2)`$. For any $`r = \sum_{u, w = 1}^v r_{uw} \in R_2`$:
- for $`u \notin \{i, j\}`$, $`r_{ui} \in J`$ implies $`r_{ui} x \in e_u J^{s+1} e_j \subseteq e_u Z(R_2) e_j = 0`$;
- for $`w \notin \{i, j\}`$, $`r_{jw} \in J`$ implies $`x r_{jw} \in e_i J^{s+1} e_w \subseteq e_i Z(R_2) e_w = 0`$.

Hence $`rx - xr = (r_{ii} x - x r_{jj}) + (r_{ji} x - x r_{ji})`$. For every $`r \in H`$, $`r_{ii} x - x r_{jj} = 0`$, and since $`r_{ji} \in J`$, $`rx - xr = r_{ji} x - x r_{ji} \in J^{s+1} \subseteq \mathfrak{m}_2`$. Thus the additive homomorphism $`H \to \mathfrak{m}_2`$, $`r \mapsto rx - xr`$, has kernel $`H \cap C_{R_2}(x)`$, giving $`[H : H \cap C_{R_2}(x)] \le |\mathfrak{m}_2| \le q / p`$. Using (4) (with $`i \neq j`$), we obtain

```math
q^{2m - 2} \le [R_2 : C_{R_2}(x)] \le [R_2 : H \cap C_{R_2}(x)] = [R_2 : H] \cdot [H : H \cap C_{R_2}(x)] \le \frac{|E_i|^{n_i} |E_j|^{n_j}}{p} \cdot \frac{q}{p} \le \frac{q^{m+1}}{p^2},
```

contradicting $`m \ge 3`$ (which implies $`m + 1 \le 2m - 2`$ and hence $`q^{m+1} / p^2 < q^{2m - 2}`$).

**Subcase 3(ii): $`i = j`$ and $`n_i = 1`$.**
Here $`e_i R_2 e_i / e_i J e_i \cong E_i`$. The quotient $`W_i := (e_i J^s e_i) / (e_i J^{s+1} e_i)`$ is annihilated on both sides by $`e_i J e_i`$ (and hence by $`p e_i`$), so $`W_i`$ is a unital $`(E_i, E_i)`$-bimodule. By Lemma 6(1), $`W_i = \bigoplus_{\sigma \in \mathop{\mathrm{Gal}}(E_i/\mathbb{F}_p)} W_i^{(\sigma)}`$. Since $`e_i J^s e_i \not\subseteq Z(R_2)`$, the preimage in $`e_i J^s e_i`$ of at least one summand $`W_i^{(\sigma)}`$ is not contained in $`Z(R_2)`$; choose $`x \in (e_i J^s e_i) \setminus Z(R_2)`$ whose image $`\bar{x} \in W_i`$ lies in $`W_i^{(\sigma)}`$.

For any $`r = \sum_{u, w = 1}^v r_{uw} \in R_2`$ and any $`u \neq i`$, $`r_{ui} \in J`$ implies $`r_{ui} x \in e_u J^{s+1} e_i \subseteq e_u Z(R_2) e_i = 0`$ and $`x r_{iu} \in e_i J^{s+1} e_u \subseteq e_i Z(R_2) e_u = 0`$. Hence

```math
rx - xr = r_{ii} x - x r_{ii}. \tag{5}
```

Let $`H := \{r \in R_2 : \bar{r}_{ii} \in E_i^\sigma\}`$, where $`E_i^\sigma \supseteq \mathbb{F}_p`$ is the fixed subfield of $`\sigma`$ in $`E_i`$. Then $`[R_2 : H] = |E_i| / |E_i^\sigma| \le |E_i| / p`$. For every $`r \in H`$, $`\bar{r}_{ii} \bar{x} = \bar{x} \sigma(\bar{r}_{ii}) = \bar{x} \bar{r}_{ii}`$ in $`W_i`$, so by (5), $`rx - xr = r_{ii} x - x r_{ii} \in e_i J^{s+1} e_i \subseteq J^{s+1} \subseteq \mathfrak{m}_2`$ (as $`J^{s+1}`$ is a two-sided ideal of $`R_2`$). Therefore $`[H : H \cap C_{R_2}(x)] \le |\mathfrak{m}_2| \le q / p`$. Using $`|E_i| \le q^m`$ from (4),

```math
q^{2m - 2} \le [R_2 : C_{R_2}(x)] \le [R_2 : H] \cdot [H : H \cap C_{R_2}(x)] \le \frac{|E_i|}{p} \cdot \frac{q}{p} \le \frac{q^{m+1}}{p^2},
```

again contradicting $`m \ge 3`$.

**Subcase 3(iii): $`i = j`$ and $`n_i \ge 2`$.**
Set $`R^{(i)} := e_i R_2 e_i`$. Since $`R^{(i)} / e_i J e_i \cong M_{n_i}(E_i)`$, Lemma 4(2) gives $`R^{(i)} \cong M_{n_i}(L_i)`$ where $`L_i`$ is a finite local ring with $`L_i / J(L_i) \cong E_i`$ and $`e_i J e_i = M_{n_i}(J(L_i))`$.

Because $`e_i J^{s+1} e_i`$ is a two-sided ideal of $`R^{(i)} \cong M_{n_i}(L_i)`$, it has the form $`M_{n_i}(W)`$ for a two-sided ideal $`W \trianglelefteq L_i`$. Since $`J^{s+1}`$ is a two-sided ideal of $`R_2`$ contained in $`Z(R_2)`$, we have $`e_i J^{s+1} e_i \subseteq J^{s+1} \subseteq Z(R_2)`$, so every element of $`M_{n_i}(W)`$ commutes with all of $`M_{n_i}(L_i)`$, forcing $`M_{n_i}(W) \subseteq Z(L_i) \cdot I_{n_i}`$. Because $`n_i \ge 2`$, this forces $`W = 0`$, i.e., $`e_i J^{s+1} e_i = 0`$.

Similarly, $`e_i J^s e_i = M_{n_i}(U)`$ for a nonzero two-sided ideal $`U \trianglelefteq L_i`$ (nonzero since $`e_i J^s e_i \not\subseteq Z(R_2)`$), and $`(e_i J e_i)(e_i J^s e_i) \subseteq e_i J^{s+1} e_i = 0`$ and $`(e_i J^s e_i)(e_i J e_i) = 0`$ yield $`J(L_i) U = U J(L_i) = 0`$. By Lemma 6(3), there exists $`x \in M_{n_i}(U) \setminus Z(R^{(i)})`$ with $`[R^{(i)} : C_{R^{(i)}}(x)] = |E_i|^{2 n_i - 2} = p^{e_i(2 n_i - 2)}`$. Since $`x \notin Z(R^{(i)})`$, $`x \notin Z(R_2)`$. Moreover, the exact same calculation as (5) holds for $`x \in e_i J^s e_i`$, so $`rx - xr = r_{ii} x - x r_{ii}`$ for every $`r \in R_2`$, whence $`r \in C_{R_2}(x) \iff r_{ii} \in C_{R^{(i)}}(x)`$. Therefore

```math
p^{\ell(2m - 2)} \le [R_2 : C_{R_2}(x)] = [R^{(i)} : C_{R^{(i)}}(x)] = p^{e_i(2 n_i - 2)} \implies e_i(n_i - 1) \ge \ell(m - 1). \tag{6}
```

On the other hand, since $`n_1 = 1`$ and $`n_i \ge 2`$, we have $`i \neq 1`$. Applying (4) to the two distinct factors $`k = 1`$ and $`k = i`$ gives $`|E_1| \cdot |E_i|^{n_i} \le p^{\ell m - a}`$, i.e.,

```math
f + e_i n_i \le \ell m - a. \tag{7}
```

Subtracting (6) from (7) yields $`e_i \le \ell - a - f \le \ell - 1 < \ell`$ (since $`f \ge 1`$ and $`a \ge 0`$). Substituting $`e_i < \ell`$ into (6) forces $`n_i - 1 > m - 1`$, i.e., $`n_i \ge m + 1`$. Therefore, using (6) and $`n_i \ge m + 1`$,

```math
e_i n_i^2 = e_i (n_i - 1)\left(n_i + 1 + \frac{1}{n_i - 1}\right) > \ell(m - 1)(m + 2) = \ell(m^2 + m - 2) \ge \ell(m^2 + 1) > \ell m^2 - a,
```

where $`m - 2 \ge 1`$ since $`m \ge 3`$. Hence $`|S_2| \ge |M_{n_i}(E_i)| = p^{e_i n_i^2} > p^{\ell m^2 - a} = |R_2|`$, a contradiction.

Thus Branches 2 and 3 are impossible, leaving only Branch 1, which proved $`R \cong M_m(F)`$. This completes the proof of Theorem 1. $`\square`$

---

## 5. Proof of Theorem 2 (All Integers $`m \ge 2`$)

Let $`F = \mathbb{F}_q`$ ($`q = p^\ell`$) be a finite field, $`m \ge 2`$ an integer, and $`R`$ a ring with identity such that $`\phi : \Gamma(M_m(F)) \to \Gamma(R)`$ is a graph isomorphism.
- If $`m`$ is even, then $`R \cong M_m(F)`$ by Mohammadian (2010) ($`m = 2`$) and Shahverdi–Shahverdi (2026) (all even $`m = 2n \ge 2`$).
- If $`m`$ is an odd prime, then $`R \cong M_m(F)`$ by Theorem 1.
- Suppose now that $`m`$ is a composite odd integer, and write $`m = r k`$ where $`r \ge 3`$ is an odd prime and $`k \ge 3`$ is odd. We apply the centralizer-orbit method of Shahverdi–Shahverdi (arXiv:2610.37150, Remark 3.1), verifying every detail explicitly:

1. **Orders and centralizer subring:** Let $`B := M_{rk}(F)`$. By Abdollahi (2008), $`|R| = q^{r^2 k^2}`$ and $`|Z(R)| = q`$. Let $`P \in M_k(F)`$ be the companion matrix of an irreducible polynomial of degree $`k`$ over $`F`$, so $`F[P] \cong E := \mathbb{F}_{q^k}`$, and set $`Q := \mathop{\mathrm{diag}}(P, \dots, P) \in B`$ ($`r`$ diagonal blocks). A block matrix $`[X_{ij}]_{i,j=1}^r \in M_{rk}(F)`$ commutes with $`Q`$ iff each $`X_{ij} \in C_{M_k(F)}(P) = F[P]`$, so $`C_B(Q) = M_r(F[P]) \cong M_r(E)`$.
   Because the graph isomorphism $`\phi : \Gamma(B) \to \Gamma(R)`$ restricts to an isomorphism $`\Gamma(C_B(Q)) \cong \Gamma(C_R(\phi(Q)))`$ (deleting vertices in $`N[Q]`$ adjacent to all of $`N[Q]`$ removes $`Z(C_B(Q)) \setminus Z(B)`$ and likewise in $`R`$; Shahverdi–Shahverdi Lemma 2.1), we obtain $`\Gamma(C_R(\phi(Q))) \cong \Gamma(M_r(E))`$. Since $`r \ge 3`$ is an odd prime, Theorem 1 gives $`C_R(\phi(Q)) \cong M_r(E)`$.

2. **$`Z(R)`$ is a field:** Since $`Z(R) \subseteq Z(C_R(\phi(Q))) \cong E`$ is a finite subring of a field, $`Z(R)`$ is a field of order $`q`$, so we identify $`Z(R) = F`$ and view $`R`$ as a central $`F`$-algebra of dimension $`r^2 k^2`$.

3. **Count of centralizers isomorphic to $`M_r(E)`$:** Let $`\mathfrak{C} := \{C_R(x) : x \in R \setminus Z(R),\ C_R(x) \cong M_r(E)\}`$. By Lemma 2.1 of Shahverdi–Shahverdi and Theorem 1, $`\phi`$ induces a bijection between $`\mathfrak{C}`$ and the set of centralizers in $`B`$ isomorphic to $`M_r(E)`$. Every centralizer $`A \subseteq B`$ isomorphic to $`M_r(E)`$ as a ring has center $`Z(A) \supseteq F`$ of order $`q^k`$; given any ring isomorphism $`\psi : M_r(E) \xrightarrow{\sim} A`$, the restriction $`\psi|_F`$ is an automorphism of the unique subfield $`F`$ of order $`q`$ inside $`Z(M_r(E)) \cong E`$, which extends to an element $`\tau \in \mathop{\mathrm{Gal}}(E/\mathbb{F}_p)`$, and precomposing $`\psi`$ with entrywise $`\tau^{-1}`$ upgrades $`\psi`$ to an $`F`$-algebra isomorphism $`M_r(E) \xrightarrow{\sim} A`$. Thus $`A \cong M_r(E) \cong C_B(Q)`$ as $`F`$-algebras; by the Skolem–Noether theorem, all such $`A`$ form a single $`\mathrm{GL}_{rk}(F)`$-conjugacy orbit.
   The normalizer $`N := N_{\mathrm{GL}_{rk}(F)}(C_B(Q))`$ acts by conjugation on $`Z(C_B(Q)) \cong E`$ fixing $`F`$, inducing a homomorphism $`\pi : N \to \mathop{\mathrm{Gal}}(E/F)`$. Its kernel is $`C_{\mathrm{GL}_{rk}(F)}(Z(C_B(Q))) = C_B(Q)^\times \cong \mathrm{GL}_r(E)`$ (since $`Q \in Z(C_B(Q))`$ implies $`C_B(Z(C_B(Q))) = C_B(Q)`$). For each $`\sigma \in \mathop{\mathrm{Gal}}(E/F)`$, realizing $`\sigma`$ by $`T_\sigma \in \mathrm{GL}_k(F)`$ with $`T_\sigma M_s T_\sigma^{-1} = M_{\sigma(s)}`$ ($`s \in E`$) and setting $`U_\sigma := \mathop{\mathrm{diag}}(T_\sigma, \dots, T_\sigma) \in N`$ shows $`\pi`$ is surjective. Hence $`|N| = k |\mathrm{GL}_r(q^k)|`$, and
   

```math
|\mathfrak{C}| = \frac{|\mathrm{GL}_{rk}(q)|}{k |\mathrm{GL}_r(q^k)|} = \frac{q^{rk(rk-1)/2} \prod_{i=1}^{rk}(q^i - 1)}{k \cdot q^{k r(r-1)/2} \prod_{j=1}^r (q^{kj} - 1)} = \frac{q^{r^2 k(k-1)/2}}{k} \prod_{\substack{1 \le i \le rk \\ k \nmid i}} (q^i - 1).
```

   Therefore $`v_p(|\mathfrak{C}|) = \ell \frac{r^2 k(k-1)}{2} - v_p(k) \le \ell \frac{r^2 k(k-1)}{2}`$.

4. **Free action of $`1 + J(R)`$ and radical dimension bound:** Let $`J := J(R)`$. For any $`C = C_R(x) \in \mathfrak{C}`$, since $`C \cong M_r(E)`$ is simple and $`1 \notin J`$, $`C \cap J = 0`$. If $`u \in 1 + J`$ normalizes $`C`$, then $`ucu^{-1} - c = (uc - cu)u^{-1} \in C \cap J = 0`$ for all $`c \in C`$; in particular $`u \in C_R(x) = C`$, so $`u - 1 \in C \cap J = 0`$, giving $`u = 1`$. Hence $`1 + J`$ acts freely on $`\mathfrak{C}`$, so $`|J| = q^{\dim_F J} \mid |\mathfrak{C}|`$, which yields
   

```math
\dim_F J \le \frac{r^2 k(k-1)}{2} < \frac{r^2 k^2}{2}. \tag{8}
```

5. **Double centralizer theorem in $`S := R / J`$:** Fix $`C = C_R(x) \in \mathfrak{C}`$. Since $`C \cap J = 0`$, the $`F`$-linear map $`J \to J`$, $`j \mapsto jx - xj`$, is injective and hence bijective, giving $`C_S(\bar{x}) \cong C \cong M_r(E)`$. Because $`C_S(\bar{x})`$ is simple, the semisimple ring $`S`$ must be simple (otherwise $`C_S(\bar{x})`$ would decompose into at least two nonzero direct factors). Let $`d := [Z(S) : F]`$. Since $`Z(S) \subseteq Z(C_S(\bar{x})) \cong E`$, we have $`d \mid k`$. Note also that $`C_S(C_S(\bar{x})) = Z(C_S(\bar{x}))`$ (any $`y \in C_S(C_S(\bar{x}))`$ commutes with $`\bar{x}`$, hence lies in $`C_S(\bar{x})`$ and thus in its center). Applying the double centralizer theorem to the simple $`Z(S)`$-subalgebra $`C_S(\bar{x})`$ of the central simple $`Z(S)`$-algebra $`S`$ gives
   

```math
\dim_{Z(S)} S = \dim_{Z(S)} C_S(\bar{x}) \cdot \dim_{Z(S)} Z(C_S(\bar{x})) = \frac{r^2 k}{d} \cdot \frac{k}{d} = \frac{r^2 k^2}{d^2}.
```

   Hence $`\dim_F S = \frac{r^2 k^2}{d}`$ and $`\dim_F J = r^2 k^2\left(1 - \frac{1}{d}\right)`$. If $`d \ge 2`$, then $`\dim_F J \ge \frac{r^2 k^2}{2}`$, contradicting (8). Thus $`d = 1`$, $`J = 0`$, and $`R = S`$ is a finite simple ring with center $`F`$ and $`\dim_F R = r^2 k^2 = m^2`$, so $`R \cong M_m(F)`$ by Artin–Wedderburn and Wedderburn's little theorem. $`\square`$

---

## 6. Edge-Case Verification Matrix

| Edge Case | Where Handled | Check |
| :--- | :--- | :--- |
| $`q = 2`$ ($`\ell = 1`$, smallest field) | Theorem 1, Step 1 & Branch 2 | $`\lvert Z(R)\rvert = 2 \implies Z(R) \cong \mathbb{F}_2`$, $`a = 0`$, $`\mathfrak{m}_2 = 0`$; $`N_m(2) \ge 8`$, $`v_2(N_m(2)) = \frac{m(m-1)}{2} \ge 3 \ge 2`$. Branch 3 does not occur. |
| $`\mathop{\mathrm{char}}(F) = p = m`$ (e.g., $`M_3(\mathbb{F}_3)`$, $`M_3(\mathbb{F}_9)`$) | Lemma 1(2), Branches 2 & 3 | $`v_p(m) = 1`$, so $`v_p(N_m(q)) = \ell \frac{m(m-1)}{2} - 1 \ge 2`$ (even for $`m = 3, \ell = 1`$: $`3 - 1 = 2`$). Branch 3 never divides by $`m`$ or uses $`p \nmid m`$. |
| Non-prime field $`q = p^\ell`$ ($`\ell \ge 2`$) with decomposable $`Z(R)`$ | Step 1, Branch 1 ($`a \ge 1`$), Branch 2 ($`a \ge 1`$), Branch 3 ($`a \ge 0`$) | $`R \cong R_1 \times R_2`$ with $`\lvert R_1\rvert = p^a`$, $`0 \le a \le \ell - 1`$. All three branches handle $`a = 0`$ and $`a \ge 1`$ uniformly. |
| Non-field local $`Z(R)`$ (e.g. $`\mathbb{Z}/p^2\mathbb{Z}`$, $`\mathbb{F}_p[\varepsilon]/(\varepsilon^2)`$) | Lemma 2, Lemma 3, Branch 3 | Lemma 3 forces $`\varepsilon R \subseteq Z(R)`$; Step 4.1 extracts a field factor $`E_1`$ of $`S_2`$ and $`v \ge 2`$; Subcases 3(i)–3(iii) eliminate all Peirce blocks of $`J^s`$. |
| Characteristic 2 in idempotent lifting | Lemma 4(1) | Exact $`\mathbb{Z}[a]`$-identity $`(3a^2 - 2a^3)^2 - (3a^2 - 2a^3) = (a^2 - a)^2(4(a^2 - a) - 3)`$ works in every characteristic (mod $`2`$, $`3a^2 - 2a^3 = a^2`$). |
| Noncommutative local ring $`L`$ in $`M_n(L)`$ | Lemma 6(1) & 6(3), Branches 2 & 3(iii) | Frobenius twist $`\sigma \in \mathop{\mathrm{Gal}}(E/\mathbb{F}_p)`$ handled explicitly; $`[M_n(L) : C_{M_n(L)}(u E_{12})] = \lvert E\rvert^{2n - 2}`$ holds regardless of commutativity of $`L`$. |
| Smallest odd prime $`m = 3`$ | Subcases 3(i)–3(ii), 3(iii), Step 4.1 | Subcases 3(i)–3(ii): $`q^{3+1}/p^2 = q^4/p^2 < q^4 = q^{2\cdot 3 - 2}`$; Step 4.1: $`\ell(2\cdot 3 - 4) + 2a + 3 = 2\ell + 2a + 3 > 0`$; Subcase 3(iii): $`m^2 + m - 2 = 10 > 9 = m^2`$. |
| Composite odd $`m = rk`$ (e.g. $`m = 9, 15, 25`$) | Theorem 2 | Reduces to $`M_r(\mathbb{F}_{q^k})`$ (Theorem 1), with $`\dim_F J \le \frac{r^2 k(k-1)}{2} < \frac{r^2 k^2}{2}`$ strictly ruling out $`d \ge 2`$. |

---

## 7. Independent Computational Verification

The standalone verification script `verify.py` tests every core mechanism from raw algebraic definitions:
1. Full raw construction of $`\Gamma(M_3(\mathbb{F}_2))`$ on all $`510`$ noncentral vertices: verifies exactly $`N_3(2) = 8`$ clique connected components of size $`6`$, $`1`$ giant non-clique component of size $`462`$, $`\max |C_B(x)| = 32 = 2^5`$, and $`|U| \cdot |C_B(U)| \le 512`$ on all 1- and 2-generator commutative subalgebras.
2. Stress-test of Lemma 2 ($`\dim_F U + \dim_F C_{M_m(F)}(U) \le m^2`$), Lemma 1(3), and Lemma 5(1) across $`400`$ structured and random commutative subalgebras over $`\mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_5`$ for $`m = 2, 3, 4, 5, 6`$.
3. Explicit construction of the noncommutative skew local ring $`L = \mathbb{F}_4[u; \mathrm{Frob}]/(u^2)`$ and exhaustive verification of Lemma 6(3) on $`M_2(L)`$ ($`65{,}536`$ matrices, exact index $`16 = 4^2`$) and $`M_3(L)`$ (exact index $`256 = 4^4`$).
4. Exhaustive verification of Lemma 6(2) on cross-factor bimodules $`(M_2(\mathbb{F}_4), \mathbb{F}_8)`$ over $`\mathbb{F}_{64}`$ and Frobenius-twisted $`(M_2(\mathbb{F}_4), M_2(\mathbb{F}_4))`$, plus exhaustive enumeration of all $`3^9 = 19{,}683`$ matrices in $`M_3(\mathbb{F}_3)`$ ($`p = m = 3`$) confirming $`N_3(3) = 144`$ subfields $`\mathbb{F}_{27}`$ and $`v_3(144) = 2`$.
5. Direct verification of the Lemma 3 obstruction on $`M_3(\mathbb{F}_2[\varepsilon]/(\varepsilon^2))`$, the $`\mathbb{Z}[a]`$ idempotent-lifting polynomial identity, and all $`p`$-adic / Diophantine inequalities across odd primes $`m \le 19`$, composite odd $`m \le 49`$, primes $`p \le 13`$, and $`\ell \le 8`$.
