# Complete Proof of Conjecture 1.3 (Parashar, arXiv:2611.35876): Uniqueness and Multiplicity One of the Regular Constituent in Principal Series Representations of $`\mathrm{GL}_n(\mathcal{O}_\ell)`$

## 1. Conjecture Statement and Primary Source

**Primary source:** Ankita Parashar, *Structure of principal series representations of* $`\mathrm{GL}_3(\mathcal{O}_2)`$, arXiv:2611.35876 (November 2026), Section 1 (Conjecture 1.3, lines 138–140) and Section 2.3 (Definition 2.1, lines 193–199).

Let $`F`$ be a non-Archimedean local field (a finite extension of $`\mathbb{Q}_p`$ or $`\mathbb{F}_p((t))`$) with ring of integers $`\mathcal{O}`$, uniformizer $`\varpi`$, and finite residue field $`\mathbb{F}_q = \mathcal{O}/(\varpi)`$. For an integer $`\ell \ge 2`$, let $`\mathcal{O}_\ell := \mathcal{O}/(\varpi^\ell)`$. Let $`G = \mathrm{GL}_n(\mathcal{O}_\ell)`$, let $`B = TU \le G`$ be the Borel subgroup of upper-triangular matrices, where $`T`$ is the diagonal torus and $`U`$ is the subgroup of upper-unitriangular matrices, and for $`1 \le k < \ell`$ let

```math
K_\ell^k := \ker\bigl(\mathrm{GL}_n(\mathcal{O}_\ell) \twoheadrightarrow \mathrm{GL}_n(\mathcal{O}_k)\bigr) = I_n + \varpi^k M_n(\mathcal{O}_\ell)
```

be the $`k`$-th principal congruence subgroup. A character $`\chi = \chi_1 \otimes \cdots \otimes \chi_n`$ of $`T`$ (with $`\chi_i \colon \mathcal{O}_\ell^\times \to \mathbb{C}^\times`$) is inflated to $`B`$ via $`B \twoheadrightarrow B/U \cong T`$, defining the principal series representation $`I(\chi) := \mathop{\mathrm{Ind}}_B^G \chi`$.

**Definition 2.1 (Parashar, arXiv:2611.35876).** Fix an additive character $`\psi \colon \mathcal{O}_\ell \to \mathbb{C}^\times`$ which is non-trivial on $`\varpi^{\ell-1}\mathcal{O}_\ell`$, inducing the non-trivial additive character $`\bar\psi \colon \mathbb{F}_q \to \mathbb{C}^\times`$, $`\bar\psi(y \bmod \varpi) := \psi(\varpi^{\ell-1} y)`$, and the Pontryagin duality isomorphism $`M_n(\mathbb{F}_q) \xrightarrow{\sim} \widehat{K_\ell^{\ell-1}}`$, $`x \mapsto \phi_x`$, where $`\phi_x(I_n + \varpi^{\ell-1} Y) := \bar\psi(\mathop{\mathrm{tr}}(xY))`$.
1. An element $`x \in M_n(\mathbb{F}_q)`$ is *regular* if its minimal polynomial equals its characteristic polynomial.
2. A character $`\phi_x \in \widehat{K_\ell^{\ell-1}}`$ is *regular* if $`x`$ is regular.
3. An irreducible complex representation of $`\mathrm{GL}_n(\mathcal{O}_\ell)`$ is *regular* if its restriction to $`K_\ell^{\ell-1}`$ contains a regular character.

**Conjecture 1.3 (Parashar, arXiv:2611.35876).**
> Let $`n \ge 2`$ and $`\ell \ge 2`$. For every character $`\chi`$ of $`T`$, the principal series representation $`\mathop{\mathrm{Ind}}_B^{\mathrm{GL}_n(\mathcal{O}_\ell)} \chi`$ contains exactly one irreducible regular representation, and it occurs with multiplicity one.

---

## 2. Main Theorem

We prove Conjecture 1.3 in full generality—in fact, for every finite commutative local principal ideal ring $`\mathcal{O}_\ell`$ of length $`\ell \ge 2`$ (with no restrictions on $`p = \mathop{\mathrm{char}}(\mathbb{F}_q)`$, $`q`$, ramification, or equal vs. mixed characteristic)—by explicitly constructing the unique irreducible regular constituent $`\rho_\chi`$ as a monomial representation $`\mathop{\mathrm{Ind}}_H^G \mu_\chi`$ and showing that its dimension equals the exact dimension of the regular part $`I(\chi)_{\mathrm{reg}}`$.

**Theorem (Resolution of Conjecture 1.3).**
*Let $`\mathcal{O}_\ell`$ be a finite commutative local principal ideal ring of length $`\ell \ge 2`$ with maximal ideal $`(\varpi)`$ (so $`\varpi^{\ell-1} \neq 0`$, $`\varpi^\ell = 0`$) and residue field $`\mathbb{F}_q = \mathcal{O}_\ell/(\varpi)`$ (in particular, $`\mathcal{O}_\ell = \mathcal{O}/(\varpi^\ell)`$ for any non-Archimedean local field $`F`$). Let $`n \ge 2`$, let $`G = \mathrm{GL}_n(\mathcal{O}_\ell)`$, let $`B = TU \le G`$ be the upper-triangular Borel subgroup, and let $`\chi = \chi_1 \otimes \cdots \otimes \chi_n`$ be any character of $`T`$, inflated to $`B`$.*

1. *The principal series representation $`I(\chi) = \mathop{\mathrm{Ind}}_B^G \chi`$ contains a unique irreducible regular representation $`\rho_\chi`$, and $`\rho_\chi`$ occurs in $`I(\chi)`$ with multiplicity one.*
2. *Explicitly, fix an additive character $`\psi \colon \mathcal{O}_\ell \to \mathbb{C}^\times`$ non-trivial on $`\varpi^{\ell-1}\mathcal{O}_\ell`$, set $`m := \lfloor \ell/2 \rfloor`$, $`r := \ell - m = \lceil \ell/2 \rceil`$, $`K := K_\ell^m`$, and $`K^+ := K_\ell^r`$, let $`c_1, \dots, c_n \in \mathcal{O}_m := \mathcal{O}_\ell/(\varpi^m)`$ be uniquely defined by $`\chi_i(1 + \varpi^r y) = \psi(\varpi^r c_i y)`$ ($`y \in \mathcal{O}_m`$), let $`\tilde c_i \in \mathcal{O}_\ell`$ be arbitrary lifts of $`c_i`$, and set*

```math
\beta := \begin{pmatrix} c_1 & 1 & & \\ & c_2 & \ddots & \\ & & \ddots & 1 \\ & & & c_n \end{pmatrix} \in M_n(\mathcal{O}_m),
\qquad
\tilde\beta := \begin{pmatrix} \tilde c_1 & 1 & & \\ & \tilde c_2 & \ddots & \\ & & \ddots & 1 \\ & & & \tilde c_n \end{pmatrix} \in M_n(\mathcal{O}_\ell),
\qquad
A := \mathcal{O}_\ell[\tilde\beta].
```

*Define $`\psi_\beta \in \widehat{K^+}`$ by $`\psi_\beta(I_n + \varpi^r Y) := \psi(\varpi^r \mathop{\mathrm{tr}}(\beta Y))`$. Then $`H := A^\times (B \cap K) K^+`$ is a subgroup of $`G`$, the map $`\mu_\chi(bk) := \chi(b)\psi_\beta(k)`$ ($`b \in A^\times(B \cap K)`$, $`k \in K^+`$) is a well-defined one-dimensional character of $`H`$, and $`\rho_\chi \cong \mathop{\mathrm{Ind}}_H^G \mu_\chi`$.*
3. *Let $`s \in \{1, \dots, n\}`$ be the number of distinct characters among the restrictions $`\chi_1|_{1 + \varpi^{\ell-1}\mathcal{O}_\ell}, \dots, \chi_n|_{1 + \varpi^{\ell-1}\mathcal{O}_\ell}`$. Then*

```math
\dim \rho_\chi = q^{(\ell - 2)\binom{n}{2}} [\mathrm{GL}_n(\mathbb{F}_q) : \mathbb{F}_q[\bar\beta]^\times] = q^{(\ell - 1)\binom{n}{2} - (n - s)} \frac{\prod_{k=1}^n (q^k - 1)}{(q - 1)^s},
```

*where $`\bar\beta = \beta \bmod \varpi \in M_n(\mathbb{F}_q)`$. In particular, $`I(\chi)`$ is irreducible (and equals $`\rho_\chi`$) whenever $`s = n`$, i.e., whenever $`\chi_1, \dots, \chi_n`$ are pairwise distinct on $`1 + \varpi^{\ell-1}\mathcal{O}_\ell`$.*

---

## 3. Preliminaries and Notation

Let $`\mathcal{O}_\ell`$ be a finite commutative local ring with principal maximal ideal $`\mathfrak{m} = (\varpi)`$ of nilpotency index $`\ell \ge 2`$ ($`\varpi^{\ell-1} \neq 0`$, $`\varpi^\ell = 0`$) and residue field $`\mathcal{O}_\ell/\mathfrak{m} \cong \mathbb{F}_q`$. For $`1 \le k \le \ell`$, set $`\mathcal{O}_k := \mathcal{O}_\ell/(\varpi^k)`$.

### 3.1. Basic structure of $`\mathcal{O}_\ell`$ and congruence subgroups

Every nonzero element $`x \in \mathcal{O}_\ell`$ can be written as $`x = \varpi^j u`$ with $`0 \le j \le \ell - 1`$ and $`u \in \mathcal{O}_\ell^\times`$: taking $`j`$ maximal with $`x \in (\varpi^j)`$ gives $`u \notin (\varpi)`$, hence $`u \in \mathcal{O}_\ell^\times`$ since $`\mathcal{O}_\ell`$ is local. For each $`0 \le j \le \ell - 1`$, multiplication by $`\varpi^j`$ induces an $`\mathcal{O}_\ell`$-module isomorphism $`\mathcal{O}_{\ell-j} \xrightarrow{\sim} \varpi^j \mathcal{O}_\ell`$: indeed, if $`\varpi^j x = 0`$ with $`x \neq 0`$, writing $`x = \varpi^k u`$ ($`u \in \mathcal{O}_\ell^\times`$) yields $`\varpi^{j+k} = 0`$, so $`j+k \ge \ell`$ and hence $`x \in (\varpi^{\ell-j})`$. In particular, $`|\mathcal{O}_k| = q^k`$ and $`|\varpi^j \mathcal{O}_\ell| = q^{\ell - j}`$ for all $`0 \le j, k \le \ell`$, and every nonzero ideal of $`\mathcal{O}_\ell`$ contains the minimal nonzero ideal $`\varpi^{\ell-1}\mathcal{O}_\ell \cong \mathbb{F}_q`$.

For $`1 \le k \le \ell`$, let $`\pi_k \colon \mathrm{GL}_n(\mathcal{O}_\ell) \to \mathrm{GL}_n(\mathcal{O}_k)`$ denote entrywise reduction modulo $`\varpi^k`$.
- **Surjectivity of $`\pi_k`$:** Every $`g_k \in \mathrm{GL}_n(\mathcal{O}_k)`$ lifts entrywise to $`g \in M_n(\mathcal{O}_\ell)`$. Since $`\det(g) \bmod \varpi^k = \det(g_k) \in \mathcal{O}_k^\times`$, we have $`\det(g) \notin (\varpi)`$, so $`\det(g) \in \mathcal{O}_\ell^\times`$ and $`g \in \mathrm{GL}_n(\mathcal{O}_\ell)`$. The kernel is $`K_\ell^k = I_n + \varpi^k M_n(\mathcal{O}_\ell)`$ of cardinality $`|\varpi^k \mathcal{O}_\ell|^{n^2} = q^{(\ell-k)n^2}`$.
- **Surjectivity on $`B`$:** Similarly, $`\pi_k`$ maps $`B = B(\mathcal{O}_\ell)`$ surjectively onto $`B(\mathcal{O}_k)`$ (lift each upper-triangular entry arbitrarily; diagonal entries remain units) with kernel $`B \cap K_\ell^k = I_n + \varpi^k \mathfrak{b}(\mathcal{O}_\ell)`$ of cardinality $`q^{(\ell-k)\binom{n+1}{2}}`$, where $`\mathfrak{b}(R) \subseteq M_n(R)`$ denotes the subalgebra of upper-triangular matrices over a ring $`R`$.

In particular, taking $`k = 1`$ gives

```math
|G| = q^{(\ell - 1)n^2} |\mathrm{GL}_n(\mathbb{F}_q)|,
\qquad
|B| = q^{(\ell - 1)\binom{n+1}{2}} |B(\mathbb{F}_q)|,
\qquad
[G : B] = q^{(\ell - 1)\binom{n}{2}} \frac{|\mathrm{GL}_n(\mathbb{F}_q)|}{|B(\mathbb{F}_q)|},
```

since $`n^2 - \binom{n+1}{2} = \binom{n}{2}`$.

### 3.2. Pontryagin duality on $`K^+ = K_\ell^r`$

Since $`(\mathcal{O}_\ell, +)`$ is a finite abelian group and $`\varpi^{\ell-1}\mathcal{O}_\ell \neq 0`$, there exists an additive character $`\psi \colon \mathcal{O}_\ell \to \mathbb{C}^\times`$ such that $`\psi|_{\varpi^{\ell-1}\mathcal{O}_\ell} \neq \mathbf{1}`$. Define $`\bar\psi \colon \mathbb{F}_q \to \mathbb{C}^\times`$ by $`\bar\psi(y \bmod \varpi) := \psi(\varpi^{\ell-1} y)`$; this is a non-trivial additive character of $`\mathbb{F}_q`$.

Throughout the proof, fix

```math
m := \lfloor \ell/2 \rfloor \ge 1, \qquad r := \ell - m = \lceil \ell/2 \rceil \ge m,
```

and put $`K := K_\ell^m`$ and $`K^+ := K_\ell^r`$. Since $`\ell \ge 2`$, we have $`2r \ge \ell`$, $`r + m = \ell`$, and $`r \le \ell - 1`$, so

```math
N := K_\ell^{\ell-1} \subseteq K^+ \subseteq K \trianglelefteq G.
```

**Lemma 1 (Duality for $`K^+`$).**
1. *The subgroup $`K^+ = I_n + \varpi^r M_n(\mathcal{O}_\ell)`$ is an abelian normal subgroup of $`G`$, isomorphic to $`(M_n(\mathcal{O}_m), +)`$ via $`Y \bmod \varpi^m \mapsto I_n + \varpi^r Y`$.*
2. *For each $`\gamma \in M_n(\mathcal{O}_m)`$, the map*

```math
\psi_\gamma \colon K^+ \to \mathbb{C}^\times, \qquad \psi_\gamma(I_n + \varpi^r Y) := \psi\bigl(\varpi^r \mathop{\mathrm{tr}}(\gamma Y)\bigr)
```

*is a well-defined character of $`K^+`$, and $`\gamma \mapsto \psi_\gamma`$ is a group isomorphism $`M_n(\mathcal{O}_m) \xrightarrow{\sim} \widehat{K^+}`$.*
3. *For every $`g \in G`$ and $`\gamma \in M_n(\mathcal{O}_m)`$, the conjugated character $`\psi_\gamma^g(k) := \psi_\gamma(g^{-1} k g)`$ satisfies $`\psi_\gamma^g = \psi_{\pi_m(g) \gamma \pi_m(g)^{-1}}`$.*
4. *For every $`\gamma \in M_n(\mathcal{O}_m)`$, the restriction $`\psi_\gamma|_N`$ equals $`\phi_{\gamma \bmod \varpi}`$, where $`\phi_x(I_n + \varpi^{\ell-1} Z) := \bar\psi(\mathop{\mathrm{tr}}(x Z))`$ for $`x, Z \in M_n(\mathbb{F}_q)`$.*

*Proof.*
(1) For $`X, Y \in M_n(\mathcal{O}_\ell)`$, $`(I_n + \varpi^r X)(I_n + \varpi^r Y) = I_n + \varpi^r(X + Y) + \varpi^{2r} XY = I_n + \varpi^r(X + Y)`$ because $`2r \ge \ell`$. Since $`\varpi^r \mathcal{O}_\ell \cong \mathcal{O}_{\ell - r} = \mathcal{O}_m`$, the map $`Y \bmod \varpi^m \mapsto I_n + \varpi^r Y`$ is a group isomorphism $`(M_n(\mathcal{O}_m), +) \xrightarrow{\sim} K^+`$.

(2) Because $`r + m = \ell`$, the product $`\varpi^r \mathop{\mathrm{tr}}(\gamma Y) \in \mathcal{O}_\ell`$ depends only on $`\gamma \bmod \varpi^m`$ and $`Y \bmod \varpi^m`$, so $`\psi_\gamma`$ is a well-defined character of $`K^+`$ and $`\gamma \mapsto \psi_\gamma`$ is a group homomorphism $`M_n(\mathcal{O}_m) \to \widehat{K^+}`$. To see injectivity, suppose $`\psi_\gamma = \mathbf{1}`$. Fix $`1 \le i, j \le n`$ and suppose for contradiction that $`\gamma_{ij} \neq 0`$ in $`\mathcal{O}_m`$. Lifting $`\gamma_{ij}`$ to $`\mathcal{O}_\ell`$, write it as $`\varpi^k u`$ with $`0 \le k \le m - 1`$ and $`u \in \mathcal{O}_\ell^\times`$. For any $`z \in \mathcal{O}_\ell`$, testing $`Y = \varpi^{m-1-k} u^{-1} z E_{ji}`$ gives

```math
1 = \psi_\gamma(I_n + \varpi^r Y) = \psi(\varpi^r \gamma_{ij} \varpi^{m-1-k} u^{-1} z) = \psi(\varpi^{r+m-1} z) = \psi(\varpi^{\ell-1} z).
```

This contradicts $`\psi|_{\varpi^{\ell-1}\mathcal{O}_\ell} \neq \mathbf{1}`$. Hence $`\gamma = 0`$ in $`M_n(\mathcal{O}_m)`$. Since $`|M_n(\mathcal{O}_m)| = q^{mn^2} = |K^+| = |\widehat{K^+}|`$, the map is an isomorphism.

(3) For $`g \in G`$ and $`k = I_n + \varpi^r Y \in K^+`$, we have $`g^{-1} k g = I_n + \varpi^r(g^{-1} Y g)`$, so

```math
\psi_\gamma^g(k) = \psi\bigl(\varpi^r \mathop{\mathrm{tr}}(\gamma g^{-1} Y g)\bigr) = \psi\bigl(\varpi^r \mathop{\mathrm{tr}}(g \gamma g^{-1} Y)\bigr) = \psi_{\pi_m(g)\gamma\pi_m(g)^{-1}}(k),
```

again using $`r + m = \ell`$.

(4) For $`k = I_n + \varpi^{\ell-1} Z \in N`$, writing $`k = I_n + \varpi^r(\varpi^{\ell-1-r} Z)`$ (valid since $`r \le \ell - 1`$) yields $`\psi_\gamma(k) = \psi(\varpi^{\ell-1}\mathop{\mathrm{tr}}(\gamma Z)) = \bar\psi(\mathop{\mathrm{tr}}((\gamma \bmod \varpi) Z)) = \phi_{\gamma \bmod \varpi}(k)`$. $`\square`$

*(Remark on Definition 2.1: Any other non-trivial additive character $`\bar\psi'`$ of $`\mathbb{F}_q`$ has the form $`\bar\psi'(z) = \bar\psi(az)`$ for a unique $`a \in \mathbb{F}_q^\times`$, replacing $`\phi_x`$ by $`\phi_{ax}`$. Since $`ax`$ is regular iff $`x`$ is regular, Definition 2.1 is independent of the choice of $`\psi`$.)*

### 3.3. The canonical regular subrepresentation $`V_{\mathrm{reg}}`$

Let $`\mathcal{R} := \{\phi_x \in \widehat{N} : x \in M_n(\mathbb{F}_q) \text{ is regular}\}`$. By Lemma 1(3)–(4), for every $`g \in G`$ and $`x \in M_n(\mathbb{F}_q)`$ we have $`\phi_x^g = \phi_{\pi_1(g) x \pi_1(g)^{-1}}`$, so $`\mathcal{R}`$ is $`G`$-invariant.

For any finite-dimensional complex representation $`V`$ of $`G`$, since $`N`$ is a finite abelian normal subgroup of $`G`$, $`V`$ decomposes into $`N`$-isotypic subspaces $`V = \bigoplus_{\phi \in \widehat{N}} V_\phi`$, where $`V_\phi := \{v \in V : k \cdot v = \phi(k)v \text{ for all } k \in N\}`$. Define

```math
V_{\mathrm{reg}} := \bigoplus_{\phi \in \mathcal{R}} V_\phi,
\qquad
V_{\mathrm{non\text{-}reg}} := \bigoplus_{\phi \in \widehat{N} \setminus \mathcal{R}} V_\phi.
```

**Lemma 2 (Regular part functor).**
*For every finite-dimensional representation $`V`$ of $`G`$, both $`V_{\mathrm{reg}}`$ and $`V_{\mathrm{non\text{-}reg}}`$ are $`G`$-subrepresentations of $`V`$ with $`V = V_{\mathrm{reg}} \oplus V_{\mathrm{non\text{-}reg}}`$. If $`V \cong \bigoplus_{i=1}^t \pi_i`$ is a decomposition into irreducible representations of $`G`$, then*

```math
V_{\mathrm{reg}} \cong \bigoplus_{\substack{1 \le i \le t \\ \pi_i \text{ regular}}} \pi_i.
```

*Proof.* For any $`g \in G`$, $`\phi \in \widehat{N}`$, $`v \in V_\phi`$, and $`k \in N`$,

```math
k \cdot (g \cdot v) = g \cdot \bigl((g^{-1} k g) \cdot v\bigr) = \phi(g^{-1} k g)(g \cdot v) = \phi^g(k)(g \cdot v),
```

so $`g \cdot V_\phi = V_{\phi^g}`$. Because $`\mathcal{R}`$ and $`\widehat{N} \setminus \mathcal{R}`$ are $`G`$-invariant, both $`V_{\mathrm{reg}}`$ and $`V_{\mathrm{non\text{-}reg}}`$ are $`G`$-subrepresentations. For an irreducible representation $`\pi`$ of $`G`$, the $`G`$-module splitting $`\pi = \pi_{\mathrm{reg}} \oplus \pi_{\mathrm{non\text{-}reg}}`$ implies $`\pi_{\mathrm{reg}} = \pi`$ if $`\pi`$ is regular (as $`\pi_{\mathrm{reg}} \neq 0`$ by Definition 2.1(3)) and $`\pi_{\mathrm{reg}} = 0`$ otherwise. Taking direct sums yields the claim. $`\square`$

---

## 4. Matrix Rigidity and Centralizers

The proof rests on two elementary linear-algebra lemmas concerning the upper-triangular matrix

```math
\beta(c_1, \dots, c_n) := \mathop{\mathrm{diag}}(c_1, \dots, c_n) + \sum_{i=1}^{n-1} E_{i, i+1}
= \begin{pmatrix} c_1 & 1 & 0 & \cdots & 0 \\ 0 & c_2 & 1 & \cdots & 0 \\ \vdots & & \ddots & \ddots & \vdots \\ 0 & \cdots & 0 & c_{n-1} & 1 \\ 0 & \cdots & 0 & 0 & c_n \end{pmatrix}.
```

**Lemma 3 (Upper-Triangular Rigidity).**
*Let $`R`$ be any commutative ring with $`1`$, let $`c_1, \dots, c_n \in R`$, and set $`\beta := \beta(c_1, \dots, c_n) \in M_n(R)`$.*
1. *If $`x \in M_n(R)`$ satisfies $`\beta x = x M`$ for some upper-triangular matrix $`M \in \mathfrak{b}(R)`$ with diagonal entries $`M_{kk} = c_k`$ ($`1 \le k \le n`$), then $`x \in \mathfrak{b}(R)`$.*
2. *If $`X \in M_n(R)`$ is such that the commutator $`[X, \beta] = X\beta - \beta X`$ is strictly upper triangular (i.e., $`[X, \beta]_{ij} = 0`$ for all $`1 \le j \le i \le n`$), then $`X \in \mathfrak{b}(R)`$.*

*Proof.*
(1) Equating the $`(i, k)`$-entries of $`\beta x = x M`$ for $`1 \le i \le n - 1`$ and $`1 \le k \le n`$ gives

```math
c_i x_{ik} + x_{i+1, k} = (\beta x)_{ik} = (x M)_{ik} = \sum_{j=1}^k x_{ij} M_{jk} = c_k x_{ik} + \sum_{j=1}^{k-1} x_{ij} M_{jk},
```

so

```math
x_{i+1, k} = (c_k - c_i) x_{ik} + \sum_{j=1}^{k-1} x_{ij} M_{jk} \qquad (1 \le i \le n - 1,\ 1 \le k \le n). \tag{1}
```

We prove by induction on $`k = 1, 2, \dots, n - 1`$ that $`x_{ik} = 0`$ for all $`i > k`$. Assume that for every $`1 \le j \le k - 1`$ and every $`i > j`$, we have $`x_{ij} = 0`$ (vacuous for $`k = 1`$). Then for every $`i \ge k`$ and $`1 \le j \le k - 1`$, we have $`i > j`$ and hence $`x_{ij} = 0`$, so (1) simplifies to

```math
x_{i+1, k} = (c_k - c_i) x_{ik} \qquad (k \le i \le n - 1).
```

Taking $`i = k`$ gives $`x_{k+1, k} = (c_k - c_k) x_{kk} = 0`$. Inductively, for $`i = k+1, \dots, n-1`$, $`x_{ik} = 0`$ implies $`x_{i+1, k} = (c_k - c_i)\cdot 0 = 0`$. Thus $`x_{ik} = 0`$ for all $`i > k`$, completing the induction and proving $`x \in \mathfrak{b}(R)`$.

(2) Write $`S := X\beta - \beta X`$. Setting $`X_{i, 0} := 0`$ and $`X_{n+1, j} := 0`$, direct calculation gives

```math
S_{ij} = (c_j X_{ij} + X_{i, j-1}) - (c_i X_{ij} + X_{i+1, j}) = (c_j - c_i) X_{ij} + X_{i, j-1} - X_{i+1, j}.
```

By hypothesis $`S_{ij} = 0`$ for all $`1 \le j \le i \le n`$, so

```math
X_{i+1, j} = (c_j - c_i) X_{ij} + X_{i, j-1} \qquad (1 \le j \le i \le n - 1). \tag{2}
```

We prove by induction on $`j = 1, 2, \dots, n - 1`$ that $`X_{ij} = 0`$ for all $`i > j`$. Assume $`X_{i, j-1} = 0`$ for all $`i \ge j`$ (true for $`j = 1`$ since $`X_{i, 0} = 0`$). Taking $`i = j`$ in (2) yields $`X_{j+1, j} = (c_j - c_j) X_{jj} + X_{j, j-1} = 0`$. Inductively for $`i = j+1, \dots, n-1`$, $`X_{ij} = 0`$ and $`X_{i, j-1} = 0`$ yield $`X_{i+1, j} = 0`$. Thus $`X_{ij} = 0`$ for all $`i > j`$, i.e., $`X \in \mathfrak{b}(R)`$. $`\square`$

*(Remark: Part (2) can also be deduced directly from Part (1) over the ring of dual numbers $`R[\varepsilon]/(\varepsilon^2)`$ by setting $`x = I_n + \varepsilon X`$ and $`M = \beta - \varepsilon [X, \beta]`$.)*

**Lemma 4 (Cyclic Vector, Regularity, and Centralizer of $`\beta`$).**
*Let $`1 \le m < \ell`$, let $`c_1, \dots, c_n \in \mathcal{O}_m`$ with lifts $`\tilde c_1, \dots, \tilde c_n \in \mathcal{O}_\ell`$ and mod-$`\varpi`$ reductions $`\bar c_i := c_i \bmod \varpi \in \mathbb{F}_q`$. Put $`\beta := \beta(c_1, \dots, c_n) \in M_n(\mathcal{O}_m)`$, $`\tilde\beta := \beta(\tilde c_1, \dots, \tilde c_n) \in M_n(\mathcal{O}_\ell)`$, $`\bar\beta := \beta(\bar c_1, \dots, \bar c_n) \in M_n(\mathbb{F}_q)`$, and $`A := \mathcal{O}_\ell[\tilde\beta] \subseteq M_n(\mathcal{O}_\ell)`$.*
1. *The vectors $`e_n, \beta e_n, \dots, \beta^{n-1} e_n`$ form an $`\mathcal{O}_m`$-basis of $`\mathcal{O}_m^n`$. Likewise $`e_n, \bar\beta e_n, \dots, \bar\beta^{n-1} e_n`$ form an $`\mathbb{F}_q`$-basis of $`\mathbb{F}_q^n`$, and $`\bar\beta \in M_n(\mathbb{F}_q)`$ is regular.*
2. *We have $`C_{M_n(\mathcal{O}_m)}(\beta) = \mathcal{O}_m[\beta]`$, $`C_{\mathrm{GL}_n(\mathcal{O}_m)}(\beta) = \mathcal{O}_m[\beta]^\times`$, $`C_{\mathrm{GL}_n(\mathbb{F}_q)}(\bar\beta) = \mathbb{F}_q[\bar\beta]^\times`$, and*

```math
|\mathcal{O}_m[\beta]^\times| = q^{(m - 1)n} |\mathbb{F}_q[\bar\beta]^\times|.
```

3. *We have $`A^\times \subseteq B(\mathcal{O}_\ell)`$ and $`\pi_m(A^\times) = \mathcal{O}_m[\beta]^\times`$.*

*Proof.*
(1) Since $`\beta e_1 = c_1 e_1`$ and $`\beta e_j = e_{j-1} + c_j e_j`$ for $`2 \le j \le n`$, an immediate induction on $`k = 0, 1, \dots, n - 1`$ shows that

```math
\beta^k e_n \in e_{n - k} + \mathop{\mathrm{span}}_{\mathcal{O}_m}(e_{n-k+1}, \dots, e_n).
```

Thus the $`n \times n`$ matrix $`P = [e_n, \beta e_n, \dots, \beta^{n-1} e_n]`$ has $`1`$'s on the anti-diagonal ($`i + j = n + 1`$) and $`0`$'s strictly above it ($`i + j < n + 1`$), so $`\det(P) = (-1)^{\binom{n}{2}} \in \mathcal{O}_m^\times`$. Hence $`\{e_n, \beta e_n, \dots, \beta^{n-1} e_n\}`$ is an $`\mathcal{O}_m`$-basis of $`\mathcal{O}_m^n`$. Reducing modulo $`\varpi`$ shows that $`\{e_n, \bar\beta e_n, \dots, \bar\beta^{n-1} e_n\}`$ is an $`\mathbb{F}_q`$-basis of $`\mathbb{F}_q^n`$. If a polynomial $`f(t) \in \mathbb{F}_q[t]`$ of degree $`< n`$ satisfies $`f(\bar\beta) = 0`$, then $`f(\bar\beta) e_n = 0`$ forces $`f = 0`$; hence $`\deg(\min_{\bar\beta}) = n = \deg(\chi_{\bar\beta})`$, so $`\min_{\bar\beta} = \chi_{\bar\beta}`$ and $`\bar\beta`$ is regular.

(2) Clearly $`\mathcal{O}_m[\beta] \subseteq C_{M_n(\mathcal{O}_m)}(\beta)`$. Conversely, let $`X \in C_{M_n(\mathcal{O}_m)}(\beta)`$. By (1), there exist $`a_0, \dots, a_{n-1} \in \mathcal{O}_m`$ such that $`X e_n = \sum_{j=0}^{n-1} a_j \beta^j e_n`$. Putting $`p(t) := \sum_{j=0}^{n-1} a_j t^j \in \mathcal{O}_m[t]`$, for every $`0 \le k \le n - 1`$ we have

```math
X(\beta^k e_n) = \beta^k (X e_n) = \beta^k p(\beta) e_n = p(\beta)(\beta^k e_n).
```

Since $`\{\beta^k e_n\}_{k=0}^{n-1}`$ is an $`\mathcal{O}_m`$-basis of $`\mathcal{O}_m^n`$, it follows that $`X = p(\beta) \in \mathcal{O}_m[\beta]`$. Therefore $`C_{M_n(\mathcal{O}_m)}(\beta) = \mathcal{O}_m[\beta]`$. If $`X \in C_{\mathrm{GL}_n(\mathcal{O}_m)}(\beta)`$, then $`X^{-1}`$ also commutes with $`\beta`$, so both $`X`$ and $`X^{-1}`$ lie in $`\mathcal{O}_m[\beta]`$, giving $`C_{\mathrm{GL}_n(\mathcal{O}_m)}(\beta) = \mathcal{O}_m[\beta]^\times`$. The case $`m = 1`$ gives $`C_{\mathrm{GL}_n(\mathbb{F}_q)}(\bar\beta) = \mathbb{F}_q[\bar\beta]^\times`$.

Next, $`\{I_n, \beta, \dots, \beta^{n-1}\}`$ spans $`\mathcal{O}_m[\beta]`$ over $`\mathcal{O}_m`$ by the Cayley–Hamilton theorem over the commutative ring $`\mathcal{O}_m`$, and is $`\mathcal{O}_m`$-linearly independent because evaluating a linear combination at $`e_n`$ yields the basis $`\{e_n, \beta e_n, \dots, \beta^{n-1} e_n\}`$. Thus $`\mathcal{O}_m[\beta] \cong \mathcal{O}_m^n`$ as an $`\mathcal{O}_m`$-module, and reduction modulo $`\varpi`$ is a surjective ring homomorphism $`\rho \colon \mathcal{O}_m[\beta] \twoheadrightarrow \mathbb{F}_q[\bar\beta]`$ with kernel $`\varpi \mathcal{O}_m[\beta]`$ of cardinality $`|\varpi \mathcal{O}_m|^n = q^{(m-1)n}`$. An element $`u \in \mathcal{O}_m[\beta]`$ belongs to $`\mathcal{O}_m[\beta]^\times`$ if and only if $`\rho(u) \in \mathbb{F}_q[\bar\beta]^\times`$: necessity is immediate, and conversely if $`\rho(u) \in \mathbb{F}_q[\bar\beta]^\times`$, pick $`v \in \mathcal{O}_m[\beta]`$ with $`\rho(v) = \rho(u)^{-1}`$; then $`uv = I_n - w`$ with $`w \in \varpi \mathcal{O}_m[\beta]`$, so $`w^m = 0`$ and $`u \cdot (v \sum_{j=0}^{m-1} w^j) = I_n`$ in $`\mathcal{O}_m[\beta]`$. Therefore $`\mathcal{O}_m[\beta]^\times = \rho^{-1}(\mathbb{F}_q[\bar\beta]^\times)`$, giving $`|\mathcal{O}_m[\beta]^\times| = q^{(m-1)n} |\mathbb{F}_q[\bar\beta]^\times|`$.

(3) Since $`\tilde\beta \in \mathfrak{b}(\mathcal{O}_\ell)`$ and $`\mathfrak{b}(\mathcal{O}_\ell)`$ is a subalgebra of $`M_n(\mathcal{O}_\ell)`$, we have $`A = \mathcal{O}_\ell[\tilde\beta] \subseteq \mathfrak{b}(\mathcal{O}_\ell)`$, and hence $`A^\times \subseteq \mathrm{GL}_n(\mathcal{O}_\ell) \cap \mathfrak{b}(\mathcal{O}_\ell) = B(\mathcal{O}_\ell)`$. Reduction modulo $`\varpi^m`$ defines a surjective ring homomorphism $`A \twoheadrightarrow \mathcal{O}_m[\beta]`$ with nilpotent kernel $`\varpi^m A`$ (as $`(\varpi^m A)^\ell = 0`$). By the exact same lifting-of-units argument as in (2), an element $`a \in A`$ lies in $`A^\times`$ if and only if $`a \bmod \varpi^m \in \mathcal{O}_m[\beta]^\times`$. Hence $`\pi_m(A^\times) = \mathcal{O}_m[\beta]^\times`$. $`\square`$

---

## 5. Dimension of the Regular Part $`I(\chi)_{\mathrm{reg}}`$

Given $`\chi = \chi_1 \otimes \cdots \otimes \chi_n`$, let $`c_1, \dots, c_n \in \mathcal{O}_m`$ be uniquely determined by

```math
\chi_i(1 + \varpi^r y) = \psi(\varpi^r c_i y) \qquad (y \in \mathcal{O}_m,\ 1 \le i \le n). \tag{3}
```

Such $`c_i`$ exist and are unique by Lemma 1(2) for $`n = 1`$ (since $`y \mapsto 1 + \varpi^r y`$ is an isomorphism $`(\mathcal{O}_m, +) \xrightarrow{\sim} 1 + \varpi^r \mathcal{O}_\ell`$). Setting $`\bar c_i := c_i \bmod \varpi \in \mathbb{F}_q`$ and evaluating (3) at $`y = \varpi^{m-1} z`$ (using $`r + m - 1 = \ell - 1`$) yields

```math
\chi_i(1 + \varpi^{\ell-1} z) = \psi(\varpi^{\ell-1} c_i z) = \bar\psi(\bar c_i (z \bmod \varpi)) \qquad (z \in \mathcal{O}_\ell,\ 1 \le i \le n). \tag{4}
```

As in Lemma 4, put $`\beta := \beta(c_1, \dots, c_n) \in M_n(\mathcal{O}_m)`$ and $`\bar\beta := \beta(\bar c_1, \dots, \bar c_n) \in M_n(\mathbb{F}_q)`$.

**Proposition 5 (Regular upper-triangular matrices with fixed diagonal).**
*Let*

```math
\mathcal{U}_{\mathrm{reg}}(\bar c_1, \dots, \bar c_n) := \bigl\{ M \in \mathfrak{b}(\mathbb{F}_q) : M \text{ is regular and } M_{ii} = \bar c_i \text{ for all } 1 \le i \le n \bigr\}.
```

*Then $`B(\mathbb{F}_q)`$ acts transitively by conjugation on $`\mathcal{U}_{\mathrm{reg}}(\bar c_1, \dots, \bar c_n)`$, and the stabilizer of $`\bar\beta`$ is $`\mathbb{F}_q[\bar\beta]^\times`$. Consequently,*

```math
\bigl|\mathcal{U}_{\mathrm{reg}}(\bar c_1, \dots, \bar c_n)\bigr| = \frac{|B(\mathbb{F}_q)|}{|\mathbb{F}_q[\bar\beta]^\times|}.
```

*Proof.* By Lemma 4(1), $`\bar\beta \in \mathcal{U}_{\mathrm{reg}}(\bar c_1, \dots, \bar c_n)`$. Conjugation by $`b \in B(\mathbb{F}_q)`$ preserves upper triangularity, diagonal entries, and regularity, so $`B(\mathbb{F}_q)`$ acts on $`\mathcal{U}_{\mathrm{reg}}(\bar c_1, \dots, \bar c_n)`$.

For transitivity, let $`M \in \mathcal{U}_{\mathrm{reg}}(\bar c_1, \dots, \bar c_n)`$. Since $`M`$ is upper triangular with diagonal $`(\bar c_1, \dots, \bar c_n)`$, its characteristic polynomial is $`\chi_M(t) = \prod_{i=1}^n (t - \bar c_i) = \chi_{\bar\beta}(t) \in \mathbb{F}_q[t]`$. Because $`M`$ is regular over the field $`\mathbb{F}_q`$, its invariant factors over $`\mathbb{F}_q[t]`$ reduce to the single invariant factor $`\chi_M(t)`$ (rational canonical form), so $`M`$ is $`\mathrm{GL}_n(\mathbb{F}_q)`$-conjugate to the companion matrix of $`\chi_M(t)`$. Since $`\bar\beta`$ is also regular with the same characteristic polynomial $`\chi_{\bar\beta}(t) = \chi_M(t)`$, there exists $`x \in \mathrm{GL}_n(\mathbb{F}_q)`$ such that $`x^{-1} \bar\beta x = M`$, i.e., $`\bar\beta x = x M`$. By Lemma 3(1) over $`R = \mathbb{F}_q`$, we have $`x \in \mathrm{GL}_n(\mathbb{F}_q) \cap \mathfrak{b}(\mathbb{F}_q) = B(\mathbb{F}_q)`$. Hence $`B(\mathbb{F}_q)`$ acts transitively.

Finally, by Lemma 4(2) we have $`C_{\mathrm{GL}_n(\mathbb{F}_q)}(\bar\beta) = \mathbb{F}_q[\bar\beta]^\times`$, and since $`\bar\beta \in \mathfrak{b}(\mathbb{F}_q)`$ implies $`\mathbb{F}_q[\bar\beta]^\times \subseteq B(\mathbb{F}_q)`$, the stabilizer of $`\bar\beta`$ in $`B(\mathbb{F}_q)`$ is $`\mathbb{F}_q[\bar\beta]^\times`$. The Orbit–Stabilizer Theorem yields the stated cardinality. $`\square`$

**Proposition 6 (Exact dimension of $`I(\chi)_{\mathrm{reg}}`$).**

```math
\dim I(\chi)_{\mathrm{reg}} = q^{(\ell - 2)\binom{n}{2}} \frac{|\mathrm{GL}_n(\mathbb{F}_q)|}{|\mathbb{F}_q[\bar\beta]^\times|}.
```

*Proof.* Restrict $`I(\chi) = \mathop{\mathrm{Ind}}_B^G \chi`$ to the abelian normal subgroup $`N = K_\ell^{\ell-1} \trianglelefteq G`$. By Mackey's restriction theorem,

```math
\mathop{\mathrm{Res}}_N^G I(\chi) \cong \bigoplus_{g \in [N \backslash G / B]} \sigma_g, \qquad \sigma_g := \mathop{\mathrm{Ind}}_{N \cap g B g^{-1}}^N \bigl(\chi^g|_{N \cap g B g^{-1}}\bigr).
```

Since $`N \trianglelefteq G`$, we have $`N g B = g (B N)`$, so $`|N \backslash G / B| = [G : BN]`$. Using $`|N| = q^{n^2}`$ and $`|B \cap N| = q^{\binom{n+1}{2}}`$ (Section 3.1), we obtain $`[BN : B] = [N : B \cap N] = q^{\binom{n}{2}}`$ and therefore

```math
[G : BN] = \frac{[G : B]}{[N : B \cap N]} = q^{(\ell - 2)\binom{n}{2}} \frac{|\mathrm{GL}_n(\mathbb{F}_q)|}{|B(\mathbb{F}_q)|}.
```

For each $`g \in G`$ and each character $`\phi \in \widehat{N}`$, Frobenius reciprocity on the abelian group $`N`$ gives (since $`N \cap g B g^{-1} = g (B \cap N) g^{-1}`$ and $`\chi^g(g h g^{-1}) = \chi(h)`$ for $`h \in B \cap N`$)

```math
\langle \phi, \sigma_g \rangle_N = \bigl\langle \phi|_{g(B \cap N)g^{-1}},\ \chi^g|_{g(B \cap N)g^{-1}} \bigr\rangle_{g(B \cap N)g^{-1}} = \bigl\langle \phi^{g^{-1}}|_{B \cap N},\ \chi|_{B \cap N} \bigr\rangle_{B \cap N} \in \{0, 1\}.
```

Because $`\mathcal{R} \subseteq \widehat{N}`$ is $`G`$-invariant, the bijection $`\phi \mapsto \phi^{g^{-1}}`$ of $`\mathcal{R}`$ onto itself shows that every summand $`\sigma_g`$ has the same regular-part dimension:

```math
\dim (\sigma_g)_{\mathrm{reg}} = \sum_{\phi \in \mathcal{R}} \langle \phi, \sigma_g \rangle_N = \#\bigl\{ \phi_M \in \mathcal{R} : \phi_M|_{B \cap N} = \chi|_{B \cap N} \bigr\}.
```

For $`M \in M_n(\mathbb{F}_q)`$ and $`I_n + \varpi^{\ell-1} Y \in B \cap N`$ (so $`Y \in \mathfrak{b}(\mathbb{F}_q)`$), (4) gives

```math
\phi_M(I_n + \varpi^{\ell-1} Y) = \bar\psi(\mathop{\mathrm{tr}}(MY)),
\qquad
\chi(I_n + \varpi^{\ell-1} Y) = \prod_{i=1}^n \chi_i(1 + \varpi^{\ell-1} Y_{ii}) = \bar\psi\bigl(\sum_{i=1}^n \bar c_i Y_{ii}\bigr).
```

Since $`\bar\psi \in \widehat{\mathbb{F}_q}`$ is non-trivial, the $`\mathbb{F}_q`$-linear functional $`Y \mapsto \mathop{\mathrm{tr}}(MY) - \sum_{i=1}^n \bar c_i Y_{ii}`$ on $`\mathfrak{b}(\mathbb{F}_q)`$ lies in $`\ker(\bar\psi)`$ for all $`Y \in \mathfrak{b}(\mathbb{F}_q)`$ if and only if it is identically zero. Evaluating at $`Y = E_{ji}`$ ($`1 \le j < i \le n`$) gives $`M_{ij} = \mathop{\mathrm{tr}}(M E_{ji}) = 0`$ (so $`M \in \mathfrak{b}(\mathbb{F}_q)`$), and evaluating at $`Y = E_{ii}`$ ($`1 \le i \le n`$) gives $`M_{ii} = \bar c_i`$. Thus

```math
\bigl\{ \phi_M \in \mathcal{R} : \phi_M|_{B \cap N} = \chi|_{B \cap N} \bigr\} = \bigl\{ \phi_M : M \in \mathcal{U}_{\mathrm{reg}}(\bar c_1, \dots, \bar c_n) \bigr\}.
```

Summing over all $`[G : BN]`$ double cosets and applying Proposition 5 yields

```math
\dim I(\chi)_{\mathrm{reg}} = [G : BN] \cdot \bigl|\mathcal{U}_{\mathrm{reg}}(\bar c_1, \dots, \bar c_n)\bigr| = q^{(\ell - 2)\binom{n}{2}} \frac{|\mathrm{GL}_n(\mathbb{F}_q)|}{|B(\mathbb{F}_q)|} \cdot \frac{|B(\mathbb{F}_q)|}{|\mathbb{F}_q[\bar\beta]^\times|} = q^{(\ell - 2)\binom{n}{2}} \frac{|\mathrm{GL}_n(\mathbb{F}_q)|}{|\mathbb{F}_q[\bar\beta]^\times|}. \qquad \square
```

---

## 6. Explicit Construction and Irreducibility of $`\rho_\chi`$

Keep the notation $`m = \lfloor \ell/2 \rfloor`$, $`r = \ell - m = \lceil \ell/2 \rceil`$, $`K = K_\ell^m`$, $`K^+ = K_\ell^r`$, $`c_i \in \mathcal{O}_m`$, $`\tilde c_i \in \mathcal{O}_\ell`$, $`\beta = \beta(c_1, \dots, c_n) \in M_n(\mathcal{O}_m)`$, $`\tilde\beta = \beta(\tilde c_1, \dots, \tilde c_n) \in M_n(\mathcal{O}_\ell)`$, and $`A = \mathcal{O}_\ell[\tilde\beta]`$. Let $`I_G(\psi_\beta) := \{g \in G : \psi_\beta^g = \psi_\beta\}`$ be the inertia group of $`\psi_\beta \in \widehat{K^+}`$ in $`G`$.

**Lemma 7 (Inertia group, polarization subgroup $`H`$, and character $`\mu_\chi`$).**
1. *$`I_G(\psi_\beta) = A^\times K`$, and $`I_G(\psi_\beta) \cap B = A^\times (B \cap K)`$.*
2. *$`H := (I_G(\psi_\beta) \cap B) K^+ = A^\times (B \cap K) K^+`$ is a subgroup of $`I_G(\psi_\beta)`$ satisfying $`H \cap B = A^\times (B \cap K)`$, $`H \cdot K = I_G(\psi_\beta)`$, and $`H \cap K = (B \cap K) K^+ =: P`$.*
3. *The formula*

```math
\mu_\chi(b k) := \chi(b)\, \psi_\beta(k) \qquad \bigl(b \in I_G(\psi_\beta) \cap B,\ k \in K^+\bigr)
```

*defines a well-defined one-dimensional character $`\mu_\chi \colon H \to \mathbb{C}^\times`$ such that $`\mu_\chi|_{H \cap B} = \chi|_{H \cap B}`$ and $`\mu_\chi|_{K^+} = \psi_\beta`$.*

*Proof.*
(1) By Lemma 1(3) and Lemma 4(2)–(3), $`g \in I_G(\psi_\beta)`$ if and only if $`\pi_m(g) \in C_{\mathrm{GL}_n(\mathcal{O}_m)}(\beta) = \mathcal{O}_m[\beta]^\times = \pi_m(A^\times)`$. Since $`\ker(\pi_m) = K`$, this yields $`I_G(\psi_\beta) = A^\times K`$. Because $`A^\times \subseteq B`$ (Lemma 4(3)), for any $`a \in A^\times`$ and $`k \in K`$ we have $`ak \in B \iff k = a^{-1}(ak) \in B \cap K`$, so $`I_G(\psi_\beta) \cap B = A^\times (B \cap K)`$.

(2) Since $`K^+ \trianglelefteq G`$ and $`K^+ \subseteq K \subseteq I_G(\psi_\beta)`$, the product $`H = (I_G(\psi_\beta) \cap B) K^+`$ is a subgroup of $`I_G(\psi_\beta)`$. Because $`K^+ \subseteq K`$, any $`h = b k^+ \in H \cap B`$ ($`b \in I_G(\psi_\beta) \cap B`$, $`k^+ \in K^+`$) satisfies $`k^+ = b^{-1} h \in B \cap K^+ \subseteq B \cap K`$, so $`h \in A^\times (B \cap K)`$, proving $`H \cap B = A^\times (B \cap K)`$. Similarly, $`H \cdot K = A^\times (B \cap K) K^+ K = A^\times K = I_G(\psi_\beta)`$, and if $`a b k^+ \in H \cap K`$ ($`a \in A^\times`$, $`b \in B \cap K`$, $`k^+ \in K^+`$), then $`a \in A^\times \cap K \subseteq B \cap K`$ (as $`A^\times \subseteq B`$), giving $`H \cap K = (B \cap K) K^+ = P`$.

(3) First check agreement on $`(I_G(\psi_\beta) \cap B) \cap K^+ = B \cap K^+`$. Any element of $`B \cap K^+`$ has the form $`y = I_n + \varpi^r Y`$ with $`Y \in \mathfrak{b}(\mathcal{O}_m)`$. Since both $`\beta`$ and $`Y`$ are upper triangular, $`\mathop{\mathrm{tr}}(\beta Y) = \sum_{i=1}^n c_i Y_{ii}`$ in $`\mathcal{O}_m`$, and hence by (3),

```math
\psi_\beta(y) = \psi\bigl(\varpi^r \sum_{i=1}^n c_i Y_{ii}\bigr) = \prod_{i=1}^n \chi_i(1 + \varpi^r Y_{ii}) = \chi(y).
```

Therefore, if $`b_1 k_1 = b_2 k_2`$ with $`b_i \in I_G(\psi_\beta) \cap B`$ and $`k_i \in K^+`$, then $`b_2^{-1} b_1 = k_2 k_1^{-1} \in B \cap K^+`$, so $`\chi(b_2^{-1} b_1) = \psi_\beta(k_2 k_1^{-1})`$ and hence $`\chi(b_1)\psi_\beta(k_1) = \chi(b_2)\psi_\beta(k_2)`$. Thus $`\mu_\chi`$ is well defined.

For multiplicativity, let $`b_1, b_2 \in I_G(\psi_\beta) \cap B`$ and $`k_1, k_2 \in K^+`$. Then $`(b_1 k_1)(b_2 k_2) = (b_1 b_2)\bigl((b_2^{-1} k_1 b_2) k_2\bigr)`$ with $`b_1 b_2 \in I_G(\psi_\beta) \cap B`$ and $`(b_2^{-1} k_1 b_2) k_2 \in K^+`$. Since $`b_2 \in I_G(\psi_\beta)`$, we have $`\psi_\beta(b_2^{-1} k_1 b_2) = \psi_\beta(k_1)`$, so

```math
\mu_\chi\bigl((b_1 k_1)(b_2 k_2)\bigr) = \chi(b_1 b_2)\, \psi_\beta(b_2^{-1} k_1 b_2)\, \psi_\beta(k_2) = \chi(b_1)\psi_\beta(k_1)\,\chi(b_2)\psi_\beta(k_2) = \mu_\chi(b_1 k_1)\,\mu_\chi(b_2 k_2).
```

Finally, $`\mu_\chi|_{H \cap B} = \chi|_{H \cap B}`$ and $`\mu_\chi|_{K^+} = \psi_\beta`$ are immediate from the definition. $`\square`$

**Proposition 8 (Irreducibility on the inertia group).**
*The induced representation $`\eta_\chi := \mathop{\mathrm{Ind}}_H^{I_G(\psi_\beta)} \mu_\chi`$ is an irreducible representation of $`I_G(\psi_\beta)`$ on which $`K^+`$ acts by the scalar character $`\psi_\beta`$. Its dimension is*

```math
\dim \eta_\chi = [I_G(\psi_\beta) : H] = \begin{cases} 1, & \text{if } \ell = 2m \text{ is even}, \\ q^{\binom{n}{2}}, & \text{if } \ell = 2m + 1 \text{ is odd}. \end{cases}
```

*Proof.* First verify the scalar action of $`K^+`$ on $`\eta_\chi`$. In the standard model $`\eta_\chi = \{f \colon I_G(\psi_\beta) \to \mathbb{C} : f(yh) = \mu_\chi(h)^{-1} f(y) \text{ for all } y \in I_G(\psi_\beta),\ h \in H\}`$, for every $`k \in K^+`$ and $`y \in I_G(\psi_\beta)`$ we have $`y^{-1} k^{-1} y \in K^+ \subseteq H`$, and because $`y \in I_G(\psi_\beta)`$ stabilizes $`\psi_\beta`$,

```math
(k \cdot f)(y) = f(k^{-1} y) = f\bigl(y(y^{-1} k^{-1} y)\bigr) = \mu_\chi(y^{-1} k^{-1} y)^{-1} f(y) = \psi_\beta(y^{-1} k y) f(y) = \psi_\beta(k) f(y).
```

Thus $`K^+`$ acts on $`\eta_\chi`$ by the scalar character $`\psi_\beta`$.

We now prove irreducibility and compute $`[I_G(\psi_\beta) : H]`$ by considering the parity of $`\ell`$.

**Case 1: $`\ell = 2m`$ is even.**
Then $`r = m`$, so $`K^+ = K`$. Hence $`H = A^\times (B \cap K) K = A^\times K = I_G(\psi_\beta)`$, so $`[I_G(\psi_\beta) : H] = 1`$ and $`\eta_\chi = \mu_\chi`$ is one-dimensional, hence irreducible.

**Case 2: $`\ell = 2m + 1`$ is odd ($`m \ge 1`$, $`r = m + 1`$).**
Since $`I_G(\psi_\beta) = H \cdot K`$ and $`H \cap K = P = (B \cap K) K^+`$ (Lemma 7(2)), there is a single $`(K, H)`$-double coset in $`I_G(\psi_\beta)`$, so Mackey's restriction theorem gives

```math
\mathop{\mathrm{Res}}_K^{I_G(\psi_\beta)} \eta_\chi \cong \mathop{\mathrm{Ind}}_P^K (\mu_\chi|_P), \qquad [I_G(\psi_\beta) : H] = [K : P].
```

Because $`2m \ge m + 1`$ (as $`m \ge 1`$), for $`X, Y \in M_n(\mathcal{O}_\ell)`$ we have $`(I_n + \varpi^m X)(I_n + \varpi^m Y) \equiv I_n + \varpi^m(X + Y) \pmod{\varpi^{m+1}}`$. Hence the map

```math
\varphi \colon K \to (M_n(\mathbb{F}_q), +), \qquad I_n + \varpi^m X \mapsto X \bmod \varpi,
```

is a surjective group homomorphism with $`\ker(\varphi) = K^+`$. We claim that $`P = \varphi^{-1}(\mathfrak{b}(\mathbb{F}_q))`$. Clearly $`\varphi(B \cap K) \subseteq \mathfrak{b}(\mathbb{F}_q)`$ and $`\varphi(K^+) = 0`$, so $`P \subseteq \varphi^{-1}(\mathfrak{b}(\mathbb{F}_q))`$. Conversely, if $`k = I_n + \varpi^m X \in K`$ has $`X \bmod \varpi \in \mathfrak{b}(\mathbb{F}_q)`$, write $`X = X_+ + X_-`$ with $`X_+ \in \mathfrak{b}(\mathcal{O}_\ell)`$ and $`X_-`$ strictly lower triangular. Then $`X_- \in \varpi M_n(\mathcal{O}_\ell)`$, so $`\varpi^m X_- \in \varpi^{m+1} M_n(\mathcal{O}_\ell)`$. Putting $`b := I_n + \varpi^m X_+ \in B \cap K`$, we have $`b^{-1} k = I_n + b^{-1}(\varpi^m X_-) \in I_n + \varpi^{m+1} M_n(\mathcal{O}_\ell) = K^+`$, so $`k = b(b^{-1} k) \in (B \cap K) K^+ = P`$.

In particular, since $`K/K^+ \cong (M_n(\mathbb{F}_q), +)`$ is abelian, $`P = \varphi^{-1}(\mathfrak{b}(\mathbb{F}_q))`$ is a **normal** subgroup of $`K`$ of index

```math
[K : P] = \frac{|M_n(\mathbb{F}_q)|}{|\mathfrak{b}(\mathbb{F}_q)|} = q^{n^2 - \binom{n+1}{2}} = q^{\binom{n}{2}}.
```

We now compute the stabilizer of $`\mu_\chi|_P`$ in $`K`$. Let $`k = I_n + \varpi^m X \in K`$ satisfy $`(\mu_\chi|_P)^k = \mu_\chi|_P`$, i.e., $`\mu_\chi(k^{-1} p k) = \mu_\chi(p)`$ for all $`p \in P`$. Take any $`p = I_n + \varpi^m Y \in B \cap K \subseteq P`$ (so $`Y \in \mathfrak{b}(\mathcal{O}_\ell)`$). Because $`3m \ge 2m + 1 = \ell`$ (for all $`m \ge 1`$), we have $`\varpi^{3m} = 0`$ in $`\mathcal{O}_\ell`$, so the identities

```math
k^{-1} = I_n - \varpi^m X + \varpi^{2m} X^2, \qquad p^{-1} = I_n - \varpi^m Y + \varpi^{2m} Y^2
```

hold **identically** in $`M_n(\mathcal{O}_\ell)`$ (with no assumption on $`\mathop{\mathrm{char}}(\mathbb{F}_q)`$). Multiplying out modulo $`\varpi^{3m} = 0`$ gives

```math
k^{-1} p k = (I_n - \varpi^m X + \varpi^{2m} X^2)(I_n + \varpi^m Y)(I_n + \varpi^m X) = I_n + \varpi^m Y + \varpi^{2m}(YX - XY),
```

and hence

```math
p^{-1} k^{-1} p k = (I_n - \varpi^m Y + \varpi^{2m} Y^2)\bigl(I_n + \varpi^m Y + \varpi^{2m}(YX - XY)\bigr) = I_n + \varpi^{2m}(YX - XY).
```

Notice that $`2m = \ell - 1 \ge r`$, so $`p^{-1} k^{-1} p k \in N \subseteq K^+ \subseteq P`$. Since $`\mu_\chi`$ is a homomorphism on $`P`$ extending $`\psi_\beta`$ on $`K^+`$, Lemma 1(4) gives

```math
1 = \mu_\chi(p)^{-1} \mu_\chi(k^{-1} p k) = \mu_\chi(p^{-1} k^{-1} p k) = \psi_\beta\bigl(I_n + \varpi^{\ell-1}(YX - XY)\bigr) = \bar\psi\bigl(\mathop{\mathrm{tr}}(\bar\beta(\bar Y \bar X - \bar X \bar Y))\bigr),
```

where $`\bar X := X \bmod \varpi \in M_n(\mathbb{F}_q)`$ and $`\bar Y := Y \bmod \varpi \in \mathfrak{b}(\mathbb{F}_q)`$. By cyclic invariance of trace,

```math
\mathop{\mathrm{tr}}\bigl(\bar\beta(\bar Y \bar X - \bar X \bar Y)\bigr) = \mathop{\mathrm{tr}}\bigl((\bar X \bar\beta - \bar\beta \bar X) \bar Y\bigr) = \mathop{\mathrm{tr}}\bigl([\bar X, \bar\beta] \bar Y\bigr).
```

Since $`\bar Y`$ ranges over all of $`\mathfrak{b}(\mathbb{F}_q)`$ and $`\bar\psi \in \widehat{\mathbb{F}_q}`$ is non-trivial, the linear functional $`\bar Y \mapsto \mathop{\mathrm{tr}}([\bar X, \bar\beta]\bar Y)`$ must vanish identically on $`\mathfrak{b}(\mathbb{F}_q)`$. Evaluating at $`\bar Y = E_{ji}`$ ($`1 \le j \le i \le n`$) yields $`[\bar X, \bar\beta]_{ij} = 0`$ for all $`1 \le j \le i \le n`$, meaning $`[\bar X, \bar\beta]`$ is strictly upper triangular. By Lemma 3(2) over $`R = \mathbb{F}_q`$, we conclude that $`\bar X \in \mathfrak{b}(\mathbb{F}_q)`$, hence $`k \in \varphi^{-1}(\mathfrak{b}(\mathbb{F}_q)) = P`$.

Therefore the stabilizer of $`\mu_\chi|_P`$ in $`K`$ is exactly $`P`$. Since $`P \trianglelefteq K`$, Mackey's formula gives

```math
\mathop{\mathrm{End}}_K\bigl(\mathop{\mathrm{Ind}}_P^K(\mu_\chi|_P)\bigr) \cong \bigoplus_{k \in K/P} \mathop{\mathrm{Hom}}_P\bigl((\mu_\chi|_P)^k,\ \mu_\chi|_P\bigr) = \mathop{\mathrm{Hom}}_P(\mu_\chi|_P, \mu_\chi|_P) \cong \mathbb{C}.
```

Thus $`\mathop{\mathrm{Res}}_K^{I_G(\psi_\beta)} \eta_\chi`$ is irreducible as a $`K`$-representation, and a fortiori $`\eta_\chi`$ is an irreducible representation of $`I_G(\psi_\beta)`$. $`\square`$

**Proposition 9 (The irreducible regular constituent $`\rho_\chi`$).**
*Define $`\rho_\chi := \mathop{\mathrm{Ind}}_{I_G(\psi_\beta)}^G \eta_\chi \cong \mathop{\mathrm{Ind}}_H^G \mu_\chi`$. Then:*
1. *$`\rho_\chi`$ is an irreducible regular representation of $`G`$;*
2. *$`\mathop{\mathrm{Hom}}_G(\rho_\chi, I(\chi)) \neq 0`$;*
3. *$`\dim \rho_\chi = q^{(\ell - 2)\binom{n}{2}} \dfrac{|\mathrm{GL}_n(\mathbb{F}_q)|}{|\mathbb{F}_q[\bar\beta]^\times|}`$.*

*Proof.*
(1) By Mackey's formula and Frobenius reciprocity,

```math
\mathop{\mathrm{End}}_G(\rho_\chi) = \mathop{\mathrm{End}}_G\bigl(\mathop{\mathrm{Ind}}_{I_G(\psi_\beta)}^G \eta_\chi\bigr) \cong \bigoplus_{g \in [I_G(\psi_\beta) \backslash G / I_G(\psi_\beta)]} \mathop{\mathrm{Hom}}_{I_G(\psi_\beta) \cap g I_G(\psi_\beta) g^{-1}}(\eta_\chi,\ \eta_\chi^g).
```

Since $`K^+ \trianglelefteq G`$ is contained in $`I_G(\psi_\beta) \cap g I_G(\psi_\beta) g^{-1}`$, and by Proposition 8 $`K^+`$ acts on $`\eta_\chi`$ by $`\psi_\beta`$ and on $`\eta_\chi^g`$ by $`\psi_\beta^g`$, any summand with a nonzero intertwining map must satisfy $`\psi_\beta^g = \psi_\beta`$, i.e., $`g \in I_G(\psi_\beta)`$. Hence only the trivial double coset $`g = I_n`$ contributes, giving

```math
\mathop{\mathrm{End}}_G(\rho_\chi) \cong \mathop{\mathrm{End}}_{I_G(\psi_\beta)}(\eta_\chi) \cong \mathbb{C}
```

by Proposition 8 and Schur's lemma. Thus $`\rho_\chi`$ is irreducible. Moreover, $`\mathop{\mathrm{Res}}_{K^+}^G \rho_\chi`$ contains $`\mathop{\mathrm{Res}}_{K^+}^{I_G(\psi_\beta)} \eta_\chi`$, on which $`K^+`$ acts by $`\psi_\beta`$, so $`\mathop{\mathrm{Res}}_N^G \rho_\chi`$ contains $`\psi_\beta|_N = \phi_{\bar\beta}`$ (Lemma 1(4)). Since $`\bar\beta`$ is regular (Lemma 4(1)), $`\rho_\chi`$ is a regular representation of $`G`$.

(2) By Mackey's formula and Frobenius reciprocity,

```math
\mathop{\mathrm{Hom}}_G\bigl(\mathop{\mathrm{Ind}}_H^G \mu_\chi,\ \mathop{\mathrm{Ind}}_B^G \chi\bigr) \cong \bigoplus_{x \in [H \backslash G / B]} \mathop{\mathrm{Hom}}_{H \cap x B x^{-1}}(\mu_\chi,\ \chi^x).
```

By Lemma 7(3), $`\mu_\chi|_{H \cap B} = \chi|_{H \cap B}`$, so the $`x = I_n`$ summand is $`\mathop{\mathrm{Hom}}_{H \cap B}(\mu_\chi, \chi) \cong \mathbb{C} \neq 0`$. Thus $`\mathop{\mathrm{Hom}}_G(\rho_\chi, I(\chi)) \neq 0`$.

(3) Since $`I_G(\psi_\beta) = \pi_m^{-1}(\mathcal{O}_m[\beta]^\times)`$ (Lemma 7(1)) and $`\pi_m \colon G \twoheadrightarrow \mathrm{GL}_n(\mathcal{O}_m)`$ is surjective, we have $`[G : I_G(\psi_\beta)] = [\mathrm{GL}_n(\mathcal{O}_m) : \mathcal{O}_m[\beta]^\times]`$. Using $`|\mathrm{GL}_n(\mathcal{O}_m)| = q^{(m-1)n^2} |\mathrm{GL}_n(\mathbb{F}_q)|`$, Lemma 4(2), and Proposition 8, we compute

```math
\dim \rho_\chi = [G : I_G(\psi_\beta)] \cdot [I_G(\psi_\beta) : H]
= \frac{q^{(m - 1)n^2} |\mathrm{GL}_n(\mathbb{F}_q)|}{q^{(m - 1)n} |\mathbb{F}_q[\bar\beta]^\times|} \cdot q^{(\ell - 2m)\binom{n}{2}}
= q^{(m - 1)(n^2 - n) + (\ell - 2m)\binom{n}{2}} \frac{|\mathrm{GL}_n(\mathbb{F}_q)|}{|\mathbb{F}_q[\bar\beta]^\times|}.
```

Since $`(m - 1)(n^2 - n) + (\ell - 2m)\binom{n}{2} = \bigl(2(m - 1) + \ell - 2m\bigr)\binom{n}{2} = (\ell - 2)\binom{n}{2}`$, this gives

```math
\dim \rho_\chi = q^{(\ell - 2)\binom{n}{2}} \frac{|\mathrm{GL}_n(\mathbb{F}_q)|}{|\mathbb{F}_q[\bar\beta]^\times|}. \qquad \square
```

---

## 7. Proof of the Main Theorem and Explicit Dimension Formula

*Proof of the Main Theorem.*
By Proposition 9(1)–(2), there is a nonzero $`G`$-homomorphism $`\Phi \colon \rho_\chi \to I(\chi)`$ from the irreducible regular representation $`\rho_\chi`$. Since $`\rho_\chi`$ is irreducible, $`\Phi`$ is injective; since $`\rho_\chi`$ is regular, $`(\rho_\chi)_{\mathrm{reg}} = \rho_\chi`$ (Lemma 2), and $`N`$-equivariance of $`\Phi`$ yields $`\Phi(\rho_\chi) \subseteq I(\chi)_{\mathrm{reg}}`$. Comparing Propositions 6 and 9(3), we have

```math
\dim \rho_\chi = q^{(\ell - 2)\binom{n}{2}} \frac{|\mathrm{GL}_n(\mathbb{F}_q)|}{|\mathbb{F}_q[\bar\beta]^\times|} = \dim I(\chi)_{\mathrm{reg}}.
```

Therefore $`\Phi \colon \rho_\chi \xrightarrow{\sim} I(\chi)_{\mathrm{reg}}`$ is an isomorphism of $`G`$-representations. By Lemma 2, $`I(\chi)_{\mathrm{reg}}`$ is the direct sum of all irreducible regular constituents of $`I(\chi)`$ counted with multiplicities. Hence $`\rho_\chi`$ is the unique irreducible regular constituent of $`I(\chi)`$, and it occurs with multiplicity one.

It remains to verify the closed-form dimension formula in part (3). Let $`\lambda_1, \dots, \lambda_s \in \mathbb{F}_q`$ be the distinct values appearing among $`\bar c_1, \dots, \bar c_n`$, with multiplicities $`m_1, \dots, m_s \ge 1`$ ($`\sum_{j=1}^s m_j = n`$). By (4), $`s`$ equals the number of distinct characters among $`\chi_1|_{1 + \varpi^{\ell-1}\mathcal{O}_\ell}, \dots, \chi_n|_{1 + \varpi^{\ell-1}\mathcal{O}_\ell}`$. Since $`\bar\beta`$ is regular (Lemma 4(1)), its minimal polynomial equals its characteristic polynomial $`\prod_{j=1}^s (t - \lambda_j)^{m_j}`$, so by the Chinese Remainder Theorem,

```math
\mathbb{F}_q[\bar\beta] \cong \mathbb{F}_q[t]/\bigl(\prod_{j=1}^s (t - \lambda_j)^{m_j}\bigr) \cong \prod_{j=1}^s \mathbb{F}_q[t]/\bigl((t - \lambda_j)^{m_j}\bigr).
```

In each local factor $`\mathbb{F}_q[t]/((t - \lambda_j)^{m_j})`$, an element is a unit iff its constant term in $`(t - \lambda_j)`$ is nonzero, giving $`q^{m_j - 1}(q - 1)`$ units. Hence

```math
|\mathbb{F}_q[\bar\beta]^\times| = \prod_{j=1}^s q^{m_j - 1}(q - 1) = q^{n - s}(q - 1)^s.
```

Substituting $`|\mathrm{GL}_n(\mathbb{F}_q)| = q^{\binom{n}{2}} \prod_{k=1}^n (q^k - 1)`$ gives

```math
\dim \rho_\chi = q^{(\ell - 2)\binom{n}{2}} \cdot \frac{q^{\binom{n}{2}} \prod_{k=1}^n (q^k - 1)}{q^{n - s}(q - 1)^s} = q^{(\ell - 1)\binom{n}{2} - (n - s)} \frac{\prod_{k=1}^n (q^k - 1)}{(q - 1)^s}.
```

When $`s = n`$, this equals $`q^{(\ell - 1)\binom{n}{2}} \prod_{k=1}^n \frac{q^k - 1}{q - 1} = [G : B] = \dim I(\chi)`$, so $`I(\chi) = \rho_\chi`$ is irreducible. $`\square`$

---

## 8. Edge-Case Verification and Consistency Checks

1. **Special cases in the literature:**
   - **$`n = 2`$, arbitrary $`\ell \ge 2`$ (Casselman 1973, Theorem 1.1 of Parashar):**
     * $`s = 2`$ ($`\chi_1, \chi_2`$ distinct on $`1 + \varpi^{\ell-1}\mathcal{O}_\ell`$): $`\dim \rho_\chi = q^{\ell - 1}(q + 1) = \dim I(\chi)`$ (irreducible!).
     * $`s = 1`$ ($`\chi_1, \chi_2`$ agree on $`1 + \varpi^{\ell-1}\mathcal{O}_\ell`$): $`\dim \rho_\chi = q^{\ell - 2}(q^2 - 1)`$ (exact match with $`\sigma_{\ell-1}`$ in Casselman's theorem!).
   - **$`n = 3`$, $`\ell = 2`$ (Parashar, Theorem B & Corollary 6.9):**
     * $`s = 3`$: $`\dim \rho_\chi = q^3(q + 1)(q^2 + q + 1)`$;
     * $`s = 2`$: $`\dim \rho_\chi = q^2(q + 1)(q^3 - 1)`$;
     * $`s = 1`$: $`\dim \rho_\chi = q(q^2 - 1)(q^3 - 1)`$.
     Exact match in all three cases!
2. **Characteristic $`p = 2`$, residue field $`q = 2`$, and ramified rings:**
   - Unlike constructions relying on $`\exp/\log`$ or dividing by $`2`$, the matrix identity $`(I_n + \varpi^m X)^{-1} = I_n - \varpi^m X + \varpi^{2m} X^2`$ and commutator identity $`p^{-1} k^{-1} p k = I_n + \varpi^{2m}(YX - XY)`$ in Proposition 8 hold **identically** over every commutative ring with $`\varpi^{3m} = 0`$, including $`\mathcal{O}_{2m+1}`$ for $`p = 2`$ (even at $`m = 1, \ell = 3`$), $`q = 2`$, equal characteristic $`\mathbb{F}_q[t]/(t^\ell)`$, and arbitrarily ramified mixed-characteristic rings such as $`\mathbb{Z}_2[\sqrt{2}]/(\varpi^3)`$.
3. **Choice of lifts $`\tilde c_i \in \mathcal{O}_\ell`$:**
   - Although the subgroup $`A^\times`$ and $`H`$ depend on the choice of lifts $`\tilde c_i \in \mathcal{O}_\ell`$ of $`c_i \in \mathcal{O}_m`$ (for $`\ell \ge 3`$), the resulting induced representation $`\rho_\chi = \mathop{\mathrm{Ind}}_H^G \mu_\chi`$ is always isomorphic to the canonical subrepresentation $`I(\chi)_{\mathrm{reg}}`$, hence independent of all choices up to isomorphism.
4. **Independent computational verification (`verify.py`):**
   Verified in 100% exact integer and exact cyclotomic-ring arithmetic ($`\mathbb{Z}[\zeta_N]`$, zero floating point) directly from raw definitions (never relying on any step of the proof):
   - **Part 1 (Full-group exact character tables + explicit $`(H, \mu_\chi)`$ isomorphism $`\chi_{\rho_\chi}(g) = \chi_{e_{\mathrm{reg}} I(\chi)}(g)`$ on every $`g \in G`$):** ALL characters of $`\mathrm{GL}_2(\mathbb{Z}/4\mathbb{Z})`$, $`\mathrm{GL}_2(\mathbb{F}_2[t]/(t^2))`$, $`\mathrm{GL}_2(\mathbb{Z}/8\mathbb{Z})`$, $`\mathrm{GL}_2(\mathbb{F}_2[t]/(t^3))`$, the ramified mixed-characteristic ring $`\mathrm{GL}_2(\mathbb{Z}_2[\sqrt{2}]/(\varpi^3))`$ ($`e = 2`$, $`\ell = 3`$), and $`\mathrm{GL}_2(\mathbb{Z}/9\mathbb{Z})`$ (92 characters total; all pass $`\mu_\chi`$ homomorphism, $`\langle \rho_\chi, \rho_\chi \rangle_G = 1`$, $`\langle \rho_\chi, I(\chi) \rangle_G = 1`$, and pointwise character equality $`\chi_{\rho_\chi} = \chi_{e_{\mathrm{reg}} I(\chi)}`$).
   - **Part 2 (Exact cyclotomic raw-definition regular idempotent $`e_{\mathrm{reg}}`$ on $`V^{(B, \chi)} \subseteq I(\chi)`$, checking $`M^2 = KM`$, $`\mathop{\mathrm{Tr}}(M) = K`$, and exact $`\dim(e_{\mathrm{reg}} I(\chi))`$):** non-prime residue field $`q = 4`$ ($`\mathrm{GL}_2(\mathbb{F}_4[t]/(t^2))`$, $`\mathrm{GL}_2(\mathbb{Z}_2[\omega]/(4))`$, $`\mathrm{GL}_2(\mathbb{F}_4[t]/(t^3))`$), higher even and odd levels $`\ell = 4, 5`$ ($`\mathrm{GL}_2(\mathbb{Z}/16\mathbb{Z})`$, $`\mathrm{GL}_2(\mathbb{F}_2[t]/(t^4))`$, $`\mathrm{GL}_2(\mathbb{Z}/32\mathbb{Z})`$), and rank $`n = 3`$ over all length-2 and all three length-3 $`\mathbb{F}_2`$-chain rings ($`\mathrm{GL}_3(\mathbb{Z}/4\mathbb{Z})`$, $`\mathrm{GL}_3(\mathbb{F}_2[t]/(t^2))`$, $`\mathrm{GL}_3(\mathbb{Z}/8\mathbb{Z})`$, $`\mathrm{GL}_3(\mathbb{F}_2[t]/(t^3))`$, $`\mathrm{GL}_3(\mathbb{Z}_2[\sqrt{2}]/(\varpi^3))`$ — all 208 characters for $`n = 3`$).
   - **Part 3 (Rank $`n = 4`$ exact `int64` raw-definition verification):** ALL 16 characters of $`\mathrm{GL}_4(\mathbb{Z}/4\mathbb{Z})`$ and ALL 16 characters of $`\mathrm{GL}_4(\mathbb{F}_2[t]/(t^2))`$ ($`[G : B] = 20{,}160`$, $`|B \backslash G / B| = 186`$, $`D(\chi) \in \{9, 18, 186\}`$), all passing exact $`M^2 = KM`$, $`\mathop{\mathrm{Tr}}(M) = K`$, and exact dimension match.
   - All 19 group families across $`n \in \{2, 3, 4\}`$, $`\ell \in \{2, 3, 4, 5\}`$, $`q \in \{2, 3, 4\}`$, equal/unramified/ramified characteristic passed with exit code 0 and 0 errors.
