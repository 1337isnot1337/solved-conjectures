# Affirmative Resolution of Kourovka Notebook Problem 21.121(b)

## 1. Problem Statement and Main Result

**Primary Source.** *The Kourovka Notebook: Unsolved Problems in Group Theory*, 21st Edition (2026), Problem **21.121** (posed by C. Shramov; arXiv:1401.0300, Section 21):

> **21.121.** Let $`p`$ be a prime number. A group $`\Gamma`$ is called $`p`$-*Jordan* if there exist constants $`J`$ and $`e`$ such that any finite subgroup $`G \subset \Gamma`$ contains a normal abelian subgroup of order coprime to $`p`$ and of index at most $`J \cdot |G_{(p)}|^e`$.
> (For example by the results of Brauer--Feit and Larsen--Pink, for any field $`\mathbb{K}`$ of characteristic $`p`$ the group $`\mathrm{GL}_n(\mathbb{K})`$ is $`p`$-Jordan with $`e = 3`$.)
> Let the $`p`$-*Jordan exponent* $`e(\Gamma)`$ of the group $`\Gamma`$ be the infimum of all constants $`e`$ for which the above bound holds for some constant $`J = J(e)`$.
>
> **(a)** *(solved negatively)* Is it true that this infimum is always attained?
>
> **(b)** Is it true that $`e(\Gamma) \leqslant 3`$ for any $`p`$-Jordan group $`\Gamma`$? *(C. Shramov)*

Here $`G_{(p)}`$ denotes a Sylow $`p`$-subgroup of a finite group $`G`$. Throughout this paper, for a positive integer $`n`$ and a prime $`p`$, we write $`n_p = p^{v_p(n)}`$ for the $`p`$-part of $`n`$ and $`n_{p'} = n / n_p`$ for its $`p'`$-part; thus $`|G_{(p)}| = |G|_p`$ and $`|G| = |G|_p \cdot |G|_{p'}`$. A finite group is a *$`p'`$-group* if its order is coprime to $`p`$, and $`O_{p'}(G)`$ (resp. $`O_p(G)`$) denotes its largest normal $`p'`$-subgroup (resp. $`p`$-subgroup). Let $`\pi(x)`$ denote the number of primes $`\le x`$.

*(Context: Part (a) was answered negatively in September 2026 by A. Jayadevan [Zenodo 10.5281/zenodo.22751568] and M. Kinyon--J. Urban [Preprint, Sept. 2026], who also obtained partial results on part (b) for solvable groups and groups with normal Sylow $`p`$-subgroups while explicitly leaving the unrestricted bound $`e(\Gamma) \le 3`$ open.)*

We resolve **Problem 21.121(b) affirmatively** by proving a strictly stronger quantitative theorem (relying on the Classification of Finite Simple Groups, CFSG): not only is $`e(\Gamma) \le 3`$ for every $`p`$-Jordan group $`\Gamma`$, but the exponent $`3`$ is **always attained**, even under the weaker hypothesis that finite $`p'`$-subgroups of $`\Gamma`$ have abelian subgroups of bounded index, and the resulting abelian $`p'`$-subgroup can be chosen **characteristic**.

---

### Main Theorem

**Theorem 1.** *Let $`p`$ be a prime and let $`J \ge 1`$ be an integer. Let $`\Gamma`$ be a group such that every finite $`p'`$-subgroup $`H \le \Gamma`$ contains an abelian subgroup of index at most $`J`$. Then there exists an explicit constant $`C(p, J) \ge 1`$ (with $`C(p, 1) = 1`$) depending only on $`p`$ and $`J`$ such that every finite subgroup $`G \le \Gamma`$ contains a **characteristic** abelian $`p'`$-subgroup $`B \mathop{\mathrm{char}} G`$ satisfying*

```math
[G : B] \le C(p, J) \cdot |G|_p^3.
```

**Corollary 2 (Resolution of Kourovka Problem 21.121(b)).** *For every prime $`p`$ and every $`p`$-Jordan group $`\Gamma`$, the exponent $`3`$ is admissible for $`\Gamma`$. In particular, $`e(\Gamma) \le 3`$, and whenever $`e(\Gamma) = 3`$ the infimum is attained.*

*Proof of Corollary 2 from Theorem 1.* Let $`\Gamma`$ be $`p`$-Jordan, so there exist real constants $`J_0, e_0`$ such that every finite subgroup $`G \le \Gamma`$ contains a normal abelian $`p'`$-subgroup of index at most $`J_0 |G|_p^{e_0}`$. Taking $`G = 1`$ gives $`J_0 \ge 1`$, so $`J := \lfloor J_0 \rfloor \ge 1`$. For any finite $`p'`$-subgroup $`H \le \Gamma`$, we have $`|H|_p = 1`$, so $`H`$ contains an abelian subgroup of index at most $`J_0 \cdot 1^{e_0} = J_0`$, hence at most $`J`$ (as the index is an integer). By Theorem 1, every finite subgroup $`G \le \Gamma`$ has a characteristic (hence normal) abelian $`p'`$-subgroup $`B`$ with $`[G : B] \le C(p, J) |G|_p^3`$. Thus $`3`$ is an admissible $`p`$-Jordan exponent for $`\Gamma`$, whence $`e(\Gamma) \le 3`$ (and if $`e(\Gamma) = 3`$, the infimum $`3`$ is attained). $`\square`$

*(Remark on $`p`$-uniformity: The dependence of $`C(p, J)`$ on $`p`$ enters solely through outer field automorphisms of cross-characteristic $`\mathrm{PSL}_2(r^f)`$ in Lemma 2.5(c). Replacing that single step by the universal bound $`|\mathrm{Out}(S)| \le 3 \log_2 |S|`$ on the at most $`\log_2 J`$ factors in $`I_2`$ yields $`[G : B] \le C'(J, \varepsilon) |G|_p^{3+\varepsilon}`$ for every $`\varepsilon > 0`$ with $`C'(J, \varepsilon)`$ completely independent of $`p`$.)*

---

## 2. Preliminary Reductions

We begin with four self-contained elementary lemmas, followed by the reduction to a finite group with trivial $`p`$-solvable radical.

### Lemma 1.1 (Chermak--Delgado Characteristic Abelian Subgroup)
*If a finite group $`N`$ has an abelian subgroup $`A`$ of index at most $`J`$, then $`N`$ contains a characteristic abelian subgroup $`B \mathop{\mathrm{char}} N`$ of index $`[N : B] \le J^2`$.*

*Proof.* For any subgroup $`H \le N`$, define its Chermak--Delgado measure $`m(H) := |H| \cdot |C_N(H)|`$. For any two subgroups $`H, K \le N`$, we have $`|HK| = |H||K|/|H \cap K|`$, $`C_N(\langle H, K \rangle) = C_N(H) \cap C_N(K)`$, and $`C_N(H) C_N(K) \subseteq C_N(H \cap K)`$, whence

```math
m(H) m(K) = |H||K| \cdot |C_N(H)||C_N(K)| = |H \cap K| |HK| \cdot |C_N(H) \cap C_N(K)| |C_N(H) C_N(K)| \le m(H \cap K) m(\langle H, K \rangle).
```

Let $`m^* := \max_{H \le N} m(H)`$, and let $`\mathcal{L} := \{H \le N : m(H) = m^*\}`$. The inequality above implies that $`\mathcal{L}`$ is closed under intersections and joins; hence $`B := \bigcap_{H \in \mathcal{L}} H`$ lies in $`\mathcal{L}`$ and is characteristic in $`N`$. Since $`B \le C_N(C_N(B))`$, we have

```math
m(C_N(B)) = |C_N(B)| \cdot |C_N(C_N(B))| \ge |C_N(B)| \cdot |B| = m(B) = m^*,
```

so $`C_N(B) \in \mathcal{L}`$. By minimality of $`B`$, $`B \le C_N(B)`$, meaning $`B`$ is abelian. Finally, since $`A`$ is abelian, $`A \le C_N(A)`$, so

```math
|N| \cdot |B| \ge |C_N(B)| \cdot |B| = m(B) = m^* \ge m(A) \ge |A|^2 \ge \frac{|N|^2}{J^2},
```

giving $`[N : B] = |N|/|B| \le J^2`$. $`\square`$

### Lemma 1.2 (Hall $`p'`$-Subgroups of $`p`$-Solvable Groups)
*Every finite $`p`$-solvable group $`L`$ contains a Hall $`p'`$-subgroup (a subgroup of order $`|L|_{p'}`$).*

*Proof.* We induct on $`|L|`$, the case $`|L| = 1`$ being trivial. Since $`L`$ is $`p`$-solvable and nontrivial, its first nontrivial term in a normal series with $`p`$- and $`p'`$-factors is either a $`p`$-group or a $`p'`$-group, so at least one of $`O_p(L)`$ or $`O_{p'}(L)`$ is nontrivial. Choose $`K \in \{O_p(L), O_{p'}(L)\}`$ with $`K \neq 1`$. By induction, $`L/K`$ has a Hall $`p'`$-subgroup $`H_0/K`$ ($`K \le H_0 \le L`$) of order $`|L/K|_{p'}`$.
- If $`K = O_{p'}(L)`$, then $`H_0`$ is an extension of a $`p'`$-group by a $`p'`$-group, hence a $`p'`$-subgroup of $`L`$ of order $`|K| \cdot |L/K|_{p'} = |L|_{p'}`$.
- If $`K = O_p(L)`$, then $`\gcd(|K|, |H_0/K|) = 1`$; by the Schur--Zassenhaus theorem, $`K`$ has a complement $`H \le H_0`$, which has order $`|H_0/K| = |L/K|_{p'} = |L|_{p'}`$. $`\square`$

### Lemma 1.3 (Hall--Higman Lemma 1.2.3)
*Let $`M`$ be a finite $`p`$-solvable group with $`O_{p'}(M) = 1`$. Then $`C_M(O_p(M)) \le O_p(M)`$.*

*Proof.* Let $`P := O_p(M)`$ and $`C := C_M(P) \trianglelefteq M`$, and suppose for contradiction that $`C \not\le P`$. Then $`CP/P \cong C/(C \cap P)`$ is a nontrivial normal $`p`$-solvable subgroup of $`M/P`$. If $`O_p(CP/P) \neq 1`$, then its preimage $`L \trianglelefteq M`$ is a normal $`p`$-subgroup of $`M`$ strictly containing $`P = O_p(M)`$, impossible. Hence $`O_{p'}(CP/P) \neq 1`$; let $`L/P := O_{p'}(CP/P)`$. Since $`O_{p'}(CP/P) \mathop{\mathrm{char}} CP/P \trianglelefteq M/P`$, we have $`L \trianglelefteq M`$ and $`P \le L \le CP`$. Set $`K := L \cap C \trianglelefteq M`$. By Dedekind's modular law, $`L = KP`$, so $`K/(K \cap P) \cong L/P`$ is a nontrivial $`p'`$-group. Moreover, $`K \cap P \le C_M(P) \cap K`$ implies $`K \cap P \le Z(K)`$. By the Schur--Zassenhaus theorem, $`K`$ splits over its central normal $`p`$-subgroup $`K \cap P`$, giving a direct product $`K = (K \cap P) \times U`$ where $`U \cong L/P`$ is a nontrivial $`p'`$-group. Then $`U = O_{p'}(K) \mathop{\mathrm{char}} K \trianglelefteq M`$, so $`1 \neq U \trianglelefteq M`$, contradicting $`O_{p'}(M) = 1`$. $`\square`$

### Lemma 1.4 (Abelian Coprime Action on a Finite $`p`$-Group)
*Let $`P \neq 1`$ be a finite $`p`$-group and let $`A \le \mathrm{Aut}(P)`$ be an abelian $`p'`$-subgroup. Then $`|A| \le |P/\Phi(P)| - 1 < |P|`$.*

*Proof.* Write $`V := P/\Phi(P) \cong \mathbb{F}_p^d`$ ($`d \ge 1`$) and let $`K := \ker(\mathrm{Aut}(P) \to \mathrm{GL}(V))`$. Fix lifts $`x_1, \dots, x_d \in P`$ of a basis of $`V`$. By Burnside's basis theorem, $`x_1, \dots, x_d`$ generate $`P`$, so every $`\alpha \in K`$ is uniquely determined by the tuple $`(x_1^{-1}\alpha(x_1), \dots, x_d^{-1}\alpha(x_d)) \in \Phi(P)^d`$. Hence $`K`$ acts semiregularly on the set of $`|\Phi(P)|^d`$ basis lifts, so $`|K|`$ divides $`|\Phi(P)|^d`$, a power of $`p`$. Since $`A`$ is a $`p'`$-group, $`A \cap K = 1`$, so $`A`$ embeds faithfully into $`\mathrm{GL}(V)`$. By Maschke's theorem, $`V = V_1 \oplus \cdots \oplus V_m`$ for irreducible $`\mathbb{F}_p[A]`$-submodules $`V_i`$ of dimensions $`d_i \ge 1`$ with $`\sum_{i=1}^m d_i = d`$. Letting $`A_i`$ be the image of $`A`$ in $`\mathrm{GL}(V_i)`$, the commutative $`\mathbb{F}_p`$-subalgebra $`E_i := \mathbb{F}_p[A_i] \subseteq \mathrm{End}_{\mathbb{F}_p[A]}(V_i)`$ is a finite commutative division ring by Schur's lemma, i.e., a finite field acting on $`V_i`$. Hence $`[E_i : \mathbb{F}_p] \mid d_i`$, so $`|A_i| \le |E_i^\times| \le p^{d_i} - 1`$. Since $`A \hookrightarrow \prod_{i=1}^m A_i`$,

```math
|A| \le \prod_{i=1}^m (p^{d_i} - 1) \le p^{\sum_{i=1}^m d_i} - 1 = p^d - 1 = |P/\Phi(P)| - 1 < |P|,
```

using the elementary induction $`\prod_{i=1}^m (x_i - 1) \le (\prod_{i=1}^m x_i) - 1`$ for integers $`x_i \ge 2`$. $`\square`$

### Proposition 1.5 (Reduction to Trivial $`p`$-Solvable Radical)
*Under the hypotheses of Theorem 1, let $`G \le \Gamma`$ be a finite subgroup, let $`N := O_{p'}(G)`$, let $`R := G/N`$, let $`M`$ be the largest normal $`p`$-solvable subgroup of $`R`$, and let $`\bar{R} := R/M`$. Then:*
1. *$`G`$ has a characteristic abelian $`p'`$-subgroup $`B \mathop{\mathrm{char}} G`$ with $`[N : B] \le J^2`$.*
2. *$`|M|_{p'} \le J |M|_p`$, and $`[G : B] \le J^3 |G|_p \cdot |M|_p \cdot |\bar{R}|_{p'}`$.*
3. *Every $`p'`$-subgroup of $`\bar{R}`$ contains an abelian subgroup of index at most $`J`$.*
4. *$`O_p(\bar{R}) = O_{p'}(\bar{R}) = 1`$. If $`\bar{R} \neq 1`$, its socle $`E := \mathrm{Soc}(\bar{R}) = S_1 \times \cdots \times S_t`$ ($`t \ge 1`$) is a direct product of finite non-abelian simple groups $`S_i`$ with $`p \mid |S_i|`$ for all $`i`$, satisfying $`C_{\bar{R}}(E) = 1`$. Conjugation by $`\bar{R}`$ permutes $`\{S_1, \dots, S_t\}`$ via a homomorphism $`\psi : \bar{R} \to S_t`$ whose kernel $`\bar{K} := \bigcap_{i=1}^t N_{\bar{R}}(S_i)`$ embeds into $`\prod_{i=1}^t \mathrm{Aut}(S_i)`$ with image containing $`\prod_{i=1}^t \mathrm{Inn}(S_i)`$.*

*Proof.*
(1) Since $`N = O_{p'}(G)`$ is a finite $`p'`$-subgroup of $`\Gamma`$, $`N`$ has an abelian subgroup of index $`\le J`$. By Lemma 1.1, $`N`$ has a characteristic abelian subgroup $`B \mathop{\mathrm{char}} N`$ with $`[N : B] \le J^2`$. Since $`N \mathop{\mathrm{char}} G`$, also $`B \mathop{\mathrm{char}} G`$.

(2) Clearly $`O_{p'}(R) = 1`$, hence $`O_{p'}(M) = 1`$ (since $`O_{p'}(M) \mathop{\mathrm{char}} M \trianglelefteq R`$). By Lemma 1.2, $`M`$ has a Hall $`p'`$-subgroup $`H`$ of order $`|M|_{p'}`$. If $`M = 1`$, then $`|M|_{p'} = 1 \le J |M|_p`$ trivially. If $`M \neq 1`$, then $`P := O_p(M) \neq 1`$ (as $`M`$ is $`p`$-solvable and $`O_{p'}(M) = 1`$). By Lemma 1.3, $`C_M(P) \le P`$, so $`H \cap C_M(P) = 1`$ and $`H`$ embeds into $`\mathrm{Aut}(P)`$. The full preimage $`\tilde{H} \le G`$ of $`H \le R = G/N`$ is an extension of the $`p'`$-group $`N`$ by the $`p'`$-group $`H`$, hence a finite $`p'`$-subgroup of $`\Gamma`$; thus $`\tilde{H}`$, and therefore its quotient $`H`$, has an abelian subgroup $`A`$ of index $`\le J`$. By Lemma 1.4, $`|A| < |P| \le |M|_p`$, so $`|M|_{p'} = |H| \le J |A| < J |M|_p`$. Since $`|G|_p = |R|_p = |M|_p |\bar{R}|_p`$ and $`|R|_{p'} = |M|_{p'} |\bar{R}|_{p'}`$, we obtain

```math
[G : B] = [N : B] \cdot |R|_p \cdot |R|_{p'} \le J^2 \cdot |G|_p \cdot (J |M|_p) \cdot |\bar{R}|_{p'} = J^3 |G|_p \cdot |M|_p \cdot |\bar{R}|_{p'}.
```

(3) Let $`\bar{L} \le \bar{R}`$ be any $`p'`$-subgroup, and let $`L \le R`$ be its full preimage in $`R`$. Since $`M \trianglelefteq L`$ is $`p`$-solvable and $`L/M \cong \bar{L}`$ is a $`p'`$-group, $`L`$ is $`p`$-solvable. By Lemma 1.2, $`L`$ contains a Hall $`p'`$-subgroup $`H_L`$ of order $`|L|_{p'} = |M|_{p'} |\bar{L}|`$. Since $`|H_L \cap M| \le |M|_{p'}`$, we have $`|H_L M / M| = |H_L| / |H_L \cap M| \ge |\bar{L}|`$, so $`H_L`$ surjects onto $`\bar{L}`$. As in (2), the full preimage $`\tilde{H}_L \le G`$ is a finite $`p'`$-subgroup of $`\Gamma`$, hence contains an abelian subgroup $`A`$ of index $`\le J`$; its image in $`\bar{L}`$ is an abelian subgroup of index dividing $`[\tilde{H}_L : A] \le J`$.

(4) Since $`M`$ is maximal among normal $`p`$-solvable subgroups of $`R`$ and extensions of $`p`$-solvable groups by $`p`$-groups or $`p'`$-groups remain $`p`$-solvable, $`O_p(\bar{R}) = O_{p'}(\bar{R}) = 1`$. In particular, for every prime $`r`$, $`O_r(\bar{R}) = 1`$, so the Fitting subgroup $`F(\bar{R}) = 1`$. Every minimal normal subgroup of $`\bar{R}`$ is a direct product of isomorphic simple groups, necessarily non-abelian (otherwise it would lie in $`F(\bar{R}) = 1`$), and its prime order divisors include $`p`$ (otherwise it would lie in $`O_{p'}(\bar{R}) = 1`$). Distinct non-abelian minimal normal subgroups are centerless, intersect trivially, and pairwise commute (so none lies in the product of the others); hence the socle $`E = \mathrm{Soc}(\bar{R})`$ is a direct product $`S_1 \times \cdots \times S_t`$ of non-abelian simple groups $`S_i`$ with $`p \mid |S_i|`$. If $`C := C_{\bar{R}}(E) \neq 1`$, then $`C \trianglelefteq \bar{R}`$ contains a minimal normal subgroup $`W`$ of $`\bar{R}`$; then $`W \le C \cap E = Z(E) = 1`$, a contradiction. Thus $`C_{\bar{R}}(E) = 1`$. Every non-abelian simple normal subgroup $`S \trianglelefteq E`$ must satisfy $`[S, S_i] \neq 1`$ for some $`i`$ (as $`Z(E) = 1`$), whence $`S = [S, S_i] = S_i`$; thus $`\{S_1, \dots, S_t\}`$ is the unique set of simple normal subgroups of $`E`$ and is permuted by $`\bar{R}`$ under conjugation. Finally, $`\bar{K} = \ker(\psi)`$ normalizes each $`S_i`$ with $`C_{\bar{K}}(E) = 1`$, so conjugation gives an embedding $`\iota : \bar{K} \hookrightarrow \prod_{i=1}^t \mathrm{Aut}(S_i)`$ mapping $`E`$ onto $`\prod_{i=1}^t \mathrm{Inn}(S_i)`$. $`\square`$

Note that since $`|G|_p = |M|_p |\bar{R}|_p`$ and $`|M|_p \ge 1`$, Proposition 1.5(2) shows that to prove Theorem 1 it suffices to prove

```math
|\bar{R}|_{p'} = |\bar{K}|_{p'} \cdot |P_{\mathrm{perm}}|_{p'} \le C_{\bar{R}}(p, J) \cdot |\bar{R}|_p^2
```

where $`P_{\mathrm{perm}} := \bar{R}/\bar{K} \cong \psi(\bar{R}) \le S_t`$ (with $`C_{\bar{R}}(p, 1) = 1`$); indeed this gives $`[G : B] \le J^3 C_{\bar{R}}(p, J) |G|_p \cdot |M|_p |\bar{R}|_p^2 \le J^3 C_{\bar{R}}(p, J) |G|_p^3`$.

---

## 3. Simple Group Bounds via CFSG

For any finite group $`X`$ and prime $`p`$, define

```math
M_p(X) := \max \big\{ \min \big\{ [H : A] : A \le H \text{ abelian} \big\} \;\big|\; H \le X \text{ is a } p'\text{-subgroup} \big\} \ge 1.
```

Thus $`M_p(X) = 1`$ if and only if every $`p'`$-subgroup of $`X`$ is abelian, and Proposition 1.5(3) implies $`M_p(\bar{R}) \le J`$.

### Lemma 2.1 (Submultiplicativity and the Conjugacy-Class Bound)
1. *For any finite groups $`X_1, \dots, X_k`$, we have $`M_p(X_1 \times \cdots \times X_k) \ge \prod_{i=1}^k M_p(X_i)`$.*
2. *For any finite non-abelian group $`H`$, let $`\kappa(H) := \min \{ |x^H| : x \in H \setminus Z(H) \} = \min \{ [H : C_H(x)] : x \in H \setminus Z(H) \}`$. Then every abelian subgroup $`A \le H`$ satisfies $`[H : A] \ge \kappa(H)`$.*

*Proof.*
(1) Choose $`p'`$-subgroups $`H_i \le X_i`$ attaining $`M_p(X_i)`$, and set $`H := \prod_{i=1}^k H_i`$ (a $`p'`$-subgroup of $`\prod X_i`$). For any abelian subgroup $`A \le H`$, its projections $`A_i := \pi_i(A) \le H_i`$ are abelian and $`A \le \prod_{i=1}^k A_i`$, whence $`[H : A] \ge \prod_{i=1}^k [H_i : A_i] \ge \prod_{i=1}^k M_p(X_i)`$.

(2) If $`A \le Z(H)`$, pick any $`x \in H \setminus Z(H)`$; then $`A \le Z(H) \subsetneq C_H(x)`$, so $`[H : A] > [H : C_H(x)] \ge \kappa(H)`$. Otherwise pick $`a \in A \setminus Z(H)`$; since $`A`$ is abelian, $`A \le C_H(a)`$, so $`[H : A] \ge [H : C_H(a)] \ge \kappa(H)`$. $`\square`$

### Lemma 2.2 (Defining-Characteristic Automorphism Bound)
*Let $`S`$ be any finite simple group of Lie type in defining characteristic $`p`$, with $`S \not\cong \mathrm{PSL}_2(p^f)`$. Then*

```math
|\mathrm{Aut}(S)|_{p'} < |S|_p^2.
```

*Proof.* Let $`q = p^f`$ ($`f \ge 1`$) be the defining field parameter of $`S`$ (for Steinberg twisted groups $`{}^d X_\ell(q)`$ defined over $`\mathbb{F}_{q^d}`$, $`q = p^f`$; for Suzuki--Ree groups, $`q = p^{2m+1}`$ with $`m \ge 1`$). Observe first that **$`2f \le q`$ for every prime power* $`q = p^f`$*: for $`p = 2`$, $`2 \cdot 1 = 2`$, $`2 \cdot 2 = 4`$, and $`2^f > 2f`$ for $`f \ge 3`$ by induction; for $`p \ge 3`$, $`3^f > 2f`$ for all $`f \ge 1`$. Similarly $`6f < q^3`$ and $`3f < q^2`$ for all $`q = p^f \ge 2`$ (at $`q = 2, f = 1`$: $`6 < 8`$ and $`3 < 4`$; for $`q \ge 3`$: $`6f \le 3q \le q^2 < q^3`$ and $`3f \le \frac{3}{2}q < q^2`$).

We verify $`|\mathrm{Aut}(S)|_{p'} = |S|_{p'} \cdot |\mathrm{Out}(S)|_{p'} < |S|_p^2`$ directly from the standard order and outer-automorphism formulas (Carter, *Simple Groups of Lie Type*; Gorenstein--Lyons--Solomon, Vol. 3, Table 2.2 and Theorem 2.5.12), noting that the diagonal-automorphism order $`d`$ is always coprime to $`p`$ and cancels the denominator $`d`$ in $`|S|_{p'}`$:

1. $`A_\ell(q) = \mathrm{PSL}_{\ell+1}(q)`$ ($`\ell \ge 2`$): $`|S|_p = q^{\ell(\ell+1)/2}`$, $`|S|_{p'} = \frac{1}{d}\prod_{i=2}^{\ell+1}(q^i - 1)`$, $`|\mathrm{Out}(S)| = 2df`$ ($`d = \gcd(\ell+1, q-1)`$). Cancelling $`d`$ and using $`(2f)_{p'} \le 2f \le q`$,
   

```math
|\mathrm{Aut}(S)|_{p'} \le 2f \prod_{i=2}^{\ell+1}(q^i - 1) < q \cdot q^{\ell(\ell+3)/2} = q^{1 + \ell(\ell+3)/2} \le q^{\ell(\ell+1)} = |S|_p^2,
```

   since $`\ell(\ell+1) - \big(1 + \frac{\ell(\ell+3)}{2}\big) = \frac{(\ell-2)(\ell+1)}{2} \ge 0`$ for all $`\ell \ge 2`$.

2. $`B_\ell(q)`$ ($`\ell \ge 2`$, excluding non-simple $`B_2(2) \cong S_6`$) and $`C_\ell(q)`$ ($`\ell \ge 3`$): $`|S|_p = q^{\ell^2}`$, $`|S|_{p'} = \frac{1}{d}\prod_{i=1}^\ell (q^{2i} - 1)`$, $`|\mathrm{Out}(S)| = gdf`$ where $`d = \gcd(2, q-1)`$ and $`g = 2`$ if $`S = B_2(2^f)`$, else $`g = 1`$. Cancelling $`d`$ and using $`(gf)_{p'} \le 2f \le q`$,
   

```math
|\mathrm{Aut}(S)|_{p'} < q \cdot q^{\ell(\ell+1)} = q^{\ell^2 + \ell + 1} < q^{2\ell^2} = |S|_p^2,
```

   since $`2\ell^2 - (\ell^2 + \ell + 1) = \ell^2 - \ell - 1 \ge 1`$ for all $`\ell \ge 2`$.

3. $`D_\ell(q)`$ ($`\ell \ge 4`$): $`|S|_p = q^{\ell(\ell-1)}`$, $`|S|_{p'} = \frac{1}{d}(q^\ell - 1)\prod_{i=1}^{\ell-1}(q^{2i} - 1)`$, $`|\mathrm{Out}(S)| = gdf`$ where $`d = \gcd(4, q^\ell - 1)`$ and $`g = 6`$ ($`\ell = 4`$) or $`g = 2`$ ($`\ell \ge 5`$). Cancelling $`d`$ and using $`(gf)_{p'} \le 6f < q^3`$,
   

```math
|\mathrm{Aut}(S)|_{p'} < q^3 \cdot q^{\ell^2} = q^{\ell^2 + 3} < q^{2\ell^2 - 2\ell} = |S|_p^2,
```

   since $`2\ell^2 - 2\ell - (\ell^2 + 3) = (\ell - 3)(\ell + 1) \ge 5 > 0`$ for all $`\ell \ge 4`$.

4. $`{}^2A_\ell(q) = \mathrm{PSU}_{\ell+1}(q)`$ ($`\ell \ge 2`$, excluding solvable $`{}^2A_2(2)`$): $`|S|_p = q^{\ell(\ell+1)/2}`$, $`|S|_{p'} = \frac{1}{d}\prod_{i=2}^{\ell+1}(q^i - (-1)^i)`$, $`|\mathrm{Out}(S)| = 2df`$ ($`d = \gcd(\ell+1, q+1)`$). For every integer $`k \ge 1`$ and $`q \ge 2`$,
   

```math
(q^{2k} - 1)(q^{2k+1} + 1) = q^{4k+1} - q^{2k+1} + q^{2k} - 1 < q^{4k+1}.
```

   Pairing $`(2,3), (4,5), \dots`$ (and noting that if $`\ell`$ is odd the unpaired final factor $`q^{\ell+1} - 1 < q^{\ell+1}`$ has even exponent), we obtain $`\prod_{i=2}^{\ell+1}(q^i - (-1)^i) < q^{\ell(\ell+3)/2}`$. Cancelling $`d`$ and using $`(2f)_{p'} \le 2f \le q`$,
   

```math
|\mathrm{Aut}(S)|_{p'} < q \cdot q^{\ell(\ell+3)/2} \le q^{\ell(\ell+1)} = |S|_p^2.
```

5. $`{}^2D_\ell(q)`$ ($`\ell \ge 4`$): $`|S|_p = q^{\ell(\ell-1)}`$, $`|S|_{p'} = \frac{1}{d}(q^\ell + 1)\prod_{i=1}^{\ell-1}(q^{2i} - 1)`$, $`|\mathrm{Out}(S)| = 2df`$ ($`d = \gcd(4, q^\ell + 1)`$). Since $`\ell \ge 4 > 2`$, $`(q^\ell + 1)(q^2 - 1) = q^{\ell+2} - q^\ell + q^2 - 1 < q^{\ell+2}`$. Cancelling $`d`$ and using $`(2f)_{p'} \le q`$,
   

```math
|\mathrm{Aut}(S)|_{p'} < q \cdot q^{\ell^2} = q^{\ell^2 + 1} < q^{2\ell^2 - 2\ell} = |S|_p^2.
```

6. **Exceptional untwisted ($`G_2(q)`$ for $`q \ge 3`$, $`F_4(q)`$, $`E_6(q)`$, $`E_7(q)`$, $`E_8(q)`$):** Denoting the number of positive roots by $`N`$ and the sum of fundamental degrees by $`D = \sum d_i`$, we have $`(N, D) = (6, 8), (24, 28), (36, 42), (63, 70), (120, 128)`$ respectively. In each case the diagonal order $`d`$ cancels, $`(gf)_{p'} \le 2f \le q`$ (where $`g \le 2`$), and $`1 + D < 2N`$, giving $`|\mathrm{Aut}(S)|_{p'} < q^{1 + D} < q^{2N} = |S|_p^2`$.

7. **Exceptional twisted:**
   - $`{}^3D_4(q)`$: $`|S|_p = q^{12}`$, $`|\mathrm{Out}(S)| = 3f < q^2`$, and $`(q^8 + q^4 + 1)(q^2 - 1) = q^{10} - q^8 + q^6 - q^4 + q^2 - 1 < q^{10}`$, so $`|\mathrm{Aut}(S)|_{p'} < q^2 \cdot q^{10} (q^6 - 1) < q^{18} < q^{24} = |S|_p^2`$.
   - $`{}^2E_6(q)`$: $`|S|_p = q^{36}`$, $`d = \gcd(3, q+1)`$ cancels, $`(2f)_{p'} \le q`$. Pairing $`(q^2 - 1)(q^5 + 1) < q^7`$ and $`(q^8 - 1)(q^9 + 1) < q^{17}`$ gives $`|\mathrm{Aut}(S)|_{p'} < q \cdot q^{7 + 6 + 17 + 12} = q^{43} < q^{72} = |S|_p^2`$.
   - $`{}^2B_2(q)`$ ($`q = 2^{2m+1}`$, $`m \ge 1`$): $`|S|_2 = q^2`$, $`|\mathrm{Out}(S)| = 2m+1 < q`$, and $`(q^2 + 1)(q - 1) = q^3 - q^2 + q - 1 < q^3`$, so $`|\mathrm{Aut}(S)|_{2'} < q \cdot q^3 = q^4 = |S|_2^2`$.
   - $`{}^2G_2(q)`$ ($`q = 3^{2m+1}`$, $`m \ge 1`$): $`|S|_3 = q^3`$, $`|\mathrm{Out}(S)| = 2m+1 < q`$, and $`(q^3 + 1)(q - 1) < q^4`$, so $`|\mathrm{Aut}(S)|_{3'} < q \cdot q^4 = q^5 < q^6 = |S|_3^2`$.
   - $`{}^2F_4(q)`$ ($`q = 2^{2m+1}`$, $`m \ge 1`$): $`|S|_2 = q^{12}`$, $`|\mathrm{Out}(S)| = 2m+1 < q`$, and $`(q^6 + 1)(q^4 - 1)(q^3 + 1)(q - 1) < q^{10} \cdot q^4 = q^{14}`$ (using $`(q^6+1)(q^4-1) < q^{10}`$ and $`(q^3+1)(q-1) < q^4`$), so $`|\mathrm{Aut}(S)|_{2'} < q^{15} < q^{24} = |S|_2^2`$. $`\square`$

### Lemma 2.3 (Fermat-Power $`\mathrm{PSL}_2(2^k + 1)`$ for $`p = 2`$)
*Let $`q = r^f = 2^k + 1`$ be an odd prime power with $`k \ge 2`$, and let $`S = \mathrm{PSL}_2(q)`$. Then $`|\mathrm{Aut}(S)|_{2'} < |S|_2^2`$.*

*Proof.* First, $`f`$ must be a power of $`2`$: if $`b \ge 3`$ were an odd divisor of $`f`$, then $`(r^f - 1)/(r^{f/b} - 1) = \sum_{j=0}^{b-1} r^{jf/b} > 1`$ would be a sum of $`b`$ odd integers, hence odd, contradicting that it divides $`r^f - 1 = 2^k`$. Thus $`|\mathrm{Out}(S)| = 2f`$ is a power of $`2`$, so $`|\mathrm{Out}(S)|_{2'} = 1`$. Next,

```math
|S| = \frac{q(q - 1)(q + 1)}{2} = (2^k + 1) \cdot 2^k \cdot (2^{k-1} + 1).
```

Since $`k \ge 2`$, both $`2^k + 1`$ and $`2^{k-1} + 1`$ are odd, so $`|S|_2 = 2^k`$ and

```math
|\mathrm{Aut}(S)|_{2'} = |S|_{2'} = (2^k + 1)(2^{k-1} + 1) = 2^{2k-1} + 3 \cdot 2^{k-1} + 1 < 2^{2k} = |S|_2^2,
```

because $`2^{2k} - (2^{2k-1} + 3 \cdot 2^{k-1} + 1) = 2^{k-1}(2^k - 3) - 1 \ge 2(4 - 3) - 1 = 1 > 0`$. $`\square`$

### Lemma 2.4 (Classification of Simple Groups with $`M_p(S) = 1`$ Outside $`I_0`$)
*Let $`S`$ be a finite non-abelian simple group with $`p \mid |S|`$. Suppose $`M_p(S) = 1`$ and $`|\mathrm{Aut}(S)|_{p'} > |S|_p^2`$. Then $`p = 2`$ and $`S \cong \mathrm{PSL}_2(2^f)`$ for some $`f \ge 3`$ having an odd prime divisor.*

*Proof.*
**Case 1: $`p`$ is odd.** Since $`M_p(S) = 1`$, every $`p'`$-subgroup of $`S`$ is abelian; in particular, Sylow $`2`$-subgroups of $`S`$ are abelian. By Walter's theorem [Ann. of Math. 89 (1969), 405--514] together with Bombieri's elimination of non-Ree groups of Ree type [Invent. Math. 58 (1980), 77--100] (indeed the involution-centralizer argument below applies to any group of Ree type directly), $`S`$ is isomorphic to one of:
- $`\mathrm{PSL}_2(2^f)`$ ($`f \ge 2`$): contains non-abelian dihedral subgroups $`D_{2(2^f - 1)}`$ and $`D_{2(2^f + 1)}`$, whose odd parts $`2^f - 1`$ and $`2^f + 1`$ are coprime; hence at least one is a non-abelian $`p'`$-subgroup.
- $`\mathrm{PSL}_2(q)`$ ($`q \equiv 3, 5 \pmod 8`$, $`q \ge 5`$): for $`q = 5`$, $`\mathrm{PSL}_2(5) \cong \mathrm{PSL}_2(4)`$ is covered above; for $`q \ge 11`$, $`S`$ contains non-abelian dihedral subgroups $`D_{q-1}`$ and $`D_{q+1}`$ with $`\gcd(q - 1, q + 1) = 2`$, so at least one is a non-abelian $`p'`$-subgroup.
- $`J_1`$: contains $`\mathrm{PSL}_2(11)`$ (ATLAS), covered above.
- $`{}^2G_2(3^{2m+1})`$ ($`m \ge 1`$): the centralizer of an involution is $`C_2 \times \mathrm{PSL}_2(3^{2m+1})`$ with $`3^{2m+1} \ge 27 \equiv 3 \pmod 8`$, covered above.

Thus no simple group has $`M_p(S) = 1`$ when $`p`$ is odd.

**Case 2: $`p = 2`$.** Here every odd-order subgroup of $`S`$ is abelian. We inspect the CFSG families:
- *Alternating groups $`A_n`$ ($`n \ge 5`$):* For $`n = 5, 6`$, $`|\mathrm{Aut}(A_5)|_{2'} = 15 < 16 = |A_5|_2^2`$ and $`|\mathrm{Aut}(A_6)|_{2'} = 45 < 64 = |A_6|_2^2`$. For $`n \ge 7`$, $`A_7 \le A_n`$ contains the non-abelian odd-order Frobenius group $`F_{21} = C_7 \rtimes C_3 = \langle (1\,2\,3\,4\,5\,6\,7), (2\,3\,5)(4\,7\,6) \rangle`$, so $`M_2(A_n) \ge 3 > 1`$.
- *Sporadic groups and the Tits group $`{}^2F_4(2)'`$ (27 groups):* For every such group, $`|\mathrm{Out}(S)| \in \{1, 2\}`$, so $`|\mathrm{Aut}(S)|_{2'} = |S|_{2'}`$. Direct inspection of the exact orders shows $`|S|_{2'} < |S|_2^2`$ for the $`12`$ groups $`M_{12}, M_{22}, M_{24}, J_2, \mathrm{Co}_2, \mathrm{Co}_1, \mathrm{HS}, \mathrm{Suz}, \mathrm{Ru}, \mathrm{Fi}_{22}, \mathbb{B}, {}^2F_4(2)'`$. Each of the remaining $`15`$ sporadic groups contains a non-abelian odd-order subgroup (from the *ATLAS of Finite Groups*, Conway et al. 1985):
  - $`M_{11} \supset \mathrm{PSL}_2(11) \supset C_{11} \rtimes C_5`$;
  - $`M_{23} \supset C_{23} \rtimes C_{11}`$;
  - $`J_1 \supset \mathrm{PSL}_2(11) \supset C_{11} \rtimes C_5`$;
  - $`J_3 \supset \mathrm{PSL}_2(19) \supset C_{19} \rtimes C_9`$;
  - $`J_4 \supset \mathrm{PSU}_3(11) \supset 11^{1+2}`$ (non-abelian Sylow $`11`$-subgroup);
  - $`\mathrm{Co}_3 \supset M_{23} \supset C_{23} \rtimes C_{11}`$;
  - $`\mathrm{McL} \supset \mathrm{PSU}_3(5) \supset 5^{1+2}`$ (non-abelian Sylow $`5`$-subgroup);
  - $`\mathrm{He} \supset 7^2 : 2.\mathrm{PSL}_2(7) = 7^2 : \mathrm{SL}_2(7) \supset 7^{1+2}_+`$ (non-abelian Sylow $`7`$-subgroup);
  - $`\mathrm{O'N} \supset \mathrm{PSL}_3(7) \supset 7^{1+2}_+`$ (also $`\mathrm{O'N} \supset J_1 \supset C_{11} \rtimes C_5`$);
  - $`\mathrm{Fi}_{23} \supset \Omega_7(3) \supset U(\Omega_7(3))`$ (non-abelian Sylow $`3`$-subgroup of order $`3^9`$);
  - $`\mathrm{Fi}_{24}' \supset \mathrm{Fi}_{23} \supset U(\Omega_7(3))`$;
  - $`\mathrm{HN} \supset A_{12} \supset F_{21}`$;
  - $`\mathrm{Ly} \supset 67:22 \supset C_{67} \rtimes C_{11}`$ (also $`G_2(5) \supset U(G_2(5))`$);
  - $`\mathrm{Th} \supset G_2(3) \supset U(G_2(3))`$ (non-abelian Sylow $`3`$-subgroup of order $`3^6`$);
  - $`\mathbb{M} \supset 3.\mathrm{Fi}_{24}'`$, in which the full preimage of $`F_{21} \le A_7 \le \mathrm{Sp}_8(2) \le \mathrm{Fi}_{23} \le \mathrm{Fi}_{24}'`$ has odd order $`63`$ and surjects onto the non-abelian group $`F_{21}`$, hence is non-abelian of odd order.
- *Simple groups of Lie type in characteristic $`2`$:* By Lemma 2.2, every such group except $`\mathrm{PSL}_2(2^f)`$ ($`f \ge 2`$) satisfies $`|\mathrm{Aut}(S)|_{2'} < |S|_2^2`$. For $`S = \mathrm{PSL}_2(2^f)`$, $`|\mathrm{Aut}(S)| = 2^f(2^{2f} - 1) \cdot f`$; if $`f`$ is a power of $`2`$, then $`|\mathrm{Aut}(S)|_{2'} = 2^{2f} - 1 < 2^{2f} = |S|_2^2`$. Hence $`f`$ must have an odd prime divisor (so $`f \ge 3`$).
- *Simple groups of Lie type in odd characteristic $`r`$:* The four derived-group exceptions $`B_2(2)' \cong A_6`$, $`G_2(2)' \cong \mathrm{PSU}_3(3)`$, $`{}^2G_2(3)' \cong \mathrm{PSL}_2(8)`$, and $`{}^2F_4(2)'`$ are already covered as alternating, $`{}^2A_2(3)`$, char-$`2`$, and Tits groups. If $`S \not\cong \mathrm{PSL}_2(q)`$, then as established in Lemma 2.5(d) below, a Sylow $`r`$-subgroup $`U`$ of $`S`$ contains a non-abelian $`r`$-subgroup $`U_0`$ (of odd order, since $`r`$ is odd), contradicting $`M_2(S) = 1`$. If $`S \cong \mathrm{PSL}_2(q)`$ ($`q = r^f \ge 5`$), its Borel subgroup $`\mathbb{F}_q \rtimes C_{(q-1)/2}`$ contains the Frobenius subgroup $`\mathbb{F}_q \rtimes C_{((q-1)/2)_{2'}}`$ of odd order, which is non-abelian unless $`((q-1)/2)_{2'} = 1`$, i.e., $`q = 2^k + 1`$ ($`k \ge 2`$). By Lemma 2.3, every such $`\mathrm{PSL}_2(2^k + 1)`$ satisfies $`|\mathrm{Aut}(S)|_{2'} < |S|_2^2`$. $`\square`$

### Lemma 2.5 (Bounds for Simple Groups with $`M_p(S) \le J`$)
*Let $`S`$ be a finite non-abelian simple group with $`M_p(S) \le J`$ ($`J \ge 1`$).*
- *(a) **Alternating groups ($`S = A_n`$, $`n \ge 5`$):** $`n \le 7 \lfloor \log_2 J \rfloor + 6`$, hence $`|\mathrm{Aut}(S)| \le 2(7 \lfloor \log_2 J \rfloor + 6)!`$.*
- *(b) **Sporadic groups and $`{}^2F_4(2)'`$:** $`|\mathrm{Aut}(S)| \le |\mathbb{M}|`$.*
- *(c) **Cross-characteristic $`\mathrm{PSL}_2(q)`$ ($`q = r^f \ge 4`$, $`r \neq p`$):** $`|S|_{p'} < 27 J^3 |S|_p^2`$ and $`|\mathrm{Out}(S)|_{p'} \le 2(p - 1)(\lfloor \log_2(2J) \rfloor + 1)`$.*
- *(d) **All other cross-characteristic Lie-type groups $`S = {}^d X_\ell(q)`$ ($`q = r^f`$, $`r \neq p`$, $`S \not\cong \mathrm{PSL}_2(q')`$):** $`q \le 3J`$ and $`\ell \le 3 \lfloor \log_2 J \rfloor + 3`$; hence $`|\mathrm{Aut}(S)| < (3J)^{4 L^2}`$ where $`L := \max(8, 3 \lfloor \log_2 J \rfloor + 3)`$.*

*Proof.*
**(a)** If $`p = 2`$, taking $`k = \lfloor n/7 \rfloor`$ disjoint $`7`$-element blocks gives $`F_{21}^k \le A_n`$ (odd order, with $`M_2(F_{21}) = 3`$). By Lemma 2.1(1), $`3^k \le J`$, so $`n \le 7 \lfloor \log_3 J \rfloor + 6 \le 7 \lfloor \log_2 J \rfloor + 6`$. If $`p`$ is odd, note $`A_6`$ contains $`D_8 = \langle (1\,2\,3\,4)(5\,6), (1\,3)(5\,6) \rangle`$ (a $`2`$-group, hence $`p'`$-group, with $`M_p(D_8) = 2`$). Taking $`k = \lfloor n/6 \rfloor`$ disjoint $`6`$-element blocks gives $`D_8^k \le A_n`$, so $`2^k \le J`$ and $`n \le 6 \lfloor \log_2 J \rfloor + 5 \le 7 \lfloor \log_2 J \rfloor + 6`$. Finally, $`|\mathrm{Aut}(A_n)| = n!`$ for $`n \neq 6`$ and $`|\mathrm{Aut}(A_6)| = 2 \cdot 6!`$, giving $`|\mathrm{Aut}(A_n)| \le 2 n!`$.

**(b)** There are $`27`$ such groups, each with $`|\mathrm{Out}(S)| \le 2`$, and the Monster $`\mathbb{M}`$ (with $`|\mathrm{Out}(\mathbb{M})| = 1`$) strictly maximizes $`|\mathrm{Aut}(S)|`$.

**(c)** Let $`S = \mathrm{PSL}_2(q)`$ with $`q = r^f \ge 4`$, $`r \neq p`$, and $`d := \gcd(2, q - 1) \in \{1, 2\}`$. The Borel subgroup $`B = U \rtimes T \le S`$ has $`U \cong (\mathbb{F}_q, +)`$ and $`T \cong C_{(q-1)/d}`$ acting freely on $`U \setminus \{0\}`$ (via $`x \mapsto \lambda^2 x`$ for $`\lambda \in \mathbb{F}_q^\times / \{\pm 1\}`$). Let $`T_{p'} \le T`$ be the Hall $`p'`$-subgroup of $`T`$, of order $`m := ((q-1)/d)_{p'}`$. Since $`r \neq p`$, $`H := U \rtimes T_{p'}`$ is a $`p'`$-subgroup of $`S`$. Let $`A \le H`$ be any abelian subgroup. If $`A \cap U = 1`$, then $`A`$ injects into $`H/U \cong T_{p'}`$, so $`[H : A] \ge |U| = q > m`$. If $`A \cap U \neq 1`$, pick $`1 \neq u \in A \cap U`$; by freeness of the action, $`A \le C_H(u) = U`$, so $`[H : A] \ge [H : U] = m`$. Hence $`m \le M_p(S) \le J`$.

Since $`((q-1)/d)_p \mid |T|_p \mid |S|_p`$, we obtain

```math
q - 1 = d \cdot \left(\frac{q-1}{d}\right)_p \cdot m \le 2 J |S|_p \implies q \le 2J |S|_p + 1 \le 3J |S|_p.
```

Therefore $`|S|_p \cdot |S|_{p'} = |S| = q(q^2 - 1)/d < q^3 \le 27 J^3 |S|_p^3`$, and dividing by $`|S|_p`$ gives $`|S|_{p'} < 27 J^3 |S|_p^2`$.

For $`|\mathrm{Out}(S)|_{p'} = (df)_{p'} \le 2 f_{p'}`$, write $`q - 1 = r^f - 1 = d m p^v`$ ($`v \ge 0`$, $`m \le J`$) and $`f = p^s b`$ with $`b = f_{p'}`$ ($`p \nmid b`$), $`k := p^s`$:
- If $`v = 0`$: $`2^f \le r^f = dm + 1 \le 2J + 1 < 4J`$, so $`b \le f \le \lfloor \log_2(2J) \rfloor + 1 \le (p - 1)(\lfloor \log_2(2J) \rfloor + 1)`$.
- If $`v \ge 1`$ and $`p = 2`$: $`r \ge 3`$ and $`b`$ are odd, so $`(r^{bk} - 1)/(r^k - 1) = \sum_{j=0}^{b-1} r^{jk}`$ is odd and divides $`r^f - 1 = 2^{v+1} m`$, hence divides $`m \le J`$. If $`b \ge 2`$, then $`2^{b-1} < 3^{b-1} \le r^{(b-1)k} < m \le J`$, giving $`b \le \lfloor \log_2 J \rfloor + 1 \le (2 - 1)(\lfloor \log_2(2J) \rfloor + 1)`$.
- If $`v \ge 1`$ and $`p`$ is odd: since $`p \mid r^{bk} - 1`$, $`b_0 := \mathrm{ord}_p(r^k)`$ divides $`\gcd(b, p - 1)`$, so $`1 \le b_0 \le p - 1`$. Put $`k' := b_0 k`$ and $`b' := b / b_0`$; then $`r^{k'} \equiv 1 \pmod p`$ and $`p \nmid b'`$. Hence
  

```math
\frac{r^f - 1}{r^{k'} - 1} = \sum_{j=0}^{b'-1} (r^{k'})^j \equiv b' \not\equiv 0 \pmod p,
```

  so this quotient is coprime to $`p`$ and divides $`r^f - 1 = d m p^v`$, hence divides $`dm \le 2J`$. If $`b' \ge 2`$, then $`2^{b'-1} \le r^{(b'-1)k'} < (r^f - 1)/(r^{k'} - 1) \le 2J`$, giving $`b' \le \lfloor \log_2(2J) \rfloor + 1`$, and thus $`b = b_0 b' \le (p - 1)(\lfloor \log_2(2J) \rfloor + 1)`$.

In all cases, $`|\mathrm{Out}(S)|_{p'} \le 2 b \le 2(p - 1)(\lfloor \log_2(2J) \rfloor + 1)`$.

**(d)** Let $`S = {}^d X_\ell(q)`$ ($`q = r^f`$, $`r \neq p`$) be any simple group of Lie type not isomorphic to $`\mathrm{PSL}_2(q')`$ (note that the four non-simple derived-group cases $`B_2(2)' \cong A_6`$, $`G_2(2)' \cong \mathrm{PSU}_3(3)`$, $`{}^2G_2(3)' \cong \mathrm{PSL}_2(8)`$, and $`{}^2F_4(2)'`$ are already handled in (a), (b), (c), or as $`{}^2A_2(3)`$). Because $`r \neq p`$, every $`r`$-subgroup of $`S`$ is a $`p'`$-subgroup, so for any $`r`$-subgroup $`U_0 \le S`$ we have $`J \ge M_p(S) \ge M_p(U_0)`$.

*Step (d1): Bounding $`q \le 3J`$ via five explicit rank-1/2 unipotent groups.* We compute $`\kappa`$ (Lemma 2.1(2)) for five unipotent $`r`$-groups:
1. $`\mathrm{Heis}_3(q)`$ (order $`q^3`$, elements $`(a,b,c) \in \mathbb{F}_q^3`$ with $`(a,b,c)(a',b',c') = (a+a', b+b', c+c'+ab')`$): $`Z = \{(0,0,c)\}`$; for $`(a,b) \neq (0,0)`$, $`[(a,b,c),(a',b',c')] = (0,0, ab'-ba')`$ surjects onto $`Z`$ of size $`q`$, so $`\kappa(\mathrm{Heis}_3(q)) = q`$.
2. $`U(\mathrm{Sp}_4(q))`$ (order $`q^4`$, upper unitriangular matrices preserving the skew form $`\mathrm{antidiag}(1,1,-1,-1)`$): the positive roots of $`B_2`$ are $`\alpha, \beta, \alpha+\beta, 2\alpha+\beta`$, with $`[x_\alpha(t), x_\beta(u)] = x_{\alpha+\beta}(\pm tu) x_{2\alpha+\beta}(\pm t^2 u)`$ and $`[x_\alpha(t), x_{\alpha+\beta}(v)] = x_{2\alpha+\beta}(\pm 2tv)`$. If $`q`$ is even, $`Z = X_{\alpha+\beta} X_{2\alpha+\beta}`$; for $`x = x_\alpha(t) x_\beta(u) z \notin Z`$ we have $`(t,u) \neq (0,0)`$, and the $`X_{\alpha+\beta}`$-coordinate of $`[x, x_\alpha(t')x_\beta(u')]`$ is $`tu' - ut'`$, taking all $`q`$ values in $`\mathbb{F}_q`$. If $`q`$ is odd, $`Z = X_{2\alpha+\beta}`$; for $`x = x_\alpha(t)x_\beta(u)x_{\alpha+\beta}(v)z \notin Z`$, either $`(t,u) \neq (0,0)`$ (same argument) or $`t = u = 0, v \neq 0`$, in which case $`[x_{\alpha+\beta}(v), x_\alpha(t')] = x_{2\alpha+\beta}(\mp 2vt')`$ takes all $`q`$ values (since $`2 \neq 0`$ in $`\mathbb{F}_q`$). Hence $`\kappa(U(\mathrm{Sp}_4(q))) = q`$ for all $`q \ge 2`$.
3. $`U(\mathrm{SU}_3(q))`$ (order $`q^3`$, pairs $`(a,b) \in \mathbb{F}_{q^2}^2`$ with $`b + b^q + a^{q+1} = 0`$ and $`(a,b)(a',b') = (a+a', b+b'-aa'^q)`$): $`Z = \{(0,b) : b+b^q = 0\}`$ has order $`q`$; for $`a \neq 0`$, $`[(a,b),(a',b')] = (0, a'a^q - aa'^q) = (0, y^q - y)`$ where $`y = aa'^q`$ ranges over $`\mathbb{F}_{q^2}`$, and $`\ker(y \mapsto y^q - y) = \mathbb{F}_q`$ has size $`q`$, so the image has size $`q^2/q = q`$. Hence $`\kappa(U(\mathrm{SU}_3(q))) = q`$.
4. $`U({}^2B_2(q))`$ ($`q = 2^{2m+1}, m \ge 1`$, $`\theta = 2^{m+1}`$ so $`x^{\theta^2} = x^2`$ on $`\mathbb{F}_q`$; order $`q^2`$, $`(a,b)(c,d) = (a+c, b+d+ac^\theta)`$): $`Z = \{(0,b)\}`$; for $`a \neq 0`$, $`[(a,b),(c,d)] = (0, ac^\theta + ca^\theta)`$. Putting $`w = c/a`$, $`ac^\theta + ca^\theta = 0 \iff w^\theta = w \implies w^2 = w \iff w \in \mathbb{F}_2`$, so the kernel has size $`2`$ and the image has size $`q/2`$. Hence $`\kappa(U({}^2B_2(q))) = q/2`$.
5. $`U({}^2G_2(q))`$ ($`q = 3^{2m+1}, m \ge 1`$, $`\theta = 3^{m+1}`$ so $`x^{\theta^2} = x^3`$ on $`\mathbb{F}_q`$; order $`q^3`$): by Ree [Amer. J. Math. 83 (1961)] and Ward [Trans. Amer. Math. Soc. 121 (1966), Lemma 1], the center $`Z`$ has order $`q`$ and the quotient $`U/Z`$ has order $`q^2`$ with multiplication $`(a,b)(c,d) = (a+c, b+d + ac^\theta)`$. For any abelian subgroup $`A \le U`$, its image $`\bar{A} = AZ/Z \le U/Z`$ is abelian with $`[U : A] \ge [U/Z : \bar{A}] \ge \kappa(U/Z)`$. In $`U/Z`$, for $`a \neq 0`$, $`[(a,b),(c,d)] = (0, ac^\theta - ca^\theta)`$ vanishes iff $`(c/a)^\theta = c/a`$, which forces $`(c/a)^3 = c/a`$, i.e., $`c/a \in \mathbb{F}_3`$ (size $`3`$); hence $`\kappa(U/Z) = q/3`$. (In fact, using the full group law of $`U({}^2G_2(q))`$, $`\kappa(U) = q`$.)

Every simple group of Lie type $`S \not\cong \mathrm{PSL}_2(q)`$ embeds at least one of these five $`r`$-groups faithfully (since the center of the corresponding universal group has order coprime to $`r`$, every $`r`$-subgroup embeds faithfully into the simple quotient):
- $`\mathrm{Heis}_3(q)`$ embeds into: $`A_\ell(q)`$ ($`\ell \ge 2`$, upper $`3 \times 3`$ block); $`B_\ell(q)`$ ($`\ell \ge 3`$), $`C_\ell(q)`$ ($`\ell \ge 3`$), $`D_\ell(q)`$ ($`\ell \ge 4`$), and $`{}^2D_\ell(q)`$ ($`\ell \ge 4`$) via the perfect subgroup $`\mathrm{SL}_m(q)`$ ($`m \ge 3`$) acting as $`(g, (g^T)^{-1})`$ on a hyperbolic subspace $`W \oplus W^*`$ of maximal totally singular dimension $`m \in \{\ell, \ell - 1\}`$ (landing automatically in $`\Omega(V) = O(V)'`$ for orthogonal groups); $`E_6(q), E_7(q), E_8(q), F_4(q), G_2(q)`$ via a long-root $`A_2`$ subsystem (all structure constants $`\pm 1`$, valid in every characteristic); $`{}^2E_6(q)`$ via the two diagram-fixed simple roots $`\alpha_2, \alpha_4`$ spanning an untwisted $`A_2`$ subsystem over $`\mathbb{F}_q`$; and $`{}^3D_4(q)`$ via $`G_2(q) = C_{D_4(q)}(\gamma) \le {}^3D_4(q)`$.
- $`U(\mathrm{Sp}_4(q))`$ embeds into $`B_2(q) = \mathrm{PSp}_4(q)`$ ($`q \ge 3`$).
- $`U(\mathrm{SU}_3(q))`$ embeds into $`{}^2A_\ell(q) = \mathrm{PSU}_{\ell+1}(q)`$ ($`\ell \ge 2`$, orthogonal summand of dimension $`3`$).
- $`U({}^2B_2(q))`$ embeds into $`{}^2B_2(q)`$ and into $`{}^2F_4(q)`$ (via the Levi subgroup $`{}^2B_2(q)`$ of the parabolic corresponding to the swapped middle pair $`\{\alpha_2, \alpha_3\}`$ of $`F_4`$).
- $`U({}^2G_2(q))`$ embeds into $`{}^2G_2(q)`$.

Thus $`J \ge M_p(S) \ge q/3`$, giving $`q \le 3J`$.

*Step (d2): Bounding the rank $`\ell \le 3 \lfloor \log_2 J \rfloor + 3`$.* Exceptional types have $`\ell \le 8`$. For the six classical families, disjoint block embeddings give faithful $`r`$-subgroups of $`S`$:
- $`A_\ell(q)`$ ($`\ell \ge 2`$): $`\mathrm{Heis}_3(q)^k \hookrightarrow S`$ with $`k = \lfloor (\ell + 1)/3 \rfloor`$ (disjoint $`3`$-dimensional summands).
- $`{}^2A_\ell(q)`$ ($`\ell \ge 2`$): $`U(\mathrm{SU}_3(q))^k \hookrightarrow S`$ with $`k = \lfloor (\ell + 1)/3 \rfloor`$ (orthogonal $`3`$-dimensional Hermitian summands, as every non-degenerate Hermitian space over $`\mathbb{F}_{q^2}`$ has an orthonormal basis).
- $`C_\ell(q)`$ ($`\ell \ge 2`$): $`U(\mathrm{Sp}_4(q))^k \hookrightarrow S`$ with $`k = \lfloor \ell/2 \rfloor`$ (orthogonal $`4`$-dimensional symplectic summands).
- $`B_\ell(q)`$ ($`\ell \ge 3`$), $`D_\ell(q)`$ ($`\ell \ge 4`$), $`{}^2D_\ell(q)`$ ($`\ell \ge 4`$): $`\mathrm{Heis}_3(q)^k \le \mathrm{SL}_m(q) \hookrightarrow S`$ with $`m \in \{\ell, \ell - 1\}`$ and $`k = \lfloor m/3 \rfloor \ge \lfloor (\ell - 1)/3 \rfloor`$.

In every case, Lemma 2.1 yields $`2^k \le q^k \le J`$, so $`k \le \lfloor \log_2 J \rfloor`$, whence $`\ell \le 3 \lfloor \log_2 J \rfloor + 3`$.

Finally, let $`L := \max(8, 3 \lfloor \log_2 J \rfloor + 3)`$. For every simple group of Lie type of rank $`\ell \le L`$ over $`\mathbb{F}_q`$, the algebraic group dimension is $`\le \max(248, 2L^2 + L) \le 4L^2 - 4`$, so $`|\mathrm{Aut}(S)| = |S| \cdot |\mathrm{Out}(S)| < q^{4L^2} \le (3J)^{4L^2}`$. $`\square`$

---

## 4. Outer Automorphism Bounds on $`\bar{K}`$

Returning to Proposition 1.5(4), let $`E = \mathrm{Soc}(\bar{R}) = S_1 \times \cdots \times S_t`$. Partition $`\{1, \dots, t\} = I_0 \sqcup I_1 \sqcup I_2`$ by:

```math
I_0 := \{i : |\mathrm{Aut}(S_i)|_{p'} \le |S_i|_p^2\}, \qquad I_1 := \{i \notin I_0 : M_p(S_i) = 1\}, \qquad I_2 := \{i \notin I_0 : M_p(S_i) \ge 2\}.
```

Let $`\bar{K}_0, \bar{K}_1, \bar{K}_2`$ denote the projections of $`\iota(\bar{K}) \le \prod_{i=1}^t \mathrm{Aut}(S_i)`$ onto $`\prod_{i \in I_0} \mathrm{Aut}(S_i)`$, $`\prod_{i \in I_1} \mathrm{Aut}(S_i)`$, and $`\prod_{i \in I_2} \mathrm{Aut}(S_i)`$, respectively. Since $`\iota(\bar{K}) \le \bar{K}_0 \times \bar{K}_1 \times \bar{K}_2`$, we have

```math
|\bar{K}|_{p'} \le |\bar{K}_0|_{p'} \cdot |\bar{K}_1|_{p'} \cdot |\bar{K}_2|_{p'}.
```

Immediately, by definition of $`I_0`$,

```math
|\bar{K}_0|_{p'} \le \prod_{i \in I_0} |\mathrm{Aut}(S_i)|_{p'} \le \prod_{i \in I_0} |S_i|_p^2.
```

We now bound $`|\bar{K}_1|_{p'}`$ and $`|\bar{K}_2|_{p'}`$.

### Lemma 3.1 (Outer Automorphisms on $`I_1`$: Torus Stabilization in $`\mathrm{P\Gamma L}_2(2^f)`$)
*We have $`|\bar{K}_1|_{p'} \le J^{\pi(J)} \prod_{i \in I_1} |S_i|_p^2`$. (In particular, if $`p`$ is odd, then $`I_1 = \varnothing`$ and $`|\bar{K}_1|_{p'} = 1`$.)*

*Proof.* By Lemma 2.4, if $`p`$ is odd then $`I_1 = \varnothing`$. Suppose $`p = 2`$ and $`I_1 \neq \varnothing`$; then every $`i \in I_1`$ satisfies $`S_i \cong \mathrm{PSL}_2(2^{f_i})`$ with $`f_i \ge 3`$. Put $`E_1 := \prod_{i \in I_1} \mathrm{Inn}(S_i) \trianglelefteq \bar{K}_1`$. Since $`|S_i|_{2'} = 2^{2f_i} - 1 < 2^{2f_i} = |S_i|_2^2`$, we have $`|E_1|_{2'} < \prod_{i \in I_1} |S_i|_2^2`$, and it suffices to prove $`|\bar{K}_1 / E_1|_{2'} \le J^{\pi(J)}`$.

Fix any odd prime $`q`$, and let $`Q \in \mathrm{Syl}_q(\bar{K})`$. Its image $`W := \pi_{I_1}(Q) E_1 / E_1`$ is a full Sylow $`q`$-subgroup of $`\bar{K}_1 / E_1 \le \prod_{i \in I_1} \mathrm{Out}(S_i) \cong \prod_{i \in I_1} C_{f_i}`$. We claim $`|W| \le J`$.

For each $`i \in I_1`$, the group $`S_i = \mathrm{PSL}_2(2^{f_i}) = \mathrm{SL}_2(2^{f_i})`$ has a unique conjugacy class $`\mathcal{T}_i^+`$ of maximal cyclic subgroups of order $`2^{f_i} - 1`$ (split tori, count $`2^{f_i - 1}(2^{f_i} + 1)`$) and a unique conjugacy class $`\mathcal{T}_i^-`$ of maximal cyclic subgroups of order $`2^{f_i} + 1`$ (non-split tori, count $`2^{f_i - 1}(2^{f_i} - 1)`$). Since $`2^{f_i} - 1 \ge 7`$ and $`2^{f_i} + 1 \ge 9`$, both classes are $`\mathrm{Aut}(S_i)`$-invariant. Because $`q`$ is odd and $`\gcd(2^{f_i} + 1, 2^{f_i} - 1) = 1`$, $`q`$ cannot divide both $`|\mathcal{T}_i^+|`$ and $`|\mathcal{T}_i^-|`$. Hence the $`q`$-group $`Q`$ fixes (i.e., normalizes) at least one torus $`T_i \in \mathcal{T}_i^+ \cup \mathcal{T}_i^-`$ for every $`i \in I_1`$.

Set $`T := \prod_{i \in I_1} T_i \le \prod_{i \in I_1} S_i \le E \le \bar{K}`$. Then $`T`$ is an abelian odd-order subgroup normalized by $`Q`$, so $`H := T \cdot Q \le \bar{K}`$ is a finite odd-order subgroup of $`\bar{R}`$. By Proposition 1.5(3), $`H`$ has an abelian subgroup $`A`$ of index $`[H : A] \le J`$. Let $`\bar{A} \le W`$ be the image of $`A`$ under the surjection $`H \to \bar{K}_1 / E_1`$ (whose image is $`W`$ since $`T \le E`$).

1. *Index product:* Since $`T \trianglelefteq H`$, we have $`[TA : A] = [T : A \cap T]`$. Since $`T`$ lies in the kernel of $`H \to W`$, $`[W : \bar{A}]`$ divides $`[H : TA]`$. Hence $`[W : \bar{A}] \cdot [T : A \cap T] \le [H : TA] \cdot [TA : A] = [H : A] \le J`$.
2. *Factoring the action through $`W`$:* Any element $`g \in Q`$ mapping to $`1`$ in $`\mathrm{Out}(S_i)`$ acts on $`S_i`$ as an odd-order inner element normalizing $`T_i`$. Since $`N_{S_i}(T_i) = D_{2|T_i|}`$ and $`|T_i|`$ is odd, every odd-order element of $`N_{S_i}(T_i)`$ lies in $`T_i = C_{S_i}(T_i)`$. Thus the conjugation action of $`Q`$ on $`T = \prod_{i \in I_1} T_i`$ factors coordinatewise through $`W \le \prod_{i \in I_1} \mathrm{Out}(S_i)`$. Moreover, for any $`a = t x \in A`$ ($`t \in T, x \in Q`$), since $`T`$ is abelian, conjugation by $`a`$ on $`A \cap T`$ agrees with conjugation by $`x`$, hence with the action of $`\bar{a} \in \bar{A}`$. Therefore $`A \cap T \le C_T(\bar{A}) = \prod_{i \in I_1} C_{T_i}(\bar{A}_i)`$, where $`\bar{A}_i \le \mathrm{Out}(S_i) \cong C_{f_i}`$ is the $`i`$-th projection of $`\bar{A}`$.
3. *Coordinatewise fixed-point index:* For each $`i \in I_1`$, let $`b := |\bar{A}_i|`$ (an odd power of $`q`$ dividing $`f_i`$) and $`k := f_i / b`$. We compute $`[T_i : C_{T_i}(\bar{A}_i)]`$:
   - If $`T_i \in \mathcal{T}_i^+`$ ($`|T_i| = 2^{bk} - 1`$): conjugating in $`S_i`$, $`T_i`$ consists of diagonal matrices $`\mathrm{diag}(\lambda, \lambda^{-1})`$ normalized by the standard Frobenius $`\sigma : x \mapsto x^{2^k}`$ of order $`b`$. Since $`N_{S_i \rtimes \langle \sigma \rangle}(T_i) = (T_i \rtimes C_2) \rtimes \langle \sigma \rangle`$, any odd-order subgroup projecting to $`\langle \sigma \rangle`$ acts on $`T_i`$ as $`\langle \lambda \mapsto \lambda^{2^k} \rangle`$, whose fixed subgroup has order $`2^k - 1`$. Thus $`[T_i : C_{T_i}(\bar{A}_i)] = (2^{bk} - 1)/(2^k - 1) \ge 2^b - 1 \ge b`$.
   - If $`T_i \in \mathcal{T}_i^-`$ ($`|T_i| = 2^{bk} + 1`$): pick an irreducible quadratic polynomial $`P(X) \in \mathbb{F}_{2^k}[X]`$. Because $`b = [\mathbb{F}_{2^{bk}} : \mathbb{F}_{2^k}]`$ is **odd**, $`P(X)`$ remains irreducible over $`\mathbb{F}_{2^{bk}}`$. Its companion matrix $`C \in \mathrm{GL}_2(\mathbb{F}_{2^k})`$ is fixed by $`\sigma : x \mapsto x^{2^k}`$, so $`\sigma`$ normalizes the non-split torus $`T_i' = \mathbb{F}_{2^{bk}}[C]^\times \cap \mathrm{SL}_2(2^{bk}) \cong \{z \in \mathbb{F}_{2^{2bk}}^\times : z^{2^{bk} + 1} = 1\}`$. Under the identification $`aI + cC \leftrightarrow a + c\alpha`$ ($`P(\alpha) = 0`$), $`\sigma`$ fixes $`\alpha`$ while the field Frobenius $`z \mapsto z^{2^k}`$ on $`\mathbb{F}_{2^{2bk}}`$ maps $`\alpha`$ to its Galois conjugate $`\alpha^{2^k} = \alpha^{2^{bk}}`$; hence $`\sigma(z) = (z^{2^k})^{2^{bk}} = z^{-2^k}`$ on $`T_i'`$. Conjugating $`T_i`$ to $`T_i'`$ in $`S_i`$, since $`N_{S_i \rtimes \langle \sigma \rangle}(T_i') = (T_i' \rtimes C_2) \rtimes \langle \sigma \rangle`$ (inversion commutes with $`\sigma`$), any odd-order subgroup projecting to $`\langle \sigma \rangle`$ acts on $`T_i'`$ as $`\langle z \mapsto z^{-2^k} \rangle`$. Its fixed subgroup $`\{z \in T_i' : z^{2^k + 1} = 1\}`$ has order $`\gcd(2^{bk} + 1, 2^k + 1) = 2^k + 1`$ (since $`b`$ is odd). Thus
     

```math
[T_i : C_{T_i}(\bar{A}_i)] = \frac{2^{bk} + 1}{2^k + 1} \ge \frac{2^b + 1}{3} \ge b
```

     for every odd $`b \ge 1`$ (for $`b = 1`$: $`1 \ge 1`$; for $`b = 3`$: $`3 \ge 3`$; for $`b \ge 3`$: $`2^b + 1 \ge 3b`$ by induction).

Multiplying over $`i \in I_1`$ gives $`|\bar{A}| \le \prod_{i \in I_1} |\bar{A}_i| \le \prod_{i \in I_1} [T_i : C_{T_i}(\bar{A}_i)] = [T : C_T(\bar{A})] \le [T : A \cap T]`$. Combining with (1),

```math
|W| = [W : \bar{A}] \cdot |\bar{A}| \le [W : \bar{A}] \cdot [T : A \cap T] \le J.
```

In particular, $`|W| = 1`$ for every odd prime $`q > J`$, and $`|W| \le J`$ for every odd prime $`q \le J`$. Hence $`|\bar{K}_1 / E_1|_{2'} \le J^{\pi(J)}`$. $`\square`$

### Lemma 3.2 (Outer Automorphisms on $`I_2`$)
*We have $`|I_2| \le \lfloor \log_2 J \rfloor`$, and for every $`i \in I_2`$ the projection $`L_i := \pi_i(\bar{K}) \le \mathrm{Aut}(S_i)`$ satisfies $`|L_i|_{p'} \le D(p, J) |S_i|_p^2`$, where*

```math
D(p, J) := \max\!\big(\, |\mathbb{M}|,\;\; 2(7\lfloor \log_2 J \rfloor + 6)!,\;\; (3J)^{4L^2},\;\; 4\log_2(2J+2),\;\; 2 J^{\pi(J)},\;\; 54 J^3 (p-1)(\lfloor \log_2(2J) \rfloor + 1) \,\big)
```

*with $`L := \max(8, 3 \lfloor \log_2 J \rfloor + 3)`$. Consequently, $`|\bar{K}_2|_{p'} \le D(p, J)^{\lfloor \log_2 J \rfloor} \prod_{i \in I_2} |S_i|_p^2`$.*

*Proof.* Since $`E_{I_2} = \prod_{i \in I_2} S_i \le \bar{R}`$, Lemma 2.1(1) gives $`2^{|I_2|} \le \prod_{i \in I_2} M_p(S_i) \le M_p(\bar{R}) \le J`$, so $`|I_2| \le \lfloor \log_2 J \rfloor`$. (In particular, if $`J = 1`$ then $`I_2 = \varnothing`$.)

Fix $`i \in I_2`$ (so $`J \ge 2`$). Because $`i \notin I_0`$, Lemma 2.2 excludes all defining-characteristic Lie-type groups other than $`\mathrm{PSL}_2(p^f)`$. By CFSG, $`S_i`$ falls into one of three cases:
- **Case A (Bounded simple groups):** $`S_i`$ is alternating, sporadic (or $`{}^2F_4(2)'`$), or cross-characteristic Lie type $`\not\cong \mathrm{PSL}_2(q)`$. By Lemma 2.5(a,b,d), $`|L_i|_{p'} \le |\mathrm{Aut}(S_i)| \le \max(|\mathbb{M}|, 2(7\lfloor\log_2 J\rfloor+6)!, (3J)^{4L^2}) \le D(p, J) |S_i|_p^2`$.
- **Case B (Cross-characteristic $`\mathrm{PSL}_2(r^f)`$, $`r \neq p`$):** By Lemma 2.5(c), $`|L_i|_{p'} \le |S_i|_{p'} |\mathrm{Out}(S_i)|_{p'} < 27 J^3 |S_i|_p^2 \cdot 2(p - 1)(\lfloor \log_2(2J) \rfloor + 1) \le D(p, J) |S_i|_p^2`$.
- **Case C (Defining-characteristic $`S_i = \mathrm{PSL}_2(p^f)`$):** By Dickson's subgroup classification, every odd-order subgroup of $`\mathrm{PSL}_2(2^f)`$ is cyclic, so $`M_2(\mathrm{PSL}_2(2^f)) = 1`$ (hence $`p = 2`$ places $`S_i`$ in $`I_0 \cup I_1`$, never in $`I_2`$). Thus $`p`$ is **odd**, and $`|S_i|_{p'} = (p^{2f} - 1)/2 < p^{2f} = |S_i|_p^2`$. We bound $`|L_i / S_i|_{p'}`$ in two subcases:

**Subcase C1 ($`p^{f/2} \le 2J + 2`$):** Then $`p^f \le (2J + 2)^2`$, so $`|\mathrm{Out}(S_i)| = 2f \le 2 \log_2(p^f) \le 4 \log_2(2J + 2) \le D(p, J)`$.

**Subcase C2 ($`p^{f/2} > 2J + 2`$):** In particular $`p^f > 16`$, so $`(p^f - 1)/2 \ge 8`$ and $`(p^f + 1)/2 \ge 9`$. Fix any prime $`q \neq p`$ and $`Q \in \mathrm{Syl}_q(\bar{K})`$. The split tori $`T_+ \cong C_{(p^f - 1)/2}`$ (count $`p^f(p^f + 1)/2`$) and non-split tori $`T_- \cong C_{(p^f + 1)/2}`$ (count $`p^f(p^f - 1)/2`$) each form a unique $`\mathrm{Aut}(S_i)`$-invariant conjugacy class of maximal cyclic subgroups of $`S_i`$. Since $`q \neq p`$ and $`\gcd((p^f - 1)/2, (p^f + 1)/2) = 1`$, $`q`$ cannot divide both counts, so $`Q`$ normalizes some $`p'`$-torus $`T_i \in \{T_+, T_-\}`$ of $`S_i`$. Then $`H := T_i \cdot Q \le \bar{K}`$ is a $`p'`$-subgroup of $`\bar{R}`$, so by Proposition 1.5(3), $`H`$ has an abelian subgroup $`A`$ of index $`\le J`$.

Let $`\theta_i : H \to \mathrm{Out}(S_i)/\mathrm{Out}_{\mathrm{diag}}(S_i) \cong C_f = \langle \phi \rangle`$ be the projection onto the field-automorphism quotient of $`\mathrm{Aut}(S_i) = \mathrm{P\Gamma L}_2(p^f)`$. Suppose for contradiction that $`\theta_i(A) \neq 1`$. Replacing a nontrivial element of $`A`$ by a suitable power, we find $`a = t x \in A`$ ($`t \in T_i, x \in Q`$) such that $`\theta_i(a) = \phi^k`$ with $`k \mid f`$ and $`1 \le k \le f/2`$. Since $`A`$ and $`T_i`$ are abelian, $`x`$ centralizes $`A \cap T_i`$. Lift $`x`$ to $`(g, \phi^k) \in \Gamma\mathrm{L}_2(p^f)`$ and a generator $`u_0`$ of the cyclic group $`A \cap T_i`$ to $`\tilde{u}_0 \in \mathrm{SL}_2(p^f)`$ with eigenvalues $`\lambda, \lambda^{-1} \in \mathbb{F}_{p^{2f}}^\times`$. Because $`u_0 \in T_i`$ has order coprime to $`p`$, $`\tilde{u} \mapsto \lambda(\tilde{u})^2`$ induces an injective homomorphism $`\chi : T_i \hookrightarrow \mathbb{F}_{p^{2f}}^\times`$. Applying $`(g, \phi^k)`$ sends the eigenvalues $`\{\lambda, \lambda^{-1}\}`$ of $`\tilde{u}_0`$ to $`\{\lambda^{p^k}, \lambda^{-p^k}\}`$, while representing $`x u_0 x^{-1} = u_0`$ up to $`\pm I`$, whose lift has eigenvalues $`\{\pm \lambda, \pm \lambda^{-1}\}`$. Squaring gives $`(\lambda^2)^{p^k} = (\lambda^2)^{\pm 1}`$, so $`|A \cap T_i| = \mathrm{ord}(\lambda^2)`$ divides $`p^k \mp 1 \le p^k + 1 \le p^{f/2} + 1`$. On the other hand, $`[T_i : A \cap T_i] = [T_i A : A] \le [H : A] \le J`$, so

```math
\frac{p^f - 1}{2J} \le \frac{|T_i|}{J} \le |A \cap T_i| \le p^{f/2} + 1 \implies p^{f/2} - 1 \le 2J \implies p^{f/2} \le 2J + 1,
```

contradicting $`p^{f/2} > 2J + 2`$. Therefore $`\theta_i(A) = 1`$. Since $`T_i \le S_i \le \ker(\theta_i)`$, we get $`|\theta_i(Q)| = |\theta_i(H)| \le [H : T_i A] \le [H : A] \le J`$. Because $`|\mathrm{Out}_{\mathrm{diag}}(S_i)| = 2`$, the Sylow $`q`$-subgroup of $`L_i / S_i`$ has order at most $`2J`$ for $`q = 2`$, at most $`J`$ for odd primes $`q \le J`$ ($`q \neq p`$), and $`1`$ for odd primes $`q > J`$. Multiplying over all primes $`q \le J`$ (as $`J \ge 2`$) gives $`|L_i / S_i|_{p'} \le 2 J^{\pi(J)} \le D(p, J)`$.

Hence $`|L_i|_{p'} \le D(p, J) |S_i|_p^2`$ in all cases, and $`|\bar{K}_2|_{p'} \le \prod_{i \in I_2} |L_i|_{p'} \le D(p, J)^{\lfloor \log_2 J \rfloor} \prod_{i \in I_2} |S_i|_p^2`$. $`\square`$

---

## 5. Permutation Action Bound on $`P_{\mathrm{perm}} = \bar{R}/\bar{K}`$

To control $`P_{\mathrm{perm}} = \bar{R}/\bar{K} \cong \psi(\bar{R}) \le S_t`$, we first establish a coprime-centralizer lemma for finite simple groups.

### Lemma 4.1 (Coprime Automorphism Centralizer Lemma)
*Let $`S`$ be a finite non-abelian simple group, let $`p`$ be a prime dividing $`|S|`$, and let $`q`$ be a prime with $`q \nmid |S|`$. For any $`q`$-subgroup $`W \le \mathrm{Aut}(S)`$, the centralizer $`C_S(W)`$ is not a $`p`$-group (i.e., $`C_S(W)`$ contains an element of prime order $`r' \neq p`$).*

*Proof.* If $`W = 1`$, then $`C_S(W) = S`$ is non-abelian simple, hence not a $`p`$-group. Assume $`W \neq 1`$, so $`q \mid |\mathrm{Out}(S)|`$ and $`q \nmid |S|`$. By Feit--Thompson (or CFSG), $`2 \mid |S|`$, so $`q`$ is **odd**. Since $`|\mathrm{Out}(S)|`$ is a $`2`$-group for all alternating, sporadic, and Tits groups, $`S`$ must be a simple group of Lie type $`{}^d X_\ell(q_0)`$ ($`q_0 = r^f`$).

We check that $`q`$ divides neither $`|\mathrm{Out}_{\mathrm{diag}}(S)|`$ nor $`|\mathrm{Out}_{\mathrm{graph}}(S)|`$, nor the twist order $`d`$:
- *Diagonal automorphisms:* For $`B_\ell, C_\ell, D_\ell, {}^2D_\ell, E_7`$, $`|\mathrm{Out}_{\mathrm{diag}}| \mid 4`$ (a $`2`$-group). For $`G_2, F_4, E_8, {}^3D_4, {}^2B_2, {}^2G_2, {}^2F_4`$, $`|\mathrm{Out}_{\mathrm{diag}}| = 1`$. For $`A_\ell(q_0)`$ ($`\ell = 1`$: $`\gcd(2, q_0-1) \mid 2 \mid |S|`$; $`\ell \ge 2`$: $`(q_0 - 1)^{\ell-1} \mid |S|`$), $`{}^2A_\ell(q_0)`$ ($`\ell = 2`$: if $`3 \mid q_0 + 1`$ then $`3 \mid q_0^2 - 1`$ and $`9 \mid q_0^3 + 1`$, so $`3 \mid |S|`$; $`\ell \ge 3`$: $`(q_0 + 1)^{\ell-1} \mid |S|`$), $`E_6(q_0)`$, and $`{}^2E_6(q_0)`$ (if $`3 \mid q_0 \mp 1`$ then $`3 \mid |S|`$), every prime divisor of $`|\mathrm{Out}_{\mathrm{diag}}(S)|`$ divides $`|S|`$. Thus $`q \nmid |\mathrm{Out}_{\mathrm{diag}}(S)|`$.
- *Graph automorphisms and twist order $`d`$:* The only odd prime ever dividing $`|\mathrm{Out}_{\mathrm{graph}}(S)|`$ or $`d`$ is $`3`$ (for $`D_4(q_0)`$ and $`{}^3D_4(q_0)`$), and in both cases $`q_0^{12}(q_0^2 - 1)`$ divides $`4|S|`$, so $`3 \mid |S|`$ always. Thus $`q \nmid |\mathrm{Out}_{\mathrm{graph}}(S)|`$ and $`q \nmid d`$.

Let $`\Phi \le \mathrm{Aut}(S)`$ be the cyclic group of standard field automorphisms ($`|\Phi| = f`$ for untwisted and Suzuki--Ree types, $`|\Phi| = df`$ for Steinberg twisted types). Then $`q \nmid [\mathrm{Aut}(S) : \Phi]`$, so the Sylow $`q`$-subgroup $`\Phi_q`$ of $`\Phi`$ is a Sylow $`q`$-subgroup of $`\mathrm{Aut}(S)`$. By Sylow's theorem, $`W`$ is conjugate in $`\mathrm{Aut}(S)`$ to a subgroup of $`\Phi_q`$ of order $`q^a \mid f`$ (since $`q \nmid d`$). Putting $`e := f / q^a \ge 1`$ and $`q_1 := r^e`$, the fixed-point subgroup $`C_S(W)`$ contains the subfield group of the same Lie type over $`\mathbb{F}_{q_1}`$ (for Steinberg twisted types $`{}^d X_\ell(r^f)`$, $`\gcd(d, q^a) = 1`$ ensures $`\phi^f = (\phi^e)^{q^a}`$ restricts to a generator of $`\mathrm{Gal}(\mathbb{F}_{q_1^d}/\mathbb{F}_{q_1})`$; for Suzuki--Ree types, $`e = (2m+1)/q^a`$ is odd and $`\phi`$ commutes with the Steinberg endomorphism).

Every simple Lie-type group over $`\mathbb{F}_{q_1}`$ has at least three distinct prime divisors (not a $`p`$-group). Checking all remaining non-simple prime-field cases ($`q_1 \in \{2, 3\}`$):
- $`|A_1(2)| = |S_3| = 2 \cdot 3`$, $`|A_1(3)| = |A_4| = 2^2 \cdot 3`$, $`|B_2(2)| = |S_6| = 2^4 \cdot 3^2 \cdot 5`$,
- $`|\mathrm{PSU}_3(2)| = 2^3 \cdot 3^2`$ (note $`\mathrm{SU}_3(2)`$ of order $`2^3 \cdot 3^3`$ modulo $`Z(\mathrm{SU}_3(2^f))`$ of order $`\gcd(3, 2^f + 1) \mid 3`$ has order divisible by $`2^3 \cdot 3^2`$),
- $`|G_2(2)| = 2^6 \cdot 3^3 \cdot 7`$, $`|{}^2B_2(2)| = 2^2 \cdot 5`$, $`|{}^2G_2(3)| = 2^3 \cdot 3^3 \cdot 7`$, $`|{}^2F_4(2)| = 2^{12} \cdot 3^3 \cdot 5^2 \cdot 13`$.

Every single one is divisible by at least two distinct primes, so $`C_S(W)`$ is never a $`p`$-group. $`\square`$

### Lemma 4.2 (Bounding the Permutation Quotient $`P_{\mathrm{perm}}`$)
*For every prime $`q \neq p`$, $`|P_{\mathrm{perm}}|_q \le J^2`$. Consequently, $`|P_{\mathrm{perm}}|_{p'} \le (J^2)^{\pi(J^2)}`$.*

*Proof.* Fix a prime $`q \neq p`$ and a Sylow $`q`$-subgroup $`Q \in \mathrm{Syl}_q(\bar{R})`$. Then $`\psi(Q)`$ is a Sylow $`q`$-subgroup of $`P_{\mathrm{perm}} = \psi(\bar{R}) \le S_t`$, so $`|P_{\mathrm{perm}}|_q = |\psi(Q)|`$. Partition $`\{1, \dots, t\} = Y \sqcup Z`$ into two $`Q`$-invariant subsets:

```math
Y := \{i : q \mid |S_i|\}, \qquad Z := \{j : q \nmid |S_j|\}.
```

Let $`\psi_Y : Q \to \mathrm{Sym}(Y)`$ and $`\psi_Z : Q \to \mathrm{Sym}(Z)`$ be the restrictions of $`\psi`$. Since $`|\psi(Q)| \le |\psi_Y(Q)| \cdot |\psi_Z(Q)|`$, it suffices to prove $`|\psi_Y(Q)| \le J`$ and $`|\psi_Z(Q)| \le J`$.

**Bound on $`Y`$.** Set $`E_Y := \prod_{i \in Y} S_i \trianglelefteq \bar{R}`$ and $`Q_0 := Q \cap E_Y \in \mathrm{Syl}_q(E_Y)`$. Then $`Q_0 = \prod_{i \in Y} Q_i`$ where $`Q_i := Q \cap S_i \in \mathrm{Syl}_q(S_i)`$ has $`|Q_i| \ge q \ge 2`$ for every $`i \in Y`$. Since $`Q`$ is a $`p'`$-subgroup of $`\bar{R}`$, Proposition 1.5(3) yields an abelian subgroup $`A \le Q`$ with $`[Q : A] \le J`$. Put $`A_0 := A \cap Q_0`$. Since $`Q_0 \trianglelefteq Q`$ and $`Q_0 \le E_Y \le \ker(\psi_Y)`$, we have $`[Q_0 A : A] = [Q_0 : A_0]`$ and $`[\psi_Y(Q) : \psi_Y(A)] \mid [Q : Q_0 A]`$, whence

```math
[\psi_Y(Q) : \psi_Y(A)] \cdot [Q_0 : A_0] \le [Q : A] \le J.
```

Decompose $`Y = \mathcal{O}_1 \sqcup \cdots \sqcup \mathcal{O}_r`$ into $`\psi_Y(A)`$-orbits of sizes $`s_k = |\mathcal{O}_k|`$, and choose a basepoint $`i_k \in \mathcal{O}_k`$ for each $`k`$. For each $`j \in \mathcal{O}_k`$, pick $`g_j \in A`$ with $`\psi_Y(g_j)(i_k) = j`$. Because $`A`$ is abelian, every $`a_0 = (x_j)_{j \in Y} \in A_0`$ commutes with $`g_j`$, forcing $`x_j = g_j x_{i_k} g_j^{-1}`$. Thus the projection $`A_0 \to \prod_{k=1}^r Q_{i_k}`$ is injective, giving $`|A_0| \le \prod_{k=1}^r |Q_{i_k}|`$, whereas $`|Q_0| = \prod_{k=1}^r |Q_{i_k}|^{s_k}`$. Hence

```math
[Q_0 : A_0] \ge \prod_{k=1}^r |Q_{i_k}|^{s_k - 1} \ge \prod_{k=1}^r 2^{s_k - 1} \ge \prod_{k=1}^r s_k.
```

On the other hand, $`\psi_Y(A)`$ is an abelian permutation group, so its transitive restriction to each orbit $`\mathcal{O}_k`$ is regular of order $`s_k`$; thus $`|\psi_Y(A)| \le \prod_{k=1}^r s_k \le [Q_0 : A_0]`$. Therefore

```math
|\psi_Y(Q)| = [\psi_Y(Q) : \psi_Y(A)] \cdot |\psi_Y(A)| \le [\psi_Y(Q) : \psi_Y(A)] \cdot [Q_0 : A_0] \le J.
```

**Bound on $`Z`$.** Decompose $`Z = \mathcal{U}_1 \sqcup \cdots \sqcup \mathcal{U}_m`$ into $`Q`$-orbits, and for each $`\alpha \in \{1, \dots, m\}`$ pick a basepoint $`j_\alpha \in \mathcal{U}_\alpha`$ and let $`Q_\alpha := N_Q(S_{j_\alpha})`$ be its stabilizer in $`Q`$. The image $`W_\alpha`$ of $`Q_\alpha`$ in $`\mathrm{Aut}(S_{j_\alpha})`$ is a $`q`$-subgroup with $`q \nmid |S_{j_\alpha}|`$ and $`p \mid |S_{j_\alpha}|`$. By Lemma 4.1, there exists an element $`x_\alpha \in C_{S_{j_\alpha}}(W_\alpha)`$ of prime order $`r_\alpha \neq p`$ (automatically $`r_\alpha \neq q`$ since $`q \nmid |S_{j_\alpha}|`$). For each $`j \in \mathcal{U}_\alpha`$, pick $`g_j \in Q`$ with $`\psi_Z(g_j)(j_\alpha) = j`$ and define $`x_j := g_j x_\alpha g_j^{-1} \in S_j`$. If $`g_j' \in Q`$ also sends $`j_\alpha`$ to $`j`$, then $`g_j^{-1} g_j' \in Q_\alpha`$ centralizes $`x_\alpha`$, so $`x_j`$ is independent of the choice of $`g_j`$, and every $`g \in Q`$ satisfies $`g x_j g^{-1} = x_{\psi_Z(g)(j)}`$.

Consequently, $`T_Z := \prod_{j \in Z} \langle x_j \rangle \le E_Z := \prod_{j \in Z} S_j`$ is an abelian $`p'`$-subgroup normalized by $`Q`$ with $`T_Z \cap Q = 1`$ (since $`q \nmid |T_Z|`$). Thus $`H_Z := T_Z \rtimes Q \le \bar{R}`$ is a $`p'`$-subgroup of $`\bar{R}`$. By Proposition 1.5(3), $`H_Z`$ has an abelian subgroup $`A`$ of index $`[H_Z : A] \le J`$. Put $`A_0 := A \cap T_Z`$ and extend $`\psi_Z`$ to $`H_Z`$ with $`T_Z \le \ker(\psi_Z)`$. Exactly as above, $`[\psi_Z(Q) : \psi_Z(A)] \cdot [T_Z : A_0] \le [H_Z : A] \le J`$. Because $`T_Z`$ is abelian, conjugation by $`a = t g \in A`$ ($`t \in T_Z, g \in Q`$) on $`T_Z`$ agrees with conjugation by $`g`$, which permutes the generators $`\{x_j\}_{j \in Z}`$ via $`\psi_Z(a)`$. Hence every element of $`A_0`$ is constant on each $`\psi_Z(A)`$-orbit $`\mathcal{O}_k'`$ of size $`s_k'`$ (with common prime order $`r_k' \ge 2`$ on $`\mathcal{O}_k'`$), giving

```math
[T_Z : A_0] \ge \prod_{k} (r_k')^{s_k' - 1} \ge \prod_{k} 2^{s_k' - 1} \ge \prod_{k} s_k' \ge |\psi_Z(A)|.
```

Therefore $`|\psi_Z(Q)| = [\psi_Z(Q) : \psi_Z(A)] \cdot |\psi_Z(A)| \le [\psi_Z(Q) : \psi_Z(A)] \cdot [T_Z : A_0] \le J`$.

Combining the two bounds gives $`|P_{\mathrm{perm}}|_q = |\psi(Q)| \le J^2`$ for every prime $`q \neq p`$. In particular $`|P_{\mathrm{perm}}|_q = 1`$ whenever $`q > J^2`$, so $`|P_{\mathrm{perm}}|_{p'} = \prod_{q \neq p} |P_{\mathrm{perm}}|_q \le (J^2)^{\pi(J^2)}`$. $`\square`$

---

## 6. Proof of Theorem 1 and Verification of Edge Cases

*Proof of Theorem 1.* Let $`G \le \Gamma`$ be a finite subgroup, and adopt the notation $`N, B, R, M, \bar{R}`$ of Proposition 1.5. Define

```math
C(p, J) := J^3 \cdot (J^2)^{\pi(J^2)} \cdot J^{\pi(J)} \cdot D(p, J)^{\lfloor \log_2 J \rfloor},
```

where $`D(p, J)`$ is as in Lemma 3.2 (with $`D(p, 1)^0 := 1`$, so $`C(p, 1) = 1`$).

- **Edge case** $`\bar{R} = 1`$ (which includes $`G = 1`$, $`p \nmid |G|`$, $`R = 1`$, and $`p`$-solvable $`R = M`$): Then $`|\bar{R}|_{p'} = 1`$, and Proposition 1.5(2) gives
  

```math
[G : B] \le J^3 |G|_p \cdot |M|_p \le J^3 |G|_p^2 \le C(p, J) |G|_p^3.
```

- **General case $`\bar{R} \neq 1`$:** Let $`E = \mathrm{Soc}(\bar{R}) = S_1 \times \cdots \times S_t`$ ($`t \ge 1`$) and partition $`\{1, \dots, t\} = I_0 \sqcup I_1 \sqcup I_2`$ as in Section 4 (any of $`I_0, I_1, I_2`$ may be empty, with empty products equal to $`1`$). By Section 4 and Lemmas 3.1 and 3.2,
  

```math
|\bar{K}|_{p'} \le |\bar{K}_0|_{p'} \cdot |\bar{K}_1|_{p'} \cdot |\bar{K}_2|_{p'} \le J^{\pi(J)} \cdot D(p, J)^{\lfloor \log_2 J \rfloor} \prod_{i=1}^t |S_i|_p^2 = J^{\pi(J)} \cdot D(p, J)^{\lfloor \log_2 J \rfloor} \cdot |E|_p^2.
```

  Since $`E \le \bar{R}`$, we have $`|E|_p \le |\bar{R}|_p`$. Multiplying by Lemma 4.2 ($`|P_{\mathrm{perm}}|_{p'} \le (J^2)^{\pi(J^2)}`$) yields
  

```math
|\bar{R}|_{p'} = |\bar{K}|_{p'} \cdot |P_{\mathrm{perm}}|_{p'} \le (J^2)^{\pi(J^2)} \cdot J^{\pi(J)} \cdot D(p, J)^{\lfloor \log_2 J \rfloor} \cdot |\bar{R}|_p^2.
```

  Substituting into Proposition 1.5(2) and using $`|M|_p \cdot |\bar{R}|_p = |G|_p`$ and $`|M|_p \le |M|_p^2`$:
  

```math
[G : B] \le J^3 |G|_p \cdot |M|_p \cdot |\bar{R}|_{p'} \le C(p, J) |G|_p \cdot |M|_p |\bar{R}|_p^2 \le C(p, J) |G|_p \cdot |M|_p^2 |\bar{R}|_p^2 = C(p, J) |G|_p^3.
```

In all cases, $`B \mathop{\mathrm{char}} G`$ is a characteristic abelian $`p'`$-subgroup of $`G`$ of index at most $`C(p, J) |G|_p^3`$. $`\square`$

### Consistency Check at $`J = 1`$
When $`J = 1`$ (every finite $`p'`$-subgroup of $`\Gamma`$ is abelian), $`\pi(1) = 0`$ and $`\lfloor \log_2 1 \rfloor = 0`$, so Theorem 1 gives $`C(p, 1) = 1`$, i.e., $`[G : B] \le |G|_p^3`$ with constant $`1`$:
- For $`p = 2`$, $`G = \mathrm{PSL}_2(2^f)`$ has all odd-order subgroups cyclic ($`J = 1`$), $`B = 1`$, and $`|G| = 2^f(2^{2f} - 1) < (2^f)^3 = |G|_2^3`$, asymptotically saturating exponent $`3`$ as $`f \to \infty`$.
- For $`p`$ odd and $`J = 1`$, Lemma 2.4 gives $`I_1 = \varnothing`$ and Lemma 3.2 gives $`I_2 = \varnothing`$, while no simple group has $`M_p(S) = 1`$, so in fact $`E = 1`$, $`\bar{R} = 1`$, and $`[G : B] \le |G|_p^2`$.
