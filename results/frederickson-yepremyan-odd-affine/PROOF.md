# Complete proof for Frederickson–Yepremyan Question 8.2

Throughout, let $`q \ge 3`$ be a prime power, let $`n \ge 1`$ be an integer, and write $`N := q^n`$. Following [Frederickson and Yepremyan, Definition 1.13](https://arxiv.org/pdf/2610.02177v1#page=4), a single $`\mathbb{F}_q`$-linear equation
```math
\lambda_1 x_1 + \cdots + \lambda_m x_m = 0 \qquad (\lambda_1, \dots, \lambda_m \in \mathbb{F}_q^*)
```
is **affine-type** if $`\sum_{i=1}^m \lambda_i = 0`$. A solution $`(x_1, \dots, x_m) \in A^m`$ in a subset $`A \subseteq \mathbb{F}_q^n`$ is **$`\mathbb{F}_q`$-linearly generic** if for every $`(\mu_1, \dots, \mu_m) \in \mathbb{F}_q^m`$ that is not an $`\mathbb{F}_q`$-scalar multiple of $`\bar{\lambda} = (\lambda_1, \dots, \lambda_m)`$, we have $`\sum_{i=1}^m \mu_i x_i \ne 0`$.

We prove both halves of the Main Theorem stated in [README.md](README.md).

---

## 1. Circuits, affine hyperplane slices, and the greedy lower bound

**Proposition 1.1 (Equivalence with circuits).** Let $`m \ge 3`$, let $`\bar{\lambda} = (\lambda_1, \dots, \lambda_m) \in (\mathbb{F}_q^*)^m`$, and let $`(x_1, \dots, x_m) \in (\mathbb{F}_q^n)^m`$ satisfy $`\sum_{i=1}^m \lambda_i x_i = 0`$. Let $`M \in \mathbb{F}_q^{n \times m}`$ be the matrix with columns $`x_1, \dots, x_m`$. The following are equivalent:
1. $`(x_1, \dots, x_m)`$ is an $`\mathbb{F}_q`$-linearly generic solution to $`\sum_{i=1}^m \lambda_i x_i = 0`$.
2. $`\mathop{\mathrm{ker}}_{\mathbb{F}_q}(M) = \mathbb{F}_q \cdot \bar{\lambda}`$ (equivalently, $`\mathop{\mathrm{rank}}_{\mathbb{F}_q}(M) = m - 1`$).
3. The vectors $`x_1, \dots, x_m`$ are pairwise distinct and form an $`\mathbb{F}_q`$-circuit of size $`m`$ (a minimally linearly dependent subset of $`\mathbb{F}_q^n`$).

*Proof.* Condition (1) states literally that $`\mathop{\mathrm{ker}}_{\mathbb{F}_q}(M) \subseteq \mathbb{F}_q \cdot \bar{\lambda}`$; since $`\bar{\lambda} \in \mathop{\mathrm{ker}}_{\mathbb{F}_q}(M) \setminus \{0\}`$, this is equivalent to $`\mathop{\mathrm{ker}}_{\mathbb{F}_q}(M) = \mathbb{F}_q \cdot \bar{\lambda}`$, which by rank-nullity is equivalent to $`\mathop{\mathrm{rank}}_{\mathbb{F}_q}(M) = m - 1`$. Thus (1) and (2) are equivalent. If (2) holds, then no nonzero vector in $`\mathop{\mathrm{ker}}_{\mathbb{F}_q}(M)`$ has fewer than $`m`$ nonzero entries; since $`m \ge 3`$, no two columns coincide (otherwise $`e_i - e_j \in \mathop{\mathrm{ker}}_{\mathbb{F}_q}(M)`$), and every proper subset of $`\{x_1, \dots, x_m\}`$ is linearly independent, giving (3). Conversely, if (3) holds, removing any single column leaves $`m - 1`$ linearly independent columns, so $`\mathop{\mathrm{rank}}_{\mathbb{F}_q}(M) = m - 1`$, giving (2). $`\square`$

**Lemma 1.2 (Affine hyperplane slice).** For every subset $`A \subseteq \mathbb{F}_q^n`$, there exists a linear functional $`\phi \in (\mathbb{F}_q^n)^*`$ such that the slice $`A' := \{v \in A : \phi(v) = 1\}`$ satisfies
```math
\lvert A' \rvert \ge \frac{\lvert A \rvert - 1}{q}.
```
Moreover, $`0 \notin A'`$, any two distinct vectors in $`A'`$ are $`\mathbb{F}_q`$-linearly independent, and every $`\mathbb{F}_q`$-circuit $`\{x_1, \dots, x_m\} \subseteq A'`$ of size $`m \ge 3`$ yields an $`\mathbb{F}_q`$-linearly generic solution to an affine-type $`\mathbb{F}_q`$-linear equation in $`m`$ variables with nonzero coefficients.

*Proof.* Every nonzero vector $`v \in A \setminus \{0\}`$ satisfies $`\phi(v) = 1`$ for exactly $`q^{n-1}`$ of the $`q^n`$ linear functionals $`\phi \in (\mathbb{F}_q^n)^*`$, because evaluation at $`v`$ is a surjective linear map $`(\mathbb{F}_q^n)^* \to \mathbb{F}_q`$. Summing over $`\phi`$ gives
```math
\sum_{\phi \in (\mathbb{F}_q^n)^*} \lvert \{v \in A : \phi(v) = 1\} \rvert = q^{n-1} \lvert A \setminus \{0\} \rvert \ge q^{n-1} (\lvert A \rvert - 1),
```
so averaging yields some $`\phi`$ with $`\lvert A' \rvert \ge (\lvert A \rvert - 1)/q`$. Clearly $`0 \notin A'`$ since $`\phi(0) = 0 \ne 1`$. If $`\alpha u + \beta v = 0`$ for $`u, v \in A'`$ with $`(\alpha, \beta) \ne (0,0)`$, applying $`\phi`$ gives $`\alpha + \beta = 0`$, hence $`\alpha(u - v) = 0`$ with $`\alpha \ne 0`$, so $`u = v`$. Finally, if $`\{x_1, \dots, x_m\} \subseteq A'`$ is an $`\mathbb{F}_q`$-circuit with unique dependence $`\sum_{i=1}^m \lambda_i x_i = 0`$ ($`\lambda_i \in \mathbb{F}_q^*`$), applying $`\phi`$ gives $`\sum_{i=1}^m \lambda_i = \sum_{i=1}^m \lambda_i \phi(x_i) = \phi(0) = 0`$, so the equation is affine-type and the solution is $`\mathbb{F}_q`$-linearly generic by Proposition 1.1. $`\square`$

**Proposition 1.3 (Greedy lower bound).** For every prime power $`q \ge 2`$ and integers $`k \ge 1`$, $`n \ge 1`$, there exists a subset $`A \subseteq \mathbb{F}_q^n`$ of size at least $`q^{-1} N^{1/(2k)}`$ containing no $`\mathbb{F}_q`$-circuit of size at most $`2k+1`$ (and hence no $`\mathbb{F}_q`$-linearly generic solution to any $`(2k+1)`$-variable equation with nonzero coefficients).

*Proof.* Start with a single nonzero vector $`v_1 \in \mathbb{F}_q^n \setminus \{0\}`$ and greedily add vectors $`v \in \mathbb{F}_q^n`$ that do not lie in the linear span of any at most $`2k`$ previously selected vectors. When the maximal set $`A`$ has size $`m = \lvert A \rvert \ge 1`$, every vector in $`\mathbb{F}_q^n`$ is a linear combination of at most $`2k`$ distinct elements of $`A`$ with nonzero coefficients, so
```math
N = q^n \le \sum_{j=0}^{2k} \binom{m}{j} (q - 1)^j \le \sum_{j=0}^{2k} \binom{2k}{j} m^{2k} (q - 1)^j = (q m)^{2k},
```
where we used $`\binom{m}{j} \le m^j \le m^{2k} \le \binom{2k}{j} m^{2k}`$ for $`m \ge 1`$. Thus $`m \ge q^{-1} N^{1/(2k)}`$. By construction, every $`2k+1`$ distinct elements of $`A`$ are linearly independent. $`\square`$

---

## 2. Negative answer in even characteristic

**Theorem 2.1.** Let $`q = 2^a`$ with $`a \ge 2`$. For every integer $`n \ge 1`$, the subset
```math
A_n := \{(1, v_2, \dots, v_n) : v_2, \dots, v_n \in \mathbb{F}_2\} \subseteq \mathbb{F}_q^n
```
has size $`\lvert A_n \rvert = 2^{n-1} = \frac{1}{2} N^{1/a} = \frac{1}{2} N^{1/\log_2 q}`$ and contains no $`\mathbb{F}_q`$-linearly generic solution to any $`\mathbb{F}_q`$-linear equation $`\lambda_1 x_1 + \cdots + \lambda_{2k+1} x_{2k+1} = 0`$ with nonzero coefficients $`\lambda_i \in \mathbb{F}_q^*`$, for every integer $`k \ge 0`$.

*Proof.* Since $`\mathbb{F}_2 \subseteq \mathbb{F}_q`$ is the prime subfield, $`A_n \subseteq \mathbb{F}_2^n \subseteq \mathbb{F}_q^n`$, and $`\lvert A_n \rvert = 2^{n-1} = \frac{1}{2} (2^a)^{n/a} = \frac{1}{2} N^{1/a}`$.

Suppose for contradiction that for some $`k \ge 0`$ and $`\bar{\lambda} = (\lambda_1, \dots, \lambda_{2k+1}) \in (\mathbb{F}_q^*)^{2k+1}`$, there is an $`\mathbb{F}_q`$-linearly generic solution $`(x_1, \dots, x_{2k+1}) \in A_n^{2k+1}`$ to $`\sum_{i=1}^{2k+1} \lambda_i x_i = 0`$. Let $`M \in \mathbb{F}_2^{n \times (2k+1)} \subseteq \mathbb{F}_q^{n \times (2k+1)}`$ be the matrix with columns $`x_1, \dots, x_{2k+1}`$. By Definition 1.13, $`\mathop{\mathrm{ker}}_{\mathbb{F}_q}(M) = \mathbb{F}_q \cdot \bar{\lambda}`$, so $`\mathop{\mathrm{dim}}_{\mathbb{F}_q} \mathop{\mathrm{ker}}_{\mathbb{F}_q}(M) = 1`$ and $`\mathop{\mathrm{rank}}_{\mathbb{F}_q}(M) = 2k`$.

Because all entries of $`M`$ lie in the subfield $`\mathbb{F}_2 \subseteq \mathbb{F}_q`$, Gaussian elimination over $`\mathbb{F}_2`$ gives the same reduced row echelon form over $`\mathbb{F}_q`$, so $`\mathop{\mathrm{rank}}_{\mathbb{F}_2}(M) = \mathop{\mathrm{rank}}_{\mathbb{F}_q}(M) = 2k`$ and hence $`\mathop{\mathrm{dim}}_{\mathbb{F}_2} \mathop{\mathrm{ker}}_{\mathbb{F}_2}(M) = (2k+1) - 2k = 1`$. Choose a nonzero vector $`c = (c_1, \dots, c_{2k+1}) \in \mathop{\mathrm{ker}}_{\mathbb{F}_2}(M) \subseteq \mathbb{F}_2^{2k+1}`$. Since
```math
0 \ne c \in \mathop{\mathrm{ker}}_{\mathbb{F}_2}(M) \subseteq \mathop{\mathrm{ker}}_{\mathbb{F}_q}(M) = \mathbb{F}_q \cdot \bar{\lambda},
```
there exists $`\alpha \in \mathbb{F}_q^*`$ such that $`c_i = \alpha \lambda_i`$ for all $`1 \le i \le 2k+1`$. As every $`\lambda_i \ne 0`$, every $`c_i \ne 0`$; since $`c_i \in \mathbb{F}_2`$, this forces $`c_i = 1`$ for every $`1 \le i \le 2k+1`$. Evaluating the first coordinate of $`M c = 0`$ and using $`(x_i)_1 = 1`$ for all $`i`$ yields
```math
0 = \sum_{i=1}^{2k+1} c_i \cdot 1 = (2k + 1) \cdot 1 = 1 \quad \text{in } \mathbb{F}_2,
```
a contradiction.

In particular, if $`\lvert A_n \rvert = O_{q,k}(N^{1 - \delta_q(k)})`$ as $`n \to \infty`$, then $`1 - \delta_q(k) \ge 1/a`$, so $`\delta_q(k) \le 1 - 1/\log_2 q`$ for all $`k \ge 1`$, refuting Question 8.2 for every even prime power $`q = 2^a \ge 4`$. $`\square`$

---

## 3. Minimal-length robustness over finite vector spaces

For the remainder of the proof, let $`q = p^a`$ be an **odd** prime power ($`p \ge 3`$ prime, $`a \ge 1`$). We adapt the minimal-length robustness method of [Frederickson and Yepremyan, Lemma 6.3 and Section 7](https://arxiv.org/pdf/2610.02177v1#page=25) to $`\mathbb{F}_q^n`$, keeping every constant explicit and self-contained.

For a nonempty finite subset $`B \subseteq \mathbb{F}_q^n`$, an integer $`\ell \ge 1`$, and $`\bar{\lambda} = (\lambda_1, \dots, \lambda_\ell) \in (\mathbb{F}_q^*)^\ell`$, define for each $`z \in \mathbb{F}_q^n`$ and $`Z \subseteq \mathbb{F}_q^n`$ the $`\bar{\lambda}`$-weight
```math
w_{\bar{\lambda}}(z) := \left\lvert \left\{ (x_1, \dots, x_\ell) \in B^\ell : \sum_{i=1}^\ell \lambda_i x_i = z \right\} \right\rvert, \qquad w_{\bar{\lambda}}(Z) := \sum_{z \in Z} w_{\bar{\lambda}}(z).
```
For $`\ell \ge 2`$ and $`\delta \in (0, 1]`$, say that $`z \in \mathbb{F}_q^n`$ is **$`(\delta, \bar{\lambda})`$-robust** with respect to $`B`$ if for every $`y \in \mathbb{F}_q^n`$ and every nonzero $`\bar{\mu} = (\mu_1, \dots, \mu_\ell) \in \mathbb{F}_q^\ell \setminus \mathbb{F}_q \cdot \bar{\lambda}`$,
```math
\left\lvert \left\{ (x_1, \dots, x_\ell) \in B^\ell : \sum_{i=1}^\ell \lambda_i x_i = z \text{ and } \sum_{i=1}^\ell \mu_i x_i = y \right\} \right\rvert \lt \delta \, w_{\bar{\lambda}}(z).
```
Because $`\ell \ge 2`$, there exists at least one nonzero test vector $`\bar{\mu} \in \mathbb{F}_q^\ell \setminus \mathbb{F}_q \cdot \bar{\lambda}`$; strict inequality against a nonnegative count therefore forces $`w_{\bar{\lambda}}(z) \gt 0`$ for every $`(\delta, \bar{\lambda})`$-robust vector $`z`$.

**Lemma 3.1 (Minimal-length robustness).** Fix a prime power $`q \ge 2`$, an integer $`s \ge 2`$, and $`\delta \in (0, 1]`$. Set
```math
\gamma_j := \left(\frac{\delta}{4 q^s}\right)^{s - j} \quad (1 \le j \le s), \qquad \eta := \frac{\gamma_1}{4}, \qquad \varepsilon_j := \eta^j \quad (1 \le j \le s).
```
Let $`B \subseteq \mathbb{F}_q^n`$ be a nonempty subset satisfying $`\lvert B \rvert \ge \varepsilon_s^{-1/s} N^{1/s}`$. Let $`\ell \in \{1, \dots, s\}`$ be minimal such that there exist $`\bar{\lambda} \in (\mathbb{F}_q^*)^\ell`$ and $`Z \subseteq \mathbb{F}_q^n`$ satisfying property $`(P_\ell)`$:
```math
\lvert Z \rvert \le \varepsilon_\ell \lvert B \rvert^\ell \qquad \text{and} \qquad w_{\bar{\lambda}}(Z) \ge \gamma_\ell \lvert B \rvert^\ell.
```
Then $`2 \le \ell \le s`$, and the subset $`\hat{R} \subseteq Z`$ of $`(\delta, \bar{\lambda})`$-robust vectors with respect to $`B`$ satisfies
```math
w_{\bar{\lambda}}(\hat{R}) \ge \frac{\gamma_\ell}{2} \lvert B \rvert^\ell.
```

*Proof.* First, $`(P_s)`$ holds with $`Z = \mathbb{F}_q^n`$ and $`\bar{\lambda} = (1, \dots, 1)`$, because $`\lvert \mathbb{F}_q^n \rvert = N \le \varepsilon_s \lvert B \rvert^s`$ and $`w_{(1,\dots,1)}(\mathbb{F}_q^n) = \lvert B \rvert^s = \gamma_s \lvert B \rvert^s`$. On the other hand, $`(P_1)`$ fails: for any $`\lambda_1 \in \mathbb{F}_q^*`$ and $`Z \subseteq \mathbb{F}_q^n`$ with $`\lvert Z \rvert \le \varepsilon_1 \lvert B \rvert`$, injectivity of $`x \mapsto \lambda_1 x`$ gives $`w_{(\lambda_1)}(Z) \le \lvert Z \rvert \le \varepsilon_1 \lvert B \rvert = \frac{1}{4}\gamma_1 \lvert B \rvert \lt \gamma_1 \lvert B \rvert`$. Hence the minimal $`\ell`$ exists and satisfies $`2 \le \ell \le s`$, and $`(P_t)`$ fails for every $`1 \le t \le \ell - 1`$.

Fix $`\bar{\lambda} = (\lambda_1, \dots, \lambda_\ell) \in (\mathbb{F}_q^*)^\ell`$ and $`Z \subseteq \mathbb{F}_q^n`$ witnessing $`(P_\ell)`$, and let $`\hat{R}`$ be the set of $`(\delta, \bar{\lambda})`$-robust elements of $`Z`$. If $`z \in Z \setminus \hat{R}`$, there exist $`y \in \mathbb{F}_q^n`$ and $`\bar{\mu} \in \mathbb{F}_q^\ell \setminus \mathbb{F}_q \cdot \bar{\lambda}`$ ($`\bar{\mu} \ne 0`$) such that at least $`\delta w_{\bar{\lambda}}(z)`$ tuples $`\bar{x} \in B^\ell`$ satisfy $`\sum_{i=1}^\ell \lambda_i x_i = z`$ and $`\sum_{i=1}^\ell \mu_i x_i = y`$. Replacing $`(\bar{\mu}, y)`$ by
```math
\bar{\mu}' := \bar{\mu} - \frac{\mu_1}{\lambda_1} \bar{\lambda}, \qquad y' := y - \frac{\mu_1}{\lambda_1} z
```
preserves the set of solutions $`\bar{x} \in B^\ell`$ (since $`\sum \lambda_i x_i = z`$), satisfies $`\mu'_1 = 0`$, and keeps $`\bar{\mu}' \ne 0`$ (since $`\bar{\mu} \notin \mathbb{F}_q \cdot \bar{\lambda}`$). Thus every $`z \in Z \setminus \hat{R}`$ can be assigned a pair $`(\bar{\mu}_z, y_z)`$ where $`T_z := \mathop{\mathrm{supp}}(\bar{\mu}_z)`$ is a proper nonempty subset of $`[\ell]`$ (with $`1 \notin T_z`$) and
```math
\left\lvert \left\{ \bar{x} \in B^\ell : \sum_{i=1}^\ell \lambda_i x_i = z \text{ and } \sum_{i \in T_z} (\mu_z)_i x_i = y_z \right\} \right\rvert \ge \delta \, w_{\bar{\lambda}}(z).
```

Partition $`Z \setminus \hat{R}`$ into the sets $`B_{\bar{\mu}} := \{z \in Z \setminus \hat{R} : \bar{\mu}_z = \bar{\mu}\}`$ over all $`\bar{\mu} \in \mathbb{F}_q^\ell`$ with proper nonempty support $`T = \mathop{\mathrm{supp}}(\bar{\mu})`$; there are fewer than $`q^\ell`$ such vectors $`\bar{\mu}`$. Fix one such $`\bar{\mu}`$ with $`t := \lvert T \rvert \in \{1, \dots, \ell - 1\}`$, and set $`T^c := [\ell] \setminus T`$, $`\bar{\mu}_T := (\mu_i)_{i \in T} \in (\mathbb{F}_q^*)^t`$, and $`\bar{\lambda}_{T^c} := (\lambda_i)_{i \in T^c} \in (\mathbb{F}_q^*)^{\ell - t}`$. Define
```math
P := \{(z, y_z) : z \in B_{\bar{\mu}}\}, \qquad W(P) := \left\lvert \left\{ \bar{x} \in B^\ell : \left(\sum_{i=1}^\ell \lambda_i x_i, \, \sum_{i \in T} \mu_i x_i\right) \in P \right\} \right\rvert.
```
Since the pairs in $`P`$ have distinct first coordinates $`z \in B_{\bar{\mu}}`$,
```math
W(P) = \sum_{z \in B_{\bar{\mu}}} \left\lvert \left\{ \bar{x} \in B^\ell : \sum_{i=1}^\ell \lambda_i x_i = z, \, \sum_{i \in T} \mu_i x_i = y_z \right\} \right\rvert \ge \delta \, w_{\bar{\lambda}}(B_{\bar{\mu}}).
```

For each $`y \in \mathbb{F}_q^n`$, let $`P_y := \{z \in B_{\bar{\mu}} : y_z = y\}`$, and split $`\mathbb{F}_q^n`$ into
```math
Y_{\mathrm{large}} := \{y \in \mathbb{F}_q^n : \lvert P_y \rvert \gt \varepsilon_{\ell - t} \lvert B \rvert^{\ell - t}\}, \qquad Y_{\mathrm{small}} := \mathbb{F}_q^n \setminus Y_{\mathrm{large}}.
```
Because $`\sum_{y} \lvert P_y \rvert = \lvert B_{\bar{\mu}} \rvert \le \lvert Z \rvert \le \varepsilon_\ell \lvert B \rvert^\ell`$ and $`\varepsilon_\ell / \varepsilon_{\ell - t} = \eta^t = \varepsilon_t`$, we have
```math
\lvert Y_{\mathrm{large}} \rvert \le \frac{\varepsilon_\ell \lvert B \rvert^\ell}{\varepsilon_{\ell - t} \lvert B \rvert^{\ell - t}} = \varepsilon_t \lvert B \rvert^t.
```
Since $`1 \le t \lt \ell`$, the minimality of $`\ell`$ implies $`w_{\bar{\mu}_T}(Y_{\mathrm{large}}) \lt \gamma_t \lvert B \rvert^t`$. Each $`\bar{x}_T \in B^t`$ with $`\sum_{i \in T} \mu_i x_i \in Y_{\mathrm{large}}`$ has at most $`\lvert B \rvert^{\ell - t}`$ extensions $`\bar{x}_{T^c} \in B^{\ell - t}`$, so large fibers contribute at most $`\gamma_t \lvert B \rvert^\ell`$ to $`W(P)`$.

For small fibers, fix any $`\bar{x}_T = (x_i)_{i \in T} \in B^t`$ whose $`\bar{\mu}_T`$-sum $`y := \sum_{i \in T} \mu_i x_i`$ lies in $`Y_{\mathrm{small}}`$. Then $`(\sum_{i=1}^\ell \lambda_i x_i, y) \in P`$ holds if and only if
```math
\sum_{i \in T^c} \lambda_i x_i \in V(\bar{x}_T) := \left\{ z - \sum_{i \in T} \lambda_i x_i : z \in P_y \right\}.
```
Here $`\lvert V(\bar{x}_T) \rvert = \lvert P_y \rvert \le \varepsilon_{\ell - t} \lvert B \rvert^{\ell - t}`$. Since $`1 \le \ell - t \lt \ell`$, the minimality of $`\ell`$ gives $`w_{\bar{\lambda}_{T^c}}(V(\bar{x}_T)) \lt \gamma_{\ell - t} \lvert B \rvert^{\ell - t}`$. Summing over all $`\bar{x}_T \in B^t`$ shows that small fibers contribute at most $`\gamma_{\ell - t} \lvert B \rvert^\ell`$ to $`W(P)`$.

Combining both bounds and using $`\gamma_1 \lt \cdots \lt \gamma_{\ell - 1}`$, we obtain
```math
\delta \, w_{\bar{\lambda}}(B_{\bar{\mu}}) \le W(P) \le (\gamma_t + \gamma_{\ell - t}) \lvert B \rvert^\ell \le 2 \gamma_{\ell - 1} \lvert B \rvert^\ell.
```
Summing over all fewer than $`q^\ell`$ choices of $`\bar{\mu}`$ and noting $`\gamma_{\ell - 1} = \frac{\delta}{4 q^s} \gamma_\ell \le \frac{\delta}{4 q^\ell} \gamma_\ell`$ gives
```math
w_{\bar{\lambda}}(Z \setminus \hat{R}) \le q^\ell \cdot 2 \delta^{-1} \gamma_{\ell - 1} \lvert B \rvert^\ell \le \frac{\gamma_\ell}{2} \lvert B \rvert^\ell,
```
whence $`w_{\bar{\lambda}}(\hat{R}) = w_{\bar{\lambda}}(Z) - w_{\bar{\lambda}}(Z \setminus \hat{R}) \ge \frac{\gamma_\ell}{2} \lvert B \rvert^\ell`$. $`\square`$

**Corollary 3.2 (Eliminating length $`\ell = 2`$ on $`4`$-general subsets).** Under the hypotheses and notation of Lemma 3.1, suppose $`B \subseteq \{\phi = 1\}`$ contains neither a $`3`$-circuit nor a $`4`$-circuit, and $`\lvert B \rvert \ge 2 / \gamma_2`$. Then $`(P_2)`$ fails for $`B`$. Consequently, $`s \ge 3`$ and the minimal length $`\ell`$ returned by Lemma 3.1 satisfies $`3 \le \ell \le s`$.

*Proof.* Let $`\bar{\lambda} = (\lambda_1, \lambda_2) \in (\mathbb{F}_q^*)^2`$ and $`Z \subseteq \mathbb{F}_q^n`$ with $`\lvert Z \rvert \le \varepsilon_2 \lvert B \rvert^2`$. We claim that for every $`z \in \mathbb{F}_q^n`$, at most two ordered off-diagonal pairs $`(x_1, x_2) \in B^2`$ ($`x_1 \ne x_2`$) satisfy $`\lambda_1 x_1 + \lambda_2 x_2 = z`$. Indeed, if $`(x_1, x_2)`$ and $`(y_1, y_2)`$ are two distinct off-diagonal pairs with $`\lambda_1 x_1 + \lambda_2 x_2 = \lambda_1 y_1 + \lambda_2 y_2`$, then either $`\{x_1, x_2\} = \{y_1, y_2\}`$ (so $`(y_1, y_2) = (x_2, x_1)`$, at most one reversal), or $`U := \{x_1, x_2, y_1, y_2\} \subseteq B`$ has size $`3`$ or $`4`$. In the latter case,
```math
\lambda_1 x_1 + \lambda_2 x_2 - \lambda_1 y_1 - \lambda_2 y_2 = 0
```
is a nontrivial linear dependence on $`U`$: if $`\lvert U \rvert = 4`$, all four coefficients are nonzero; if $`\lvert U \rvert = 3`$, we cannot have $`x_1 = y_1`$ (which forces $`x_2 = y_2`$) or $`x_2 = y_2`$ (which forces $`x_1 = y_1`$), so either $`x_1 = y_2`$ (leaving nonzero coefficients $`\lambda_2`$ on $`x_2`$ and $`-\lambda_1`$ on $`y_1`$) or $`x_2 = y_1`$ (leaving $`\lambda_1`$ on $`x_1`$ and $`-\lambda_2`$ on $`y_2`$). Since $`B \subseteq \{\phi = 1\}`$ contains no $`1`$- or $`2`$-circuit (Lemma 1.2), any minimal linearly dependent subset of $`U`$ is a $`3`$-circuit or $`4`$-circuit in $`B`$, a contradiction.

Including the at most $`\lvert B \rvert`$ diagonal pairs $`(x, x)`$, we obtain
```math
w_{\bar{\lambda}}(Z) \le 2 \lvert Z \rvert + \lvert B \rvert \le 2 \varepsilon_2 \lvert B \rvert^2 + \lvert B \rvert.
```
Since $`\gamma_1 \le \gamma_2 \le 1`$, we have $`\varepsilon_2 = (\gamma_1 / 4)^2 \le \gamma_2 / 16`$, so $`2 \varepsilon_2 \le \gamma_2 / 8`$. Combined with $`\lvert B \rvert \ge 2 / \gamma_2`$, this gives
```math
w_{\bar{\lambda}}(Z) \le \frac{\gamma_2}{8} \lvert B \rvert^2 + \frac{\gamma_2}{2} \lvert B \rvert^2 \lt \gamma_2 \lvert B \rvert^2,
```
so $`(P_2)`$ fails. Since Lemma 3.1 guarantees $`2 \le \ell \le s`$, we must have $`3 \le \ell \le s`$. $`\square`$

---

## 4. Linearly independent multipartite copies and the Exact Kernel Lemma

**Lemma 4.1 (Linearly independent complete $`\ell`$-partite embeddings).** Let $`\ell \ge 1`$, $`m \ge 1`$, and $`\beta \in (0, 1]`$. Define positive constants $`c_{\ell, m}(\beta)`$ inductively by
```math
c_{1, m}(\beta) := \beta^m, \qquad c_{\ell, m}(\beta) := \frac{\beta^m}{2} \, c_{\ell - 1, m}\!\left(\frac{\beta^m}{2}\right) \quad (\ell \ge 2).
```
For every finite subset $`B \subseteq \mathbb{F}_q^n`$ and every subset $`\mathcal{E} \subseteq B^\ell`$ of size $`\lvert \mathcal{E} \rvert \ge \beta \lvert B \rvert^\ell`$, the number of tuples
```math
\big((u_{1,1}, \dots, u_{1,m}), \dots, (u_{\ell,1}, \dots, u_{\ell,m})\big) \in (B^m)^\ell
```
such that $`(u_{1, i_1}, \dots, u_{\ell, i_\ell}) \in \mathcal{E}`$ for all $`(i_1, \dots, i_\ell) \in [m]^\ell`$ is at least $`c_{\ell, m}(\beta) \lvert B \rvert^{\ell m}`$. In particular, if
```math
\lvert B \rvert \gt \frac{q^{\ell m}}{c_{\ell, m}(\beta)},
```
then at least one such tuple has all $`\ell m`$ vectors $`u_{i, j}`$ linearly independent over $`\mathbb{F}_q`$.

*Proof.* If $`B = \varnothing`$, the count $`0 \ge 0`$ holds trivially. Assume $`B`$ is nonempty, and proceed by induction on $`\ell \ge 1`$. For $`\ell = 1`$, $`\lvert \mathcal{E}^m \rvert = \lvert \mathcal{E} \rvert^m \ge \beta^m \lvert B \rvert^m = c_{1, m}(\beta) \lvert B \rvert^m`$. For $`\ell \ge 2`$, let $`d(x) := \lvert \{b \in B : (x, b) \in \mathcal{E}\} \rvert`$ for each $`x \in B^{\ell - 1}`$. Then $`\sum_{x \in B^{\ell - 1}} d(x) = \lvert \mathcal{E} \rvert \ge \beta \lvert B \rvert^\ell`$. By Jensen's inequality applied to the convex function $`t \mapsto t^m`$,
```math
\sum_{\bar{b} \in B^m} \lvert \mathcal{E}_{\bar{b}} \rvert = \sum_{x \in B^{\ell - 1}} d(x)^m \ge \lvert B \rvert^{\ell - 1} \left(\frac{\lvert \mathcal{E} \rvert}{\lvert B \rvert^{\ell - 1}}\right)^m \ge \beta^m \lvert B \rvert^{\ell - 1 + m},
```
where $`\mathcal{E}_{\bar{b}} := \{x \in B^{\ell - 1} : (x, b_j) \in \mathcal{E} \text{ for all } j \in [m]\}`$ for $`\bar{b} = (b_1, \dots, b_m) \in B^m`$. Let $`G := \{\bar{b} \in B^m : \lvert \mathcal{E}_{\bar{b}} \rvert \ge \frac{1}{2}\beta^m \lvert B \rvert^{\ell - 1}\}`$. Tuples outside $`G`$ contribute less than $`\lvert B \rvert^m \cdot \frac{1}{2}\beta^m \lvert B \rvert^{\ell - 1}`$, so $`\sum_{\bar{b} \in G} \lvert \mathcal{E}_{\bar{b}} \rvert \ge \frac{1}{2}\beta^m \lvert B \rvert^{\ell - 1 + m}`$. Since $`\lvert \mathcal{E}_{\bar{b}} \rvert \le \lvert B \rvert^{\ell - 1}`$, we get $`\lvert G \rvert \ge \frac{1}{2}\beta^m \lvert B \rvert^m`$. Applying the induction hypothesis to each $`\mathcal{E}_{\bar{b}} \subseteq B^{\ell - 1}`$ ($`\bar{b} \in G`$) yields at least
```math
\lvert G \rvert \cdot c_{\ell - 1, m}\!\left(\frac{\beta^m}{2}\right) \lvert B \rvert^{(\ell - 1) m} \ge c_{\ell, m}(\beta) \lvert B \rvert^{\ell m}
```
complete $`\ell`$-partite tuples.

For linear independence, any linearly dependent tuple $`(v_1, \dots, v_{\ell m}) \in B^{\ell m}`$ satisfies $`\sum_{t=1}^{\ell m} \alpha_t v_t = 0`$ for some nonzero $`\bar{\alpha} \in \mathbb{F}_q^{\ell m} \setminus \{0\}`$. For a fixed nonzero $`\bar{\alpha}`$, the coordinate $`v_{t_0}`$ at $`t_0 = \max \mathop{\mathrm{supp}}(\bar{\alpha})`$ is uniquely determined by the other $`\ell m - 1`$ entries, leaving at most $`\lvert B \rvert^{\ell m - 1}`$ tuples. Summing over all $`q^{\ell m} - 1 \lt q^{\ell m}`$ nonzero $`\bar{\alpha}`$ gives fewer than $`q^{\ell m} \lvert B \rvert^{\ell m - 1}`$ linearly dependent tuples in $`B^{\ell m}`$. Whenever $`\lvert B \rvert \gt q^{\ell m} / c_{\ell, m}(\beta)`$, this is strictly less than $`c_{\ell, m}(\beta) \lvert B \rvert^{\ell m}`$, so a linearly independent tuple exists. $`\square`$

**Lemma 4.2 (Exact Kernel Lemma).** Let $`U = (u_1, \dots, u_v)`$ be a tuple of pairwise distinct vectors in $`\mathbb{F}_q^n`$ with $`W_0 := \mathop{\mathrm{span}}_{\mathbb{F}_q}(U)`$ and kernel $`K_0 := \{\alpha \in \mathbb{F}_q^v : \sum_{t=1}^v \alpha_t u_t = 0\}`$. Fix $`\ell \ge 2`$, $`\bar{\lambda} = (\lambda_1, \dots, \lambda_\ell) \in (\mathbb{F}_q^*)^\ell`$, and nonzero vectors $`z_1, \dots, z_r \in W_0 \setminus \{0\}`$ represented as $`z_j = \sum_{t=1}^v \theta_{j, t} u_t`$. Suppose $`Y_j = (y_{j,1}, \dots, y_{j,\ell}) \in (\mathbb{F}_q^n)^\ell`$ ($`1 \le j \le r`$) satisfy:
1. $`\sum_{i=1}^\ell \lambda_i y_{j,i} = z_j`$ for every $`1 \le j \le r`$;
2. For every $`1 \le j \le r`$ and every $`\bar{\mu} \in \mathbb{F}_q^\ell \setminus \mathbb{F}_q \cdot \bar{\lambda}`$, we have $`\sum_{i=1}^\ell \mu_i y_{j,i} \notin W_{j-1}`$, where $`W_{j-1} := \mathop{\mathrm{span}}_{\mathbb{F}_q}(W_0 \cup \{y_{j', i} : 1 \le j' \lt j, \, 1 \le i \le \ell\})`$.

Then:
- **(a)** All $`v + r\ell`$ entries of the combined tuple $`S := (u_1, \dots, u_v, y_{1,1}, \dots, y_{r,\ell})`$ are pairwise distinct.
- **(b)** For each $`1 \le j \le r`$, let $`R_j \in \mathbb{F}_q^{v + r\ell}`$ denote the relation $`\sum_{i=1}^\ell \lambda_i y_{j,i} - \sum_{t=1}^v \theta_{j,t} u_t = 0`$. Then the kernel of $`S`$ has dimension $`\mathop{\mathrm{dim}} K_0 + r`$, and every relation $`(\alpha, \beta) \in \mathop{\mathrm{ker}}(S)`$ decomposes uniquely as
  $`\displaystyle (\alpha, \beta) = (\alpha^{(0)}, 0) + \sum_{j=1}^r c_j R_j \qquad (\alpha^{(0)} \in K_0, \ c_1, \dots, c_r \in \mathbb{F}_q),`$
  meaning $`\beta_{j, i} = c_j \lambda_i`$ and $`\alpha_t = \alpha_t^{(0)} - \sum_{j=1}^r c_j \theta_{j, t}`$.
- **(c) (Circuit extraction).** If $`U_{\mathrm{elim}} \subseteq \{1, \dots, v\}`$ is a set of base indices such that the subspace $`\{R \in \mathop{\mathrm{ker}}(S) : \alpha_t = 0 \text{ for all } t \in U_{\mathrm{elim}}\}`$ is $`1`$-dimensional, spanned by a nonzero relation $`R^*`$, then the subset of $`S`$ corresponding to $`\mathop{\mathrm{supp}}(R^*)`$ is an $`\mathbb{F}_q`$-circuit of size $`\lvert \mathop{\mathrm{supp}}(R^*) \rvert`$.

*Proof.* **(a)** By assumption $`u_1, \dots, u_v`$ are distinct. For any $`1 \le j \le r`$ and $`1 \le i \le \ell`$, the basis vector $`e_i \in \mathbb{F}_q^\ell`$ is not a scalar multiple of $`\bar{\lambda}`$ (since $`\ell \ge 2`$ and $`\bar{\lambda}`$ has full support), so condition (2) gives $`y_{j, i} \notin W_{j-1}`$. Hence $`y_{j, i}`$ is distinct from all $`u_t`$ and all $`y_{j', i'}`$ with $`j' \lt j`$. Next, if $`y_{j, i} = y_{j, i'}`$ for distinct $`i, i' \in [\ell]`$, then $`y_{j, i} - y_{j, i'} = 0 \in W_{j-1}`$, so condition (2) forces $`e_i - e_{i'} \in \mathbb{F}_q \cdot \bar{\lambda}`$. Since $`\bar{\lambda}`$ has full support $`[\ell]`$, this is impossible for $`\ell \ge 3`$; for $`\ell = 2`$, it forces $`\lambda_1 + \lambda_2 = 0`$, whence $`z_j = \lambda_1 y_{j,1} + \lambda_2 y_{j,2} = \lambda_1(y_{j,1} - y_{j,2}) = 0`$, contradicting $`z_j \ne 0`$. Thus all $`v + r\ell`$ entries are pairwise distinct.

**(b)** Suppose $`\sum_{t=1}^v \alpha_t u_t + \sum_{j=1}^r \sum_{i=1}^\ell \beta_{j, i} y_{j, i} = 0`$. By downward induction on $`j = r, r - 1, \dots, 1`$, once $`\beta_{j', i} = c_{j'} \lambda_i`$ for all $`j' \gt j`$, replacing $`\sum_{i=1}^\ell \beta_{j', i} y_{j', i}`$ by $`c_{j'} z_{j'} \in W_0`$ gives $`\sum_{i=1}^\ell \beta_{j, i} y_{j, i} \in W_{j-1}`$. By condition (2), $`(\beta_{j, 1}, \dots, \beta_{j, \ell}) = c_j \bar{\lambda}`$ for some $`c_j \in \mathbb{F}_q`$. After completing the induction down to $`j = 1`$, substituting all $`z_j = \sum_{t=1}^v \theta_{j, t} u_t`$ gives
```math
\sum_{t=1}^v \left(\alpha_t + \sum_{j=1}^r c_j \theta_{j, t}\right) u_t = 0,
```
so $`\alpha^{(0)} := (\alpha_t + \sum_{j=1}^r c_j \theta_{j, t})_{t=1}^v \in K_0`$. Uniqueness is immediate: if $`(\alpha^{(0)}, 0) + \sum_{j=1}^r c_j R_j = 0`$, then comparing the $`y_{j,1}`$-coordinate gives $`c_j \lambda_1 = 0 \implies c_j = 0`$ for every $`j`$, and hence $`\alpha^{(0)} = 0`$.

**(c)** Let $`S^* \subseteq S`$ be the set of vectors indexed by $`\mathop{\mathrm{supp}}(R^*)`$; its entries are pairwise distinct by part (a). By definition $`R^*`$ vanishes on every index outside $`\mathop{\mathrm{supp}}(R^*)`$, and in particular on $`U_{\mathrm{elim}}`$. Any linear relation among the vectors of $`S^*`$, padded by zeros outside $`\mathop{\mathrm{supp}}(R^*)`$, lies in $`\mathop{\mathrm{ker}}(S)`$ and vanishes on $`U_{\mathrm{elim}}`$, so it is an $`\mathbb{F}_q`$-scalar multiple of $`R^*`$. In particular, no proper subset of $`S^*`$ is linearly dependent (since every coordinate of $`R^*`$ on $`\mathop{\mathrm{supp}}(R^*)`$ is nonzero), so $`S^*`$ is an $`\mathbb{F}_q`$-circuit of size $`\lvert \mathop{\mathrm{supp}}(R^*) \rvert`$. $`\square`$

**Remark 4.3 (Existence of sequential robust realizations).** Whenever $`z_1, \dots, z_r \in \hat{R}`$ are $`(\delta, \bar{\lambda})`$-robust with respect to $`B`$, and $`\mathop{\mathrm{dim}} W_0 + (r - 1)\ell \le D`$ with $`\delta \le q^{-(\ell + D + 1)}`$, the tuples $`Y_1, \dots, Y_r \in B^\ell`$ required by Lemma 4.2 always exist sequentially. Indeed, at step $`j`$, $`\mathop{\mathrm{dim}} W_{j-1} \le D`$ so $`\lvert W_{j-1} \rvert \le q^D`$. By $`(\delta, \bar{\lambda})`$-robustness and a union bound over all fewer than $`q^\ell`$ vectors $`\bar{\mu} \in \mathbb{F}_q^\ell \setminus \mathbb{F}_q \cdot \bar{\lambda}`$ and all $`y \in W_{j-1}`$, the number of tuples $`Y_j \in B^\ell`$ with $`\sum \lambda_i y_{j,i} = z_j`$ violating condition (2) is strictly less than
```math
q^\ell \cdot q^D \cdot \delta \, w_{\bar{\lambda}}(z_j) \le q^{-1} w_{\bar{\lambda}}(z_j) \lt w_{\bar{\lambda}}(z_j),
```
leaving at least one valid tuple $`Y_j \in B^\ell`$.

---

## 5. Odd circuits from minimal length $`\ell \ge 3`$

**Proposition 5.1.** Let $`q`$ be an odd prime power, let $`k \ge 6`$, set $`s := \lfloor k/2 \rfloor \ge 3`$, and set $`D := 2 k^2`$ and $`\delta := q^{-(s + D + 1)}`$. Suppose $`B \subseteq \{\phi = 1\} \subseteq \mathbb{F}_q^n`$ admits an integer $`3 \le \ell \le s`$, a vector $`\bar{\lambda} = (\lambda_1, \dots, \lambda_\ell) \in (\mathbb{F}_q^*)^\ell`$, and a set $`\hat{R}`$ of $`(\delta, \bar{\lambda})`$-robust vectors with respect to $`B`$ satisfying $`w_{\bar{\lambda}}(\hat{R}) \ge \beta \lvert B \rvert^\ell`$. If
```math
\lvert B \rvert \gt \frac{q^{\ell k}}{c_{\ell, k}(\beta)},
```
then $`B`$ contains an $`\mathbb{F}_q`$-circuit of size $`2k + 1`$.

*Proof.* Set
```math
r := \left\lceil \frac{k}{\ell - 1} \right\rceil, \qquad d := r(\ell - 1) - k.
```
Since $`\ell \le \lfloor k/2 \rfloor`$, we have $`k \ge 2\ell \gt 2(\ell - 1)`$, so $`r \ge 3`$. Also $`0 \le d \le \ell - 2`$, and $`r = \lceil k/(\ell - 1) \rceil \le \lceil k/2 \rceil \le k`$. Moreover, if $`d = \ell - 2`$, then
```math
r(\ell - 1) = k + \ell - 2 \ge 2\ell + \ell - 2 = 3(\ell - 1) + 1 \gt 3(\ell - 1),
```
which forces $`r \ge 4`$.

We construct an explicit $`\ell`$-partite, $`\ell`$-uniform hypergraph $`\mathcal{H}`$ with vertex parts $`V_1, \dots, V_\ell`$ (each of size at most $`r \le k`$) and $`r`$ ordered edges $`e_1, \dots, e_r \in V_1 \times \cdots \times V_\ell`$ by specifying all degree-$`2`$ vertices; every remaining slot $`(j, i)`$ receives its own private degree-$`1`$ vertex in $`V_i`$:

1. **Path backbone ($`r - 1`$ opposite-parity overlaps):** For each $`j = 1, \dots, r - 1`$, edges $`e_j`$ and $`e_{j+1}`$ share a vertex $`p_j \in V_1`$ if $`j`$ is odd, or $`p_j \in V_2`$ if $`j`$ is even.
2. **One same-parity overlap (possible as $`r \ge 3`$, $`\ell \ge 3`$):** Edges $`e_1`$ and $`e_3`$ share a vertex $`q_0 \in V_3`$.
3. **Additional opposite-parity overlaps ($`d`$ vertices):** Set $`d' := \min(d, \ell - 3)`$.
   - For each $`m = 1, \dots, d'`$, edges $`e_1`$ and $`e_2`$ share a vertex $`q_m \in V_{3 + m}`$.
   - If $`d = \ell - 2`$ (so $`r \ge 4`$), add one final vertex $`q_{\ell - 2}`$:
     - when $`r = 4`$, edges $`e_1`$ and $`e_4`$ share $`q_{\ell - 2} \in V_2`$;
     - when $`r \ge 5`$, edges $`e_4`$ and $`e_5`$ share $`q_{\ell - 2} \in V_3`$.

We check that no slot $`(j, i)`$ is assigned more than one shared vertex:
- In $`V_1`$, the shared pairs are $`\{1,2\}, \{3,4\}, \{5,6\}, \dots`$, which are pairwise disjoint.
- In $`V_2`$, the path pairs are $`\{2,3\}, \{4,5\}, \dots`$; when $`r = 4`$, the only path pair in $`V_2`$ is $`\{2,3\}`$, which is disjoint from $`\{1,4\}`$.
- In $`V_3`$, $`q_0`$ uses $`\{1,3\}`$, which is disjoint from $`\{4,5\}`$ when $`r \ge 5`$.
- In each $`V_{3 + m}`$ ($`1 \le m \le d'`$), only $`\{1,2\}`$ is used.

Thus every shared vertex has degree $`2`$, and there are $`(r - 1) + 1 + d = r + d`$ degree-$`2`$ vertices in total. Since the sum of degrees is $`r\ell`$, the number of degree-$`1`$ (fresh) vertices is
```math
f := r\ell - 2(r + d) = r(\ell - 2) - 2d \ge 0
```
(indeed, $`3(\ell - 2) - 2(\ell - 3) = \ell \gt 0`$ for $`d \le \ell - 3`$, and $`4(\ell - 2) - 2(\ell - 2) = 2(\ell - 2) \gt 0`$ for $`d = \ell - 2`$), and the total number of vertices is $`v := \lvert V(\mathcal{H}) \rvert = r\ell - r - d`$. Every part $`V_i`$ has at most $`r \le k`$ vertices.

Let $`\mathcal{E} := \{(x_1, \dots, x_\ell) \in B^\ell : \sum_{i=1}^\ell \lambda_i x_i \in \hat{R}\}`$, so $`\lvert \mathcal{E} \rvert = w_{\bar{\lambda}}(\hat{R}) \ge \beta \lvert B \rvert^\ell`$. By Lemma 4.1 with $`m = k`$ and our lower bound on $`\lvert B \rvert`$, there is a copy of $`K^{(\ell)}_{k,\dots,k}`$ in $`\mathcal{E}`$ whose $`\ell k`$ vertices are linearly independent over $`\mathbb{F}_q`$. Restricting to $`\mathcal{H} \subseteq K^{(\ell)}_{k,\dots,k}`$ gives linearly independent vectors $`U = (u_w)_{w \in V(\mathcal{H})}`$ in $`B`$ such that for each edge $`e_j = (w_{j,1}, \dots, w_{j,\ell})`$ ($`1 \le j \le r`$),
```math
z_j := \sum_{i=1}^\ell \lambda_i u_{w_{j,i}} \in \hat{R} \cap W_0,
```
where $`W_0 := \mathop{\mathrm{span}}_{\mathbb{F}_q}(U)`$ has dimension $`v`$ and $`K_0 = \{0\}`$. Because $`u_{w_{j,1}}, \dots, u_{w_{j,\ell}}`$ are distinct linearly independent vectors and $`\lambda_i \in \mathbb{F}_q^*`$, every $`z_j \ne 0`$. Moreover,
```math
\mathop{\mathrm{dim}} W_0 + (r - 1)\ell \le v + r\ell \lt 2 r \ell \le 2 k s \le k^2 \lt D.
```
By Remark 4.3, we sequentially choose tuples $`Y_1, \dots, Y_r \in B^\ell`$ realizing $`z_1, \dots, z_r`$ and satisfying Lemma 4.2(1)–(2).

By Lemma 4.2(b), every linear relation on the $`v + r\ell`$ distinct vectors $`S = U \cup \{y_{j,i}\}`$ has the unique form $`\sum_{j=1}^r c_j R_j`$, where $`R_j`$ is $`\sum_{i=1}^\ell \lambda_i y_{j,i} - \sum_{i=1}^\ell \lambda_i u_{w_{j,i}} = 0`$. Because every vertex $`w \in V_i`$ appears only in slot $`i`$, its coefficient in $`\sum_{j=1}^r c_j R_j`$ is $`-\lambda_i \sum_{j : w \in e_j} c_j`$.

Put $`U_{\mathrm{elim}} := \{p_1, \dots, p_{r-1}\}`$. Requiring the coefficient of $`u_{p_j}`$ to vanish for $`1 \le j \le r - 1`$ imposes
```math
c_j + c_{j+1} = 0 \qquad (1 \le j \le r - 1),
```
whose solution space is $`1`$-dimensional, spanned by $`c_j^* := (-1)^{j-1}`$ ($`1 \le j \le r`$). Set $`R^* := \sum_{j=1}^r (-1)^{j-1} R_j`$. We check every entry of $`R^*`$:
- Every $`y_{j, i}`$ ($`r\ell`$ vectors) has coefficient $`(-1)^{j-1} \lambda_i \ne 0`$.
- Every degree-$`1`$ vertex $`u_w`$ ($`f = r\ell - 2(r + d)`$ vectors) appears in a single edge $`e_j`$ at some slot $`i`$, so its coefficient is $`-(-1)^{j-1} \lambda_i \ne 0`$.
- Every path vertex $`p_1, \dots, p_{r-1}`$ and every additional opposite-parity vertex $`q_1, \dots, q_d`$ connects two edges $`e_a, e_b`$ of opposite parity ($`a \not\equiv b \pmod 2`$), so its coefficient is $`-\lambda_i((-1)^{a-1} + (-1)^{b-1}) = 0`$.
- The same-parity vertex $`q_0 \in V_3`$ lies in $`e_1`$ and $`e_3`$, so its coefficient is
  $`\displaystyle -\lambda_3 (c_1^* + c_3^*) = -2 \lambda_3 \ne 0,`$
  because $`q`$ is odd ($`2 \ne 0`$ in $`\mathbb{F}_q`$).

Therefore the support of $`R^*`$ has size exactly
```math
\lvert \mathop{\mathrm{supp}}(R^*) \rvert = r\ell + \big(r\ell - 2(r + d)\big) + 1 = 2r(\ell - 1) - 2d + 1 = 2k + 1.
```
By Lemma 4.2(c), $`\mathop{\mathrm{supp}}(R^*)`$ yields an $`\mathbb{F}_q`$-circuit of size $`2k + 1`$ in $`B`$. $`\square`$

---

## 6. Odd circuits from minimal length $`\ell = 2`$

Now suppose $`q`$ is odd, $`k \ge 3`$, $`s := \max(2, \lfloor k/2 \rfloor)`$, $`D := 2k^2`$, $`L := q^{2k} + 1`$, and $`\delta := q^{-(s + D + 1)}`$. Suppose Lemma 3.1 applied to $`A' \subseteq \{\phi = 1\}`$ returns minimal length $`\ell = 2`$, giving $`\bar{\lambda} = (\lambda_1, \lambda_2) \in (\mathbb{F}_q^*)^2`$ and a set $`\hat{R}`$ of $`(\delta, \bar{\lambda})`$-robust vectors with respect to $`A'`$ satisfying $`w_{\bar{\lambda}}(\hat{R}) \ge \beta \lvert A' \rvert^2`$.

Let $`\mathcal{E} := \{(a, b) \in A' \times A' : a \ne b \text{ and } \lambda_1 a + \lambda_2 b \in \hat{R}\}`$. Viewing $`\mathcal{E}`$ as the edge set of a bipartite graph $`G`$ between left copy $`A'_L = A'`$ and right copy $`A'_R = A'`$, write $`N_G(x) := \{w \in A' : (x, w) \in \mathcal{E}\}`$ for $`x \in A'`$.

**Lemma 6.1 (Dependent random choice).** If $`\lvert A' \rvert \ge \max(2/\beta, \, 4 L^2 / \beta^2)`$, then there exists a subset $`X \subseteq A'`$ such that
1. $`\lvert X \rvert \ge \frac{\beta^2}{8} \lvert A' \rvert`$, and
2. For every pair of distinct elements $`x, x' \in X`$, we have $`\lvert N_G(x) \cap N_G(x') \rvert \ge L`$.

*Proof.* Removing at most $`\lvert A' \rvert \le \frac{\beta}{2} \lvert A' \rvert^2`$ diagonal pairs leaves $`\lvert \mathcal{E} \rvert \ge \frac{\beta}{2} \lvert A' \rvert^2`$. Pick $`u_1, u_2 \in A'_R`$ independently and uniformly at random, and set $`X_0 := \{x \in A'_L : (x, u_1), (x, u_2) \in \mathcal{E}\}`$. By Cauchy–Schwarz,
```math
\mathop{\mathrm{E}}[\lvert X_0 \rvert] = \sum_{x \in A'} \left(\frac{\lvert N_G(x) \rvert}{\lvert A' \rvert}\right)^2 \ge \lvert A' \rvert \left(\frac{\lvert \mathcal{E} \rvert}{\lvert A' \rvert^2}\right)^2 \ge \frac{\beta^2}{4} \lvert A' \rvert.
```
Call an unordered pair $`\{x, x'\} \subseteq A'`$ bad if $`\lvert N_G(x) \cap N_G(x') \rvert \lt L`$, and let $`B_{\mathrm{bad}}`$ be the number of bad pairs contained in $`X_0`$. Then
```math
\mathop{\mathrm{E}}[B_{\mathrm{bad}}] \lt \binom{\lvert A' \rvert}{2} \left(\frac{L}{\lvert A' \rvert}\right)^2 \lt \frac{L^2}{2}.
```
Hence $`\mathop{\mathrm{E}}[\lvert X_0 \rvert - B_{\mathrm{bad}}] \gt \frac{\beta^2}{4}\lvert A' \rvert - \frac{L^2}{2} \ge \frac{\beta^2}{8}\lvert A' \rvert`$. Fix a choice of $`(u_1, u_2)`$ achieving $`\lvert X_0 \rvert - B_{\mathrm{bad}} \ge \frac{\beta^2}{8}\lvert A' \rvert`$, and delete one element from each bad pair in $`X_0`$ to obtain $`X`$. $`\square`$

**Lemma 6.2 (Alternating-path $`+2P`$ extension).** Let $`X \subseteq A'`$ satisfy Lemma 6.1(2) with $`L = q^{2k} + 1`$, and assume $`\lvert X \rvert \gt q^{2k}`$. Suppose $`C = \{v_1, \dots, v_M\} \subseteq A'`$ is an $`\mathbb{F}_q`$-circuit of size $`M \in \{3, 7\}`$ containing at least one vertex $`u_0 := v_M \in X`$. Then for every integer $`P \ge 0`$ with $`M + 2P = 2k + 1`$, the set $`A'`$ contains an $`\mathbb{F}_q`$-circuit of size $`2k + 1`$.

*Proof.* For $`P = 0`$, $`C`$ itself has size $`2k + 1`$. Assume $`P \ge 1`$, and let $`R_0 : \sum_{i=1}^M \gamma_i v_i = 0`$ ($`\gamma_i \in \mathbb{F}_q^*`$) be the unique linear dependence on $`C`$ up to scalar. Put $`m' := \lceil P/2 \rceil \le k - 1`$.

First choose $`u_1, \dots, u_{m'} \in X`$ sequentially so that $`u_j \notin \mathop{\mathrm{span}}_{\mathbb{F}_q}(C \cup \{u_1, \dots, u_{j-1}\})`$ for each $`1 \le j \le m'`$. Because $`P \ge 1`$ gives $`m' = \lceil P/2 \rceil \le P`$ and $`M + 2P = 2k + 1`$, the forbidden subspace has dimension at most
```math
(M - 1) + (m' - 1) \le M + P - 2 = 2k - P - 1 \lt 2k,
```
so $`\lvert X \rvert \gt q^{2k}`$ ensures such a $`u_j`$ exists at every step.

Next, for $`j = 1, \dots, m'`$ sequentially, choose a common neighbor
```math
w_j \in \big(N_G(u_{j-1}) \cap N_G(u_j)\big) \setminus \mathop{\mathrm{span}}_{\mathbb{F}_q}(C \cup \{u_1, \dots, u_{m'}, w_1, \dots, w_{j-1}\}).
```
The forbidden subspace has dimension at most $`(M - 1) + m' + (m' - 1) \le M + 2m' - 2 \le M + P - 1 \le 2k`$, so its cardinality is at most $`q^{2k} \lt L`$, guaranteeing such a $`w_j`$ exists.

Consider the alternating sequence of $`P`$ edges of $`\mathcal{E}`$:
```math
e_1 = (u_0, w_1), \quad e_2 = (u_1, w_1), \quad e_3 = (u_1, w_2), \quad \dots, \quad e_P = \big(u_{\lfloor P/2 \rfloor}, \, w_{\lceil P/2 \rceil}\big).
```
Let $`v_1^{\mathrm{path}}, \dots, v_P^{\mathrm{path}}`$ be the $`P`$ new vertices appearing in $`e_1, \dots, e_P`$ in order along the path: $`v_{2t-1}^{\mathrm{path}} = w_t`$ and $`v_{2t}^{\mathrm{path}} = u_t`$. Then $`U := (v_1, \dots, v_M, v_1^{\mathrm{path}}, \dots, v_P^{\mathrm{path}})`$ consists of $`M + P`$ distinct vectors in $`A'`$ whose span $`W_0 := \mathop{\mathrm{span}}_{\mathbb{F}_q}(U)`$ has dimension $`M + P - 1`$ and $`1`$-dimensional kernel $`K_0 = \mathbb{F}_q \cdot R_0`$ (since $`v_1^{\mathrm{path}}, \dots, v_P^{\mathrm{path}}`$ are linearly independent modulo $`\mathop{\mathrm{span}}_{\mathbb{F}_q}(C)`$).

For each edge $`e_j = (a_j, b_j) \in \mathcal{E}`$ ($`1 \le j \le P`$), we have $`a_j \ne b_j`$ in $`A' \subseteq \{\phi = 1\}`$, so $`z_j := \lambda_1 a_j + \lambda_2 b_j \in \hat{R} \cap (W_0 \setminus \{0\})`$ by Lemma 1.2. Moreover,
```math
\mathop{\mathrm{dim}} W_0 + 2(P - 1) = M + 3P - 3 \le 3k \le D
```
(as $`k \ge 3 \implies 3k \le 2k^2 = D`$). By Remark 4.3, we sequentially pick $`Y_j = (y_{j,1}, y_{j,2}) \in (A')^2`$ satisfying Lemma 4.2(1)–(2) for $`z_1, \dots, z_P`$.

By Lemma 4.2(b), every relation on $`S = U \cup \{y_{j,1}, y_{j,2}\}`$ has the unique form $`c_0 R_0 + \sum_{j=1}^P c_j R_j`$, where $`R_j`$ is $`\lambda_1 y_{j,1} + \lambda_2 y_{j,2} - \lambda_1 a_j - \lambda_2 b_j = 0`$. Put
```math
U_{\mathrm{elim}} := \{u_0, v_1^{\mathrm{path}}, \dots, v_{P-1}^{\mathrm{path}}\}.
```
Notice that:
- $`u_0`$ appears in $`R_0`$ (coefficient $`\gamma_M \ne 0`$) and in $`R_1`$ (slot $`1`$, coefficient $`-\lambda_1`$), so vanishing at $`u_0`$ forces $`c_1 = (\gamma_M / \lambda_1) c_0`$.
- For each $`1 \le j \le P - 1`$, $`v_j^{\mathrm{path}}`$ appears only in $`R_j`$ and $`R_{j+1}`$, and in the **same slot** in both (slot $`2`$ if $`j`$ is odd, slot $`1`$ if $`j`$ is even), so vanishing at $`v_j^{\mathrm{path}}`$ forces $`c_j + c_{j+1} = 0`$.

Thus the space of relations vanishing on $`U_{\mathrm{elim}}`$ is $`1`$-dimensional, spanned by $`R^* = c_0^* R_0 + \sum_{j=1}^P c_j^* R_j`$ with $`c_0^* = 1`$ and $`c_j^* = (-1)^{j-1} \gamma_M / \lambda_1 \ne 0`$ ($`1 \le j \le P`$). The surviving vectors in $`\mathop{\mathrm{supp}}(R^*)`$ are:
- $`v_1, \dots, v_{M-1}`$ (coefficients $`\gamma_1, \dots, \gamma_{M-1} \ne 0`$),
- the final endpoint $`v_P^{\mathrm{path}}`$ (appearing only in $`R_P`$, coefficient $`-c_P^* \lambda_2`$ or $`-c_P^* \lambda_1`$, nonzero), and
- $`y_{j,1}, y_{j,2}`$ for $`1 \le j \le P`$ (coefficients $`c_j^* \lambda_1, c_j^* \lambda_2 \ne 0`$).

This gives exactly $`(M - 1) + 1 + 2P = M + 2P = 2k + 1`$ nonzero entries. By Lemma 4.2(c), $`\mathop{\mathrm{supp}}(R^*)`$ is an $`\mathbb{F}_q`$-circuit of size $`2k + 1`$ in $`A'`$. $`\square`$

**Lemma 6.3 (4-circuit to 7-circuit parity flip).** Let $`q`$ be an odd prime power and let $`X \subseteq A'`$ satisfy Lemma 6.1(2) with $`L = q^{2k} + 1`$. If $`X`$ contains a $`4`$-circuit $`C = \{x_1, x_2, x_3, x_4\}`$, then $`A'`$ contains a $`7`$-circuit $`C_7`$ containing at least one vertex of $`X`$.

*Proof.* Write the unique dependence of $`C`$ (up to scalar) as
```math
R_0 : \quad \alpha_1 x_1 + \alpha_2 x_2 + \alpha_3 x_3 + \alpha_4 x_4 = 0 \qquad (\alpha_1, \alpha_2, \alpha_3, \alpha_4 \in \mathbb{F}_q^*).
```
We cannot simultaneously have $`\alpha_1 + \alpha_2 = 0`$, $`\alpha_1 + \alpha_3 = 0`$, and $`\alpha_2 + \alpha_3 = 0`$, since summing the first two and subtracting the third would yield $`2 \alpha_1 = 0`$, contradicting that $`q`$ is odd and $`\alpha_1 \ne 0`$. Relabeling $`C`$, assume $`\alpha_1 + \alpha_2 \ne 0`$.

Since $`x_1, x_2 \in X`$ are distinct and $`\lvert \mathop{\mathrm{span}}_{\mathbb{F}_q}(C) \rvert = q^3 \lt L`$, we may pick a common neighbor
```math
w \in \big(N_G(x_1) \cap N_G(x_2)\big) \setminus \mathop{\mathrm{span}}_{\mathbb{F}_q}(C).
```
Then $`U := (x_1, x_2, x_3, x_4, w)`$ has $`5`$ distinct vectors, span $`W_0 := \mathop{\mathrm{span}}_{\mathbb{F}_q}(U)`$ of dimension $`4`$, and $`1`$-dimensional kernel $`K_0 = \mathbb{F}_q \cdot R_0`$. The edges $`(x_1, w), (x_2, w) \in \mathcal{E}`$ give nonzero sums $`z_1 := \lambda_1 x_1 + \lambda_2 w`$ and $`z_2 := \lambda_1 x_2 + \lambda_2 w`$ in $`\hat{R} \cap W_0`$. Since $`\mathop{\mathrm{dim}} W_0 + 2 = 6 \le D`$, Remark 4.3 yields sequential pairs $`Y_1 = (y_{1,1}, y_{1,2})`$ and $`Y_2 = (y_{2,1}, y_{2,2})`$ in $`(A')^2`$ satisfying Lemma 4.2(1)–(2).

By Lemma 4.2(b), every relation on $`S = U \cup \{y_{1,1}, y_{1,2}, y_{2,1}, y_{2,2}\}`$ has the unique form $`c_0 R_0 + c_1 R_1 + c_2 R_2`$, where
```math
R_1 : \ \lambda_1 y_{1,1} + \lambda_2 y_{1,2} - \lambda_1 x_1 - \lambda_2 w = 0, \qquad
R_2 : \ \lambda_1 y_{2,1} + \lambda_2 y_{2,2} - \lambda_1 x_2 - \lambda_2 w = 0.
```
Put $`U_{\mathrm{elim}} := \{x_1, w\}`$. Vanishing on $`x_1`$ gives $`c_0 \alpha_1 - c_1 \lambda_1 = 0 \implies c_1 = (\alpha_1 / \lambda_1) c_0`$, and vanishing on $`w`$ gives $`-(c_1 + c_2)\lambda_2 = 0 \implies c_2 = -c_1 = -(\alpha_1 / \lambda_1) c_0`$. Thus the solution space is $`1`$-dimensional, spanned by $`R^* := R_0 + (\alpha_1/\lambda_1) R_1 - (\alpha_1/\lambda_1) R_2`$. Evaluating the remaining seven entries of $`R^*`$:
- $`x_2`$ has coefficient $`\alpha_2 - (-\alpha_1/\lambda_1)\lambda_1 = \alpha_1 + \alpha_2 \ne 0`$;
- $`x_3`$ and $`x_4`$ have coefficients $`\alpha_3, \alpha_4 \ne 0`$;
- $`y_{1,1}, y_{1,2}`$ have coefficients $`\alpha_1, \alpha_1 \lambda_2 / \lambda_1 \ne 0`$;
- $`y_{2,1}, y_{2,2}`$ have coefficients $`-\alpha_1, -\alpha_1 \lambda_2 / \lambda_1 \ne 0`$.

By Lemma 4.2(c), $`C_7 := \{x_2, x_3, x_4, y_{1,1}, y_{1,2}, y_{2,1}, y_{2,2}\} \subseteq A'`$ is an $`\mathbb{F}_q`$-circuit of size $`7`$, and $`x_3 \in C_7 \cap X`$. $`\square`$

---

## 7. Assembly of constants and proof of the Main Theorem

*Proof of Part 2 of the Main Theorem.* Fix an odd prime power $`q \ge 3`$ and an integer $`k \ge 3`$. Set the parameters in the following non-circular order:
1. $`s := \max(2, \lfloor k/2 \rfloor)`$, $`D := 2 k^2`$, $`L := q^{2k} + 1`$;
2. $`\delta := q^{-(s + D + 1)}`$;
3. $`\gamma_j := (\delta / (4 q^s))^{s - j}`$ ($`1 \le j \le s`$), $`\eta := \gamma_1 / 4`$, $`\varepsilon_j := \eta^j`$ ($`1 \le j \le s`$), and $`\beta_0 := \gamma_1 / 2`$;
4. $`M_1 := \max\!\left(\frac{2}{\gamma_2}, \, \max_{3 \le \ell \le s} \frac{q^{\ell k}}{c_{\ell, k}(\beta_0)}\right)`$ (taking the inner maximum as $`0`$ when $`s = 2`$), where $`c_{\ell, k}`$ is from Lemma 4.1;
5.
```math
C' := \frac{8}{\beta_0^2} \max\!\left(\varepsilon_s^{-1/s}, \, 2\right) + \frac{8}{\beta_0^2} \max\!\left(M_1 + 1, \, q^{2k} + 1, \, \frac{2}{\beta_0}, \, \frac{4 L^2}{\beta_0^2}\right), \qquad C_{q, k} := q C' + 1.
```

Let $`A \subseteq \mathbb{F}_q^n`$ satisfy $`\lvert A \rvert \ge C_{q, k} N^{1/s}`$. By Lemma 1.2, there is an affine hyperplane slice $`A' = A \cap \{\phi = 1\}`$ of size
```math
\lvert A' \rvert \ge \frac{\lvert A \rvert - 1}{q} \ge C' N^{1/s}.
```
Since $`N^{1/s} \ge 1`$, we have $`\lvert A' \rvert \ge \varepsilon_s^{-1/s} N^{1/s}`$ and $`\lvert A' \rvert \gt M_1`$. Apply Lemma 3.1 to $`B = A'`$ with parameters $`(q, s, \delta)`$, obtaining minimal length $`\ell \in \{2, \dots, s\}`$, $`\bar{\lambda} \in (\mathbb{F}_q^*)^\ell`$, and a set $`\hat{R}`$ of $`(\delta, \bar{\lambda})`$-robust vectors with $`w_{\bar{\lambda}}(\hat{R}) \ge \frac{\gamma_\ell}{2}\lvert A' \rvert^\ell \ge \beta_0 \lvert A' \rvert^\ell`$.

- **Case 1: $`3 \le \ell \le s`$.** Necessarily $`s \ge 3`$, hence $`k \ge 6`$ and $`s = \lfloor k/2 \rfloor`$. Since $`\lvert A' \rvert \gt M_1 \ge q^{\ell k} / c_{\ell, k}(\beta_0)`$, Proposition 5.1 produces an $`\mathbb{F}_q`$-circuit of size $`2k + 1`$ in $`A'`$.

- **Case 2: $`\ell = 2`$.** Since $`\lvert A' \rvert \ge \max(2/\beta_0, \, 4L^2/\beta_0^2)`$, Lemma 6.1 gives a subset $`X \subseteq A'`$ of size
  $`\displaystyle \lvert X \rvert \ge \frac{\beta_0^2}{8} \lvert A' \rvert \ge \max\!\left(\varepsilon_s^{-1/s}, \, 2\right) N^{1/s} + \max\!\left(M_1 + 1, \, q^{2k} + 1\right)`$
  such that every pair of distinct elements of $`X`$ has at least $`L`$ common neighbors in $`G`$.
  - **Subcase 2a:** $`X`$ contains a $`3`$-circuit $`C`$. Applying Lemma 6.2 with $`M = 3`$ and $`P = k - 1 \ge 2`$ gives an $`\mathbb{F}_q`$-circuit of size $`2k + 1`$ in $`A'`$.
  - **Subcase 2b:** $`X`$ contains a $`4`$-circuit. Lemma 6.3 produces a $`7`$-circuit $`C_7 \subseteq A'`$ containing a vertex of $`X`$. Applying Lemma 6.2 with $`M = 7`$ and $`P = k - 3 \ge 0`$ gives an $`\mathbb{F}_q`$-circuit of size $`2k + 1`$ in $`A'`$.
  - **Subcase 2c:** $`X`$ contains neither a $`3`$-circuit nor a $`4`$-circuit. Since $`\lvert X \rvert \ge \varepsilon_s^{-1/s} N^{1/s}`$ and $`\lvert X \rvert \gt M_1 \ge 2 / \gamma_2`$, applying Lemma 3.1 and Corollary 3.2 to $`B = X`$ rules out $`s = 2`$ (so $`s \ge 3`$, hence $`k \ge 6`$) and returns minimal length $`3 \le \ell' \le s`$, $`\bar{\lambda}' \in (\mathbb{F}_q^*)^{\ell'}`$, and a set $`\hat{R}'`$ of $`(\delta, \bar{\lambda}')`$-robust vectors with respect to $`X`$ satisfying $`w_{\bar{\lambda}'}(\hat{R}') \ge \beta_0 \lvert X \rvert^{\ell'}`$. Because $`\lvert X \rvert \gt M_1 \ge q^{\ell' k} / c_{\ell', k}(\beta_0)`$, Proposition 5.1 applied to $`B = X`$ produces an $`\mathbb{F}_q`$-circuit of size $`2k + 1`$ in $`X \subseteq A'`$.

In every case, $`A' \subseteq A \cap \{\phi = 1\}`$ contains an $`\mathbb{F}_q`$-circuit of size $`2k + 1`$. By Lemma 1.2 (and Proposition 1.1), this circuit yields an $`\mathbb{F}_q`$-linearly generic solution in $`A`$ to some affine-type $`\mathbb{F}_q`$-linear equation in $`2k + 1`$ variables with nonzero coefficients (where the coefficient vector may depend on $`A`$; no claim is made for a fixed coefficient vector).

Finally, defining $`\delta_q(k) := 0`$ for $`k \in \{1, 2\}`$ (where $`\lvert A \rvert \le N = N^{1 - 0}`$ holds trivially; positive savings for $`k \in \{1, 2\}`$ are also noted in [Frederickson and Yepremyan, p. 31](https://arxiv.org/pdf/2610.02177v1#page=31) via Sauermann, *Math. Ann.* 386, 2023) and $`\delta_q(k) := 1 - 1 / \max(2, \lfloor k/2 \rfloor)`$ for $`k \ge 3`$ gives $`\delta_q(k) \to 1`$ as $`k \to \infty`$ with $`1 - \delta_q(k) = \Theta(1/k)`$, matching Proposition 1.3 up to an asymptotic factor of $`4`$ in the exponent as $`k \to \infty`$. $`\square`$
