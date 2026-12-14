# Proof of Conjecture 3.10 (Micheli–Papikian) via Ultrametric Trace Duality

## 1. Conjecture Statement and Primary Source

**Primary source:** Giacomo Micheli and Mihran Papikian, *Stabilization of isogeny spaces between supersingular Drinfeld modules*, arXiv:2604.17080 (2026), Section 3.4, Conjecture 3.10 (`conj:emax-bound`).

**Setup and conventions (following Sections 2–3 of Micheli–Papikian):**
- Let $`A = \mathbb{F}_q[T]`$ ($`q`$ an arbitrary prime power) and $`F = \mathbb{F}_q(T)`$. Fix a prime (maximal ideal) $`\mathfrak{p} \triangleleft A`$ of degree $`d \ge 1`$, and denote by the same symbol its monic generator $`\mathfrak{p} \in A_+`$, with residue field $`\mathbb{F}_{\mathfrak{p}} = A/\mathfrak{p} \cong \mathbb{F}_{q^d}`$.
- Let $`F_\infty = \mathbb{F}_q((1/T))`$ be the completion of $`F`$ at $`\infty`$, with ring of integers $`\mathcal{O}_\infty = \mathbb{F}_q[[1/T]]`$, uniformizer $`\varpi_\infty = T^{-1}`$, normalized valuation $`\mathop{\mathrm{ord}}_\infty : F_\infty^\times \twoheadrightarrow \mathbb{Z}`$ satisfying $`\mathop{\mathrm{ord}}_\infty|_{A\setminus\{0\}} = -\deg_T`$, and absolute value $`|x|_\infty = q^{-\mathop{\mathrm{ord}}_\infty(x)}`$.
- Fix an integer $`r \ge 2`$. Let $`D`$ be the central division algebra over $`F`$ of dimension $`r^2`$ with local Hasse invariants $`1/r`$ at $`\mathfrak{p}`$, $`-1/r`$ at $`\infty`$, and $`0`$ at all other places of $`F`$. (Our Theorem A below holds more generally for any central division algebra $`D/F`$ of degree $`r`$ ramified precisely at $`\mathfrak{p}`$ and $`\infty`$.)
- Let $`D_\infty = D \otimes_F F_\infty`$. The valuation $`\mathop{\mathrm{ord}}_\infty`$ extends uniquely to the $`\mathbb{Q}`$-valued valuation $`w(x) := \frac{1}{r}\mathop{\mathrm{ord}}_\infty(\mathop{\mathrm{Nr}}(x))`$ on $`D_\infty^\times`$ (value group $`\frac{1}{r}\mathbb{Z}`$, $`w(0) = +\infty`$), where $`\mathop{\mathrm{Nr}} = \mathop{\mathrm{Nrd}}_{D/F}`$ denotes the reduced norm. The corresponding multiplicative ultrametric norm is $`\|x\|_D := |\mathop{\mathrm{Nr}}(x)|_\infty^{1/r} = q^{-w(x)}`$.
- For supersingular Drinfeld modules $`\phi, \psi`$ of rank $`r`$ in $`A`$-characteristic $`\mathfrak{p}`$ over $`\overline{\mathbb{F}}_{\mathfrak{p}}`$, $`\mathop{\mathrm{End}}(\phi)`$ is a maximal $`A`$-order in $`D`$ and $`\mathop{\mathrm{Hom}}(\phi, \psi)`$ is a free $`A`$-module of rank $`r^2`$ equipped with the $`\tau`$-degree $`\deg_\tau(u) = \deg_T(\mathfrak{N}(u))`$ and norm $`\|u\|_D = q^{\deg_\tau(u)/r}`$ extending to $`\mathop{\mathrm{Hom}}(\phi, \psi) \otimes_A F_\infty`$. On any maximal $`A`$-order $`\Lambda \subset D`$, $`\deg_\tau(u) = \deg_T(\mathop{\mathrm{Nr}}(u)) = -r w(u) \ge 0`$ for $`u \in \Lambda \setminus \{0\}`$.
- A *successive-minima basis* (SMB) of a lattice $`\Lambda`$ is an $`A`$-basis $`u_1, \dots, u_{r^2}`$ realizing the successive minima of $`(\Lambda, \|\cdot\|_D)`$ (Taguchi, [Lem. 4.2]), ordered so that $`e_1(\Lambda) \le e_2(\Lambda) \le \cdots \le e_{r^2}(\Lambda) =: e_{\max}(\Lambda)`$ where $`e_k(\Lambda) = \deg_\tau(u_k)`$. An $`A`$-basis $`\{u_k\}`$ is an SMB if and only if it is *norm-orthogonal*: for all $`c_1, \dots, c_{r^2} \in F_\infty`$,
  

```math
\left\|\sum_{k=1}^{r^2} c_k u_k\right\|_D = \max_{1 \le k \le r^2} |c_k|_\infty \|u_k\|_D, \qquad\text{equivalently}\qquad w\!\left(\sum_{k=1}^{r^2} c_k u_k\right) = \min_{1 \le k \le r^2}\bigl(\mathop{\mathrm{ord}}_\infty(c_k) + w(u_k)\bigr).
```

**Conjecture 3.10 (`conj:emax-bound`, verbatim):**
> For every lattice $`\Lambda`$ (i.e., every maximal $`A`$-order $`\Lambda`$ in $`D`$, and every bimodule $`\mathop{\mathrm{Hom}}(\phi, \psi)`$), $`e_{\max}(\Lambda) \le (r-1)d`$.

---

## 2. Main Results

We prove Conjecture 3.10 unconditionally for **all** ranks $`r \ge 2`$, **all** prime powers $`q`$ (including wild characteristic $`\mathop{\mathrm{char}}(\mathbb{F}_q) \mid r`$), **all** primes $`\mathfrak{p}`$ of degree $`d \ge 1`$ (including $`\gcd(r, d) > 1`$ and $`d = 1`$), **every** maximal $`A`$-order $`\Lambda \subset D`$ (more generally, every normal fractional $`A`$-ideal between maximal orders), and **every** isogeny bimodule $`\mathop{\mathrm{Hom}}(\phi, \psi)`$.

In fact, we establish a much stronger **Exact Ultrametric Trace-Duality Theorem** governing the entire multiset of successive minima $`\{e_k\}`$, which immediately implies Conjecture 3.10, characterizes equality precisely, yields the optimal stabilization theorem in all ranks $`r \ge 2`$ without automorphic machinery, and produces an exact Riemann–Roch functional equation for $`\dim_{\mathbb{F}_q}\mathcal{M}_s(\phi, \psi)`$ and for the cohomology of Mornev's vector bundles on $`\mathbb{P}^1_{\mathbb{F}_q}`$.

### Theorem A (Exact Trace Duality for Maximal Orders and Normal Ideals)
Let $`D`$ be a central division algebra of dimension $`r^2`$ ($`r \ge 2`$) over $`F = \mathbb{F}_q(T)`$ ramified precisely at $`\mathfrak{p}`$ (of degree $`d \ge 1`$) and $`\infty`$. Let $`I \subset D`$ be any full $`A`$-lattice whose left order $`\mathcal{O}_L(I) := \{x \in D : xI \subseteq I\}`$ is a maximal $`A`$-order in $`D`$. Let $`\mathfrak{n}(I) \in F^\times`$ generate the reduced norm fractional ideal $`\mathop{\mathrm{Nr}}(I) := \sum_{x \in I} A \cdot \mathop{\mathrm{Nr}}(x) = \mathfrak{n}(I) A`$, and equip $`I`$ with the normalized $`\tau`$-degree

```math
\deg_{\tau, I}(x) := \deg_T\!\left(\frac{\mathop{\mathrm{Nr}}(x)}{\mathfrak{n}(I)}\right) = -r w(x) - \deg_T(\mathfrak{n}(I)) \in \mathbb{Z}_{\ge 0} \qquad (x \in I \setminus \{0\}).
```

Let $`I^\# := \{y \in D : \mathop{\mathrm{Trd}}_{D/F}(yx) \in A \text{ for all } x \in I\}`$ be the reduced trace dual lattice. Then:
1. $`I^\#`$ is a full $`A`$-lattice with maximal left order $`\mathcal{O}_R(I) := \{x \in D : Ix \subseteq I\}`$ and reduced norm ideal $`\mathop{\mathrm{Nr}}(I^\#) = \mathfrak{p}^{-(r-1)} \mathop{\mathrm{Nr}}(I)^{-1}`$.
2. If $`u_1, \dots, u_{r^2}`$ is an SMB of $`I`$ with normalized $`\tau`$-degrees $`e_1(I) \le \dots \le e_{r^2}(I)`$, then its dual $`A`$-basis $`u_1^\#, \dots, u_{r^2}^\#`$ of $`I^\#`$ (uniquely determined by $`\mathop{\mathrm{Trd}}_{D/F}(u_j^\# u_i) = \delta_{ij}`$) is an SMB of $`I^\#`$ (in reverse order), and satisfies
   

```math
e_k(I) + e_{r^2 + 1 - k}(I^\#) = (r-1)d \qquad \text{for all } 1 \le k \le r^2.
```

3. Consequently,
   

```math
e_{\max}(I) = (r-1)d - e_1(I^\#) \le (r-1)d.
```

4. In particular, for every maximal $`A`$-order $`\Lambda \subset D`$ (where $`\mathfrak{n}(\Lambda) = 1`$ and $`\deg_{\tau, \Lambda} = \deg_\tau`$), we have $`e_{\max}(\Lambda) \le (r-1)d`$, with equality $`e_{\max}(\Lambda) = (r-1)d`$ if and only if the unique maximal two-sided ideal $`\mathfrak{P}_\Lambda`$ of $`\Lambda`$ lying over $`\mathfrak{p}`$ is principal.

### Theorem B (Exact Trace Duality for $`\mathop{\mathrm{Hom}}(\phi, \psi)`$)
Let $`\phi, \psi`$ be supersingular Drinfeld modules of rank $`r \ge 2`$ in $`A`$-characteristic $`\mathfrak{p}`$ over $`\overline{\mathbb{F}}_{\mathfrak{p}}`$. Let $`\phi^{(q^{-d})}`$ (resp. $`\psi^{(q^d)}`$) denote the Drinfeld module obtained by raising all coefficients of $`\phi_T`$ (resp. $`\psi_T`$) to the $`q^{-d}`$-th (resp. $`q^d`$-th) power. Then:
1. The successive-minima multisets of $`\mathop{\mathrm{Hom}}(\phi, \psi)`$ and $`\mathop{\mathrm{Hom}}(\psi, \phi^{(q^{-d})})`$ (equivalently $`\mathop{\mathrm{Hom}}(\psi^{(q^d)}, \phi)`$) satisfy the exact duality
   

```math
e_k\bigl(\mathop{\mathrm{Hom}}(\phi, \psi)\bigr) + e_{r^2 + 1 - k}\bigl(\mathop{\mathrm{Hom}}(\psi, \phi^{(q^{-d})})\bigr) = (r-1)d \qquad \text{for all } 1 \le k \le r^2.
```

2. Consequently,
   

```math
e_{\max}\bigl(\mathop{\mathrm{Hom}}(\phi, \psi)\bigr) = (r-1)d - e_1\bigl(\mathop{\mathrm{Hom}}(\psi, \phi^{(q^{-d})})\bigr) \le (r-1)d,
```

   with equality if and only if $`\psi^{(q^d)} \cong \phi`$ over $`\overline{\mathbb{F}}_{\mathfrak{p}}`$.
3. In particular, for $`\Lambda = \mathop{\mathrm{End}}(\phi)`$, we have $`e_{\max}(\mathop{\mathrm{End}}(\phi)) = (r-1)d`$ if and only if $`\phi^{(q^d)} \cong \phi`$, in which case the multiset $`\{e_k(\mathop{\mathrm{End}}(\phi))\}`$ is palindromic: $`e_k + e_{r^2 + 1 - k} = (r-1)d`$ for all $`1 \le k \le r^2`$.

### Corollaries (Consequences in Micheli–Papikian)
- **Corollary 1 (Sharp Stabilization in All Ranks):** By Theorem 3.17 (`thm:main-stabilization`) of Micheli–Papikian, for all $`r \ge 2`$, all primes $`\mathfrak{p}`$ of degree $`d \ge 1`$, all supersingular rank-$`r`$ Drinfeld modules $`\phi, \psi`$ of $`A`$-characteristic $`\mathfrak{p}`$, and every integer $`s \ge \max\bigl(0, (r-1)(d-1) - 1\bigr)`$ (and also at $`s = -1`$ when $`d = 1`$ under the convention $`\mathcal{M}_{-1} = 0`$),
  

```math
\dim_{\mathbb{F}_q} \mathcal{M}_s(\phi, \psi) = r(s + 1) - \frac{r(r-1)(d-1)}{2}.
```

  This generalizes Theorem 1.2 / Theorem 5.5 of Micheli–Papikian from $`r = 2`$ to all ranks $`r \ge 2`$ by completely elementary local-global methods.
- **Corollary 2 (Exact Riemann–Roch Functional Equation and Cohomology Vanishing):** For every integer $`s \ge 0`$,
  

```math
\dim_{\mathbb{F}_q} \mathcal{M}_s(\phi, \psi) = r(s+1) - \frac{r(r-1)(d-1)}{2} + \dim_{\mathbb{F}_q} \mathcal{M}_{(r-1)(d-1)-2-s}\bigl(\psi, \phi^{(q^{-d})}\bigr)
```

  (with the convention $`\mathcal{M}_t = 0`$ for $`t < 0`$). Equivalently, for Mornev's vector bundles $`\mathcal{E}_{i_s}`$ on $`X = \mathbb{P}^1_{\mathbb{F}_q}`$ (Section 4 of Micheli–Papikian, Proposition 4.9 / Corollary 4.10),
  

```math
h^1\bigl(X, \mathcal{E}_{i_s}(j_s \infty)\bigr) = \dim_{\mathbb{F}_q} \mathcal{M}_{(r-1)(d-1)-2-s}\bigl(\psi, \phi^{(q^{-d})}\bigr) \qquad (\forall s \ge 0),
```

  and in particular $`H^1(X, \mathcal{E}_{i_s}(j_s \infty)) = 0`$ for all $`s \ge (r-1)(d-1) - 1`$.

---

## 3. Complete Step-by-Step Proof

### 3.1. Local Reduced Trace and Inverse Different of a Local Division Algebra

We first record the exact valuation properties of the reduced trace on any central division algebra over a non-archimedean local field with finite residue field. The argument is completely characteristic-free (it holds verbatim when $`\mathop{\mathrm{char}}(K) \mid r`$).

**Lemma 1 (Local Reduced Trace and Duals of Ideal Powers).**
*Let $`K`$ be a non-archimedean local field with discrete valuation $`v_K : K^\times \twoheadrightarrow \mathbb{Z}`$, ring of integers $`\mathcal{O}_K`$, uniformizer $`\varpi_K`$, and finite residue field $`\mathbb{F}_Q`$ ($`Q`$ any prime power). Let $`\mathcal{D}`$ be a central division algebra of dimension $`r^2`$ ($`r \ge 2`$) over $`K`$, with normalized valuation $`w(z) := \frac{1}{r} v_K(\mathop{\mathrm{Nr}}_{\mathcal{D}/K}(z))`$, unique maximal order $`\mathcal{O}_{\mathcal{D}} = \{z \in \mathcal{D} : w(z) \ge 0\}`$, and maximal two-sided ideal $`\mathfrak{P}_{\mathcal{D}} = \{z \in \mathcal{D} : w(z) \ge 1/r\}`$. Then:*
1. *For every $`z \in \mathcal{D}`$,*
   

```math
v_K\bigl(\mathop{\mathrm{Trd}}_{\mathcal{D}/K}(z)\bigr) \ge \lceil w(z) \rceil.
```

2. *The reduced trace pairing $`(x, y) \mapsto \mathop{\mathrm{Trd}}_{\mathcal{D}/K}(yx)`$ on $`\mathcal{D}`$ is nondegenerate, and for every integer $`m \in \mathbb{Z}`$, the $`\mathcal{O}_K`$-dual of $`\mathfrak{P}_{\mathcal{D}}^m = \{z \in \mathcal{D} : w(z) \ge m/r\}`$ is*
   

```math
(\mathfrak{P}_{\mathcal{D}}^m)^\# := \bigl\{y \in \mathcal{D} : \mathop{\mathrm{Trd}}_{\mathcal{D}/K}(y \mathfrak{P}_{\mathcal{D}}^m) \subseteq \mathcal{O}_K\bigr\} = \mathfrak{P}_{\mathcal{D}}^{-(r-1)-m}.
```

*Proof.*
By the classification of central division algebras over local fields (Reiner, *Maximal Orders*, Thms. 14.3 and 14.9), $`\mathcal{D}`$ is isomorphic to a cyclic algebra

```math
\mathcal{D} = \bigoplus_{j=0}^{r-1} L \pi^j, \qquad \pi^r = \varpi_K, \qquad \pi \alpha = \sigma(\alpha) \pi \quad (\alpha \in L),
```

where $`L/K`$ is the unique unramified field extension of degree $`r`$ (with ring of integers $`\mathcal{O}_L`$ and residue field $`\mathbb{F}_{Q^r}`$) and $`\sigma`$ is a generator of $`\mathop{\mathrm{Gal}}(L/K) \cong \mathbb{Z}/r\mathbb{Z}`$ chosen to match the Hasse invariant of $`\mathcal{D}`$. (Explicitly, if $`\mathop{\mathrm{inv}}(\mathcal{D}) = a/r \pmod{\mathbb{Z}}`$ with $`\gcd(a, r) = 1`$, choosing $`\sigma`$ to be the appropriate power $`\mathop{\mathrm{Frob}}_Q^s`$ with $`\gcd(s, r) = 1`$ realizes $`\mathcal{D}`$ with $`\pi^r = \varpi_K`$.)

View $`\mathcal{D}`$ as a right $`L`$-vector space with basis $`1, \pi, \dots, \pi^{r-1}`$. Left multiplication by $`z \in \mathcal{D}`$ is $`L`$-linear, giving a nonzero $`L`$-algebra homomorphism $`\rho : \mathcal{D} \otimes_K L \to \mathop{\mathrm{End}}_L(\mathcal{D}) \cong M_r(L)`$. Since $`\mathcal{D}`$ is central simple over $`K`$, $`\mathcal{D} \otimes_K L`$ is a simple $`L`$-algebra of dimension $`r^2 = \dim_L M_r(L)`$, so $`\rho`$ is an isomorphism. In particular:
- Since $`M_r(L)`$ has nondegenerate matrix trace $`(X, Y) \mapsto \mathop{\mathrm{tr}}(YX)`$ over every field (its Gram matrix in the elementary matrix basis $`\{E_{ij}\}`$ is a permutation matrix of determinant $`\pm 1`$), the reduced trace pairing $`(x, y) \mapsto \mathop{\mathrm{Trd}}_{\mathcal{D}/K}(yx)`$ is nondegenerate in every characteristic.
- For $`z = \sum_{j=0}^{r-1} c_j \pi^j`$ ($`c_j \in L`$), the relation $`c_j \pi^j \cdot \pi^i = \pi^{i+j} \sigma^{-(i+j)}(c_j)`$ (or $`\pi^{i+j-r} \varpi_K \sigma^{-(i+j-r)}(c_j)`$ when $`i + j \ge r`$) shows that left multiplication by $`c_j \pi^j`$ ($`1 \le j \le r-1`$) has zero diagonal entries, while left multiplication by $`c_0`$ is diagonal with entries $`\sigma^{-i}(c_0)`$ ($`0 \le i \le r-1`$). Hence
  

```math
\mathop{\mathrm{Trd}}_{\mathcal{D}/K}\!\left(\sum_{j=0}^{r-1} c_j \pi^j\right) = \sum_{i=0}^{r-1} \sigma^{-i}(c_0) = \mathop{\mathrm{Tr}}_{L/K}(c_0).
```

- Left multiplication by $`\pi`$ has the companion matrix of $`X^r - \varpi_K`$, whose determinant is $`(-1)^{r-1}\varpi_K`$, so $`w(\pi) = \frac{1}{r} v_K(\varpi_K) = \frac{1}{r}`$. For $`\alpha \in L^\times`$, $`\mathop{\mathrm{Nr}}_{\mathcal{D}/K}(\alpha) = N_{L/K}(\alpha)`$ and $`L/K`$ is unramified, so $`w(\alpha) = \frac{1}{r} v_K(N_{L/K}(\alpha)) = v_L(\alpha) \in \mathbb{Z}`$. Since the valuations $`w(c_j \pi^j) = v_L(c_j) + j/r`$ lie in pairwise distinct cosets of $`\mathbb{Z}`$ inside $`\frac{1}{r}\mathbb{Z}`$, the ultrametric inequality is an equality:
  

```math
w\!\left(\sum_{j=0}^{r-1} c_j \pi^j\right) = \min_{0 \le j \le r-1}\left(v_L(c_j) + \frac{j}{r}\right).
```

  In particular $`\mathfrak{P}_{\mathcal{D}}^m = \pi^m \mathcal{O}_{\mathcal{D}} = \mathcal{O}_{\mathcal{D}} \pi^m`$ for all $`m \in \mathbb{Z}`$, and $`\mathcal{O}_{\mathcal{D}} = \bigoplus_{j=0}^{r-1} \mathcal{O}_L \pi^j`$.

**Proof of (1):** For $`z = \sum_{j=0}^{r-1} c_j \pi^j`$, we have $`v_L(c_0) \ge w(z)`$. Since $`v_L(c_0) \in \mathbb{Z}`$, this forces $`v_L(c_0) \ge \lceil w(z) \rceil`$. Because $`\sigma`$ preserves $`v_L`$, the ultrametric inequality gives

```math
v_K\bigl(\mathop{\mathrm{Trd}}_{\mathcal{D}/K}(z)\bigr) = v_L\bigl(\mathop{\mathrm{Tr}}_{L/K}(c_0)\bigr) = v_L\!\left(\sum_{i=0}^{r-1} \sigma^{-i}(c_0)\right) \ge v_L(c_0) \ge \lceil w(z) \rceil.
```

**Proof of (2):** For any $`m \in \mathbb{Z}`$, since $`\mathfrak{P}_{\mathcal{D}}^m = \pi^m \mathcal{O}_{\mathcal{D}}`$, associativity gives

```math
y \in (\mathfrak{P}_{\mathcal{D}}^m)^\# \iff \mathop{\mathrm{Trd}}_{\mathcal{D}/K}(y \pi^m \mathcal{O}_{\mathcal{D}}) \subseteq \mathcal{O}_K \iff y \pi^m \in \mathcal{O}_{\mathcal{D}}^\#.
```

Thus it suffices to prove $`\mathcal{O}_{\mathcal{D}}^\# = \mathfrak{P}_{\mathcal{D}}^{-(r-1)}`$, as multiplying on the right by $`\pi^{-m}`$ then yields $`(\mathfrak{P}_{\mathcal{D}}^m)^\# = \mathfrak{P}_{\mathcal{D}}^{-(r-1)} \pi^{-m} = \mathfrak{P}_{\mathcal{D}}^{-(r-1)-m}`$.

- *Inclusion $`\mathfrak{P}_{\mathcal{D}}^{-(r-1)} \subseteq \mathcal{O}_{\mathcal{D}}^\#`$:* If $`y \in \mathfrak{P}_{\mathcal{D}}^{-(r-1)}`$ and $`x \in \mathcal{O}_{\mathcal{D}}`$, then $`w(yx) = w(y) + w(x) \ge -(r-1)/r > -1`$, so $`\lceil w(yx) \rceil \ge 0`$, and Part (1) gives $`v_K(\mathop{\mathrm{Trd}}_{\mathcal{D}/K}(yx)) \ge 0`$, i.e., $`\mathop{\mathrm{Trd}}_{\mathcal{D}/K}(yx) \in \mathcal{O}_K`$.
- *Inclusion $`\mathcal{O}_{\mathcal{D}}^\# \subseteq \mathfrak{P}_{\mathcal{D}}^{-(r-1)}`$:* Suppose $`y = \sum_{j=0}^{r-1} b_j \pi^j \notin \mathfrak{P}_{\mathcal{D}}^{-(r-1)}`$. Since $`w(y) \in \frac{1}{r}\mathbb{Z}`$, we have $`w(y) \le -1`$, so there exists $`j \in \{0, \dots, r-1\}`$ with $`v_L(b_j) + j/r \le -1`$. Write $`n := v_L(b_j) \in \mathbb{Z}`$ and let $`\overline{\gamma} \in \mathbb{F}_{Q^r}^\times`$ be the residue of $`\varpi_K^{-n} b_j \in \mathcal{O}_L^\times`$. Because $`\mathbb{F}_{Q^r}/\mathbb{F}_Q`$ is a finite extension of finite fields, it is separable in every characteristic, so the trace $`\mathop{\mathrm{Tr}}_{\mathbb{F}_{Q^r}/\mathbb{F}_Q} : \mathbb{F}_{Q^r} \to \mathbb{F}_Q`$ is not identically zero. Choose $`\beta \in \mathcal{O}_L`$ whose residue $`\overline{\beta} \in \mathbb{F}_{Q^r}`$ satisfies $`\mathop{\mathrm{Tr}}_{\mathbb{F}_{Q^r}/\mathbb{F}_Q}(\overline{\gamma}\overline{\beta}) \neq 0`$; then $`\mathop{\mathrm{Tr}}_{L/K}(\varpi_K^{-n} b_j \beta) \in \mathcal{O}_K^\times`$, hence $`v_K(\mathop{\mathrm{Tr}}_{L/K}(b_j \beta)) = n`$.
  - If $`j = 0`$, then $`n \le -1`$. Setting $`x := \beta \in \mathcal{O}_{\mathcal{D}}`$ gives $`\mathop{\mathrm{Trd}}_{\mathcal{D}/K}(yx) = \mathop{\mathrm{Tr}}_{L/K}(b_0 \beta)`$, whose $`v_K`$-valuation is $`n \le -1`$, so $`\mathop{\mathrm{Trd}}_{\mathcal{D}/K}(yx) \notin \mathcal{O}_K`$.
  - If $`1 \le j \le r-1`$, then $`n \le -1 - j/r`$ with $`n \in \mathbb{Z}`$ forces $`n \le -2`$. Setting $`x := \sigma^{-j}(\beta) \pi^{r-j} \in \mathfrak{P}_{\mathcal{D}}^{r-j} \subset \mathcal{O}_{\mathcal{D}}`$, the $`\pi^0`$-term of $`yx`$ is $`b_j \pi^j \sigma^{-j}(\beta) \pi^{r-j} = b_j \beta \pi^r = \varpi_K b_j \beta`$, so $`v_K(\mathop{\mathrm{Trd}}_{\mathcal{D}/K}(yx)) = v_K(\varpi_K \mathop{\mathrm{Tr}}_{L/K}(b_j \beta)) = 1 + n \le -1`$, hence $`\mathop{\mathrm{Trd}}_{\mathcal{D}/K}(yx) \notin \mathcal{O}_K`$.

In either case $`y \notin \mathcal{O}_{\mathcal{D}}^\#`$, completing the proof. $`\square`$

---

### 3.2. Local Ultrametric Trace Duality for Norm-Orthogonal Bases

We now apply Lemma 1 at the infinite place $`\infty`$ ($`K = F_\infty`$, $`\mathcal{D} = D_\infty`$, $`v_K = \mathop{\mathrm{ord}}_\infty`$, $`\mathfrak{P}_{\mathcal{D}} = \mathfrak{P}_\infty`$).

**Lemma 2 (Local Ultrametric Trace Duality).**
*Let $`V`$ and $`V'`$ be $`r^2`$-dimensional $`F_\infty`$-vector spaces equipped with $`\mathbb{Q} \cup \{+\infty\}`$-valued functions $`w_V, w_{V'}`$ and an $`F_\infty`$-bilinear pairing $`B : V \times V' \to F_\infty`$. Assume there exist $`F_\infty`$-linear isomorphisms $`\iota : D_\infty \xrightarrow{\sim} V`$ and $`\iota' : D_\infty \xrightarrow{\sim} V'`$ satisfying*

```math
w_V(\iota(x)) = w(x), \qquad w_{V'}(\iota'(y)) = w(y), \qquad B(\iota(x), \iota'(y)) = \mathop{\mathrm{Trd}}_{D_\infty/F_\infty}(yx) \qquad (\forall x, y \in D_\infty).
```

*Let $`u_1, \dots, u_{r^2}`$ be a norm-orthogonal $`F_\infty`$-basis of $`V`$ with $`w_V(u_k) = -e_k/r`$ ($`e_k \in \mathbb{Z}`$), and let $`u_1^\#, \dots, u_{r^2}^\#`$ be the dual $`F_\infty`$-basis of $`V'`$ uniquely defined by $`B(u_i, u_j^\#) = \delta_{ij}`$. Then:*
1. *For every $`k \in \{1, \dots, r^2\}`$,*
   

```math
w_V(u_k) + w_{V'}(u_k^\#) = 0 \qquad\text{(i.e., } w_{V'}(u_k^\#) = e_k/r\text{)}.
```

2. *The dual basis $`u_1^\#, \dots, u_{r^2}^\#`$ is norm-orthogonal: for all $`d_1, \dots, d_{r^2} \in F_\infty`$,*
   

```math
w_{V'}\!\left(\sum_{k=1}^{r^2} d_k u_k^\#\right) = \min_{1 \le k \le r^2}\bigl(\mathop{\mathrm{ord}}_\infty(d_k) + w_{V'}(u_k^\#)\bigr).
```

*Proof.*
By Lemma 1(2), $`B`$ is nondegenerate, so the dual basis $`\{u_k^\#\}`$ exists uniquely. Write $`x_k := \iota^{-1}(u_k) \in D_\infty`$ and $`y_k := \iota'^{-1}(u_k^\#) \in D_\infty`$, so $`w(x_k) = -e_k/r`$, $`w(y_k) = w_{V'}(u_k^\#)`$, and $`\mathop{\mathrm{Trd}}_{D_\infty/F_\infty}(y_j x_i) = \delta_{ij}`$.

**Proof of (1):** Fix $`k \in \{1, \dots, r^2\}`$.
- *Upper bound $`w(y_k) \le e_k/r`$:* Applying Lemma 1(1) to $`y_k x_k \in D_\infty`$, whose reduced trace is $`1`$, we obtain
  

```math
0 = \mathop{\mathrm{ord}}_\infty(1) = \mathop{\mathrm{ord}}_\infty\bigl(\mathop{\mathrm{Trd}}_{D_\infty/F_\infty}(y_k x_k)\bigr) \ge \lceil w(y_k x_k) \rceil = \lceil w(y_k) + w(x_k) \rceil.
```

  Hence $`w(y_k) + w(x_k) \le 0`$, i.e., $`w(y_k) \le -w(x_k) = e_k/r`$.
- *Lower bound $`w(y_k) \ge e_k/r`$:* Set $`m := -e_k + 1 - r \in \mathbb{Z}`$, and let $`x \in \mathfrak{P}_\infty^m`$ be arbitrary (so $`w(x) \ge m/r`$). Expand $`x = \sum_{i=1}^{r^2} c_i x_i`$ with $`c_i \in F_\infty`$. By norm-orthogonality of $`\{x_i\}`$,
  

```math
\mathop{\mathrm{ord}}_\infty(c_k) - \frac{e_k}{r} = \mathop{\mathrm{ord}}_\infty(c_k) + w(x_k) \ge w(x) \ge \frac{-e_k + 1 - r}{r},
```

  so $`\mathop{\mathrm{ord}}_\infty(c_k) \ge \frac{1 - r}{r} = -1 + \frac{1}{r} > -1`$. Because $`\mathop{\mathrm{ord}}_\infty(c_k) \in \mathbb{Z}`$, this forces $`\mathop{\mathrm{ord}}_\infty(c_k) \ge 0`$, i.e., $`\mathop{\mathrm{Trd}}_{D_\infty/F_\infty}(y_k x) = c_k \in \mathcal{O}_\infty`$. Since $`x \in \mathfrak{P}_\infty^m`$ was arbitrary, Lemma 1(2) yields
  

```math
y_k \in (\mathfrak{P}_\infty^m)^\# = \mathfrak{P}_\infty^{-(r-1) - m} = \mathfrak{P}_\infty^{-(r-1) - (-e_k + 1 - r)} = \mathfrak{P}_\infty^{e_k},
```

  so $`w(y_k) \ge e_k/r`$.

Combining both bounds gives $`w_{V'}(u_k^\#) = w(y_k) = e_k/r = -w_V(u_k)`$.

**Proof of (2):** Let $`v = \sum_{k=1}^{r^2} d_k u_k^\# \in V'`$ with $`d_k \in F_\infty`$, and set $`y := \iota'^{-1}(v) = \sum_{k=1}^{r^2} d_k y_k`$. By the ultrametric inequality on $`D_\infty`$, $`w(y) \ge \min_k (\mathop{\mathrm{ord}}_\infty(d_k) + w(y_k))`$. For the reverse inequality, for every $`k \in \{1, \dots, r^2\}`$ we have $`\mathop{\mathrm{Trd}}_{D_\infty/F_\infty}(y x_k) = B(u_k, v) = d_k`$, so Lemma 1(1) and Part (1) give

```math
\mathop{\mathrm{ord}}_\infty(d_k) = \mathop{\mathrm{ord}}_\infty\bigl(\mathop{\mathrm{Trd}}_{D_\infty/F_\infty}(y x_k)\bigr) \ge \lceil w(y) + w(x_k) \rceil \ge w(y) + w(x_k) = w(y) - w(y_k).
```

Therefore $`w(y) \le \mathop{\mathrm{ord}}_\infty(d_k) + w(y_k)`$ for all $`k`$, and taking the minimum over $`k`$ yields equality. $`\square`$

---

### 3.3. Proof of Theorem A (Maximal Orders and Normal Ideals)

Let $`I \subset D`$ be a full $`A`$-lattice whose left order $`\mathcal{O}_L := \mathcal{O}_L(I)`$ is a maximal $`A`$-order in $`D`$, and let $`I^\# = \{y \in D : \mathop{\mathrm{Trd}}_{D/F}(yx) \in A \ \forall x \in I\}`$. Since $`A = \mathbb{F}_q[T]`$ is a PID and $`I`$ spans $`D`$ over $`F`$, $`I`$ is a free $`A`$-module of rank $`r^2`$. Choosing any $`A`$-basis $`\{b_k\}`$ of $`I`$, the dual $`F`$-basis $`\{b_k^\#\}`$ with $`\mathop{\mathrm{Trd}}_{D/F}(b_j^\# b_i) = \delta_{ij}`$ is an $`A`$-basis of $`I^\#`$, and for every finite prime $`\mathfrak{q}`$ of $`A`$ (with completion $`\widehat{A}_{\mathfrak{q}}`$, fraction field $`\widehat{F}_{\mathfrak{q}}`$, $`\widehat{D}_{\mathfrak{q}} = D \otimes_F \widehat{F}_{\mathfrak{q}}`$, and $`\widehat{I}_{\mathfrak{q}} = I \otimes_A \widehat{A}_{\mathfrak{q}}`$), $`\{b_k^\#\}`$ is also an $`\widehat{A}_{\mathfrak{q}}`$-basis of $`(\widehat{I}_{\mathfrak{q}})^\# = \{y \in \widehat{D}_{\mathfrak{q}} : \mathop{\mathrm{Trd}}(y \widehat{I}_{\mathfrak{q}}) \subseteq \widehat{A}_{\mathfrak{q}}\}`$. Thus completion commutes with trace duality: $`\widehat{(I^\#)}_{\mathfrak{q}} = (\widehat{I}_{\mathfrak{q}})^\#`$.

We determine $`(\widehat{I}_{\mathfrak{q}})^\#`$ and $`\mathop{\mathrm{Nr}}(\widehat{I}_{\mathfrak{q}}^\#)`$ locally at every finite prime $`\mathfrak{q}`$ of $`A`$:

- **Case 1: $`\mathfrak{q} \neq \mathfrak{p}`$.**
  Since $`D`$ is unramified at $`\mathfrak{q}`$, $`\widehat{D}_{\mathfrak{q}} \cong M_r(\widehat{F}_{\mathfrak{q}})`$. Every maximal $`\widehat{A}_{\mathfrak{q}}`$-order in $`M_r(\widehat{F}_{\mathfrak{q}})`$ is conjugate to $`M_r(\widehat{A}_{\mathfrak{q}})`$ (Reiner, *Maximal Orders*, Thm. 17.3), so we may choose an $`\widehat{F}_{\mathfrak{q}}`$-algebra isomorphism $`\widehat{D}_{\mathfrak{q}} \cong M_r(\widehat{F}_{\mathfrak{q}})`$ carrying $`\widehat{\mathcal{O}}_{L, \mathfrak{q}}`$ onto $`M_r(\widehat{A}_{\mathfrak{q}})`$.
  We claim that $`\widehat{I}_{\mathfrak{q}} = M_r(\widehat{A}_{\mathfrak{q}}) g_{\mathfrak{q}}`$ for some $`g_{\mathfrak{q}} \in \mathop{\mathrm{GL}}_r(\widehat{F}_{\mathfrak{q}})`$. Indeed, letting $`E_{ij}`$ denote the elementary matrices, $`L_1 := E_{11} \widehat{I}_{\mathfrak{q}}`$ is a full $`\widehat{A}_{\mathfrak{q}}`$-lattice in the first-row space $`E_{11} M_r(\widehat{F}_{\mathfrak{q}}) \cong \widehat{F}_{\mathfrak{q}}^r`$. Since $`\widehat{A}_{\mathfrak{q}}`$ is a DVR, $`L_1`$ is free of rank $`r`$, so its basis rows form an invertible matrix $`g_{\mathfrak{q}} \in \mathop{\mathrm{GL}}_r(\widehat{F}_{\mathfrak{q}})`$ with $`L_1 = (E_{11} M_r(\widehat{A}_{\mathfrak{q}})) g_{\mathfrak{q}}`$. Because $`E_{i1}, E_{1i} \in M_r(\widehat{A}_{\mathfrak{q}})`$ preserve $`\widehat{I}_{\mathfrak{q}}`$ on the left, every $`X \in \widehat{I}_{\mathfrak{q}}`$ satisfies $`X = \sum_{i=1}^r E_{i1}(E_{1i} X) = \sum_{i=1}^r E_{i1}(E_{11} E_{1i} X) \in \sum_{i=1}^r E_{i1} L_1 \subseteq \widehat{I}_{\mathfrak{q}}`$, hence $`\widehat{I}_{\mathfrak{q}} = \sum_{i=1}^r E_{i1} (E_{11} M_r(\widehat{A}_{\mathfrak{q}})) g_{\mathfrak{q}} = M_r(\widehat{A}_{\mathfrak{q}}) g_{\mathfrak{q}}`$.
  From this description we read off immediately:
  1. $`\widehat{\mathcal{O}}_{R, \mathfrak{q}} = g_{\mathfrak{q}}^{-1} M_r(\widehat{A}_{\mathfrak{q}}) g_{\mathfrak{q}}`$ (a maximal $`\widehat{A}_{\mathfrak{q}}`$-order).
  2. $`\mathop{\mathrm{Nr}}(\widehat{I}_{\mathfrak{q}}) = \det(g_{\mathfrak{q}}) \widehat{A}_{\mathfrak{q}}`$ (since $`\mathop{\mathrm{Nr}}`$ becomes $`\det`$, and $`\det(M_r(\widehat{A}_{\mathfrak{q}})) = \widehat{A}_{\mathfrak{q}}`$).
  3. Since $`M_r(\widehat{A}_{\mathfrak{q}})`$ is self-dual under the matrix trace $`\mathop{\mathrm{tr}}(YX)`$ in every characteristic ($`\mathop{\mathrm{tr}}(Y E_{ji}) = Y_{ij}`$),
     

```math
(\widehat{I}_{\mathfrak{q}})^\# = \bigl\{Y \in M_r(\widehat{F}_{\mathfrak{q}}) : \mathop{\mathrm{tr}}(Y M_r(\widehat{A}_{\mathfrak{q}}) g_{\mathfrak{q}}) \subseteq \widehat{A}_{\mathfrak{q}}\bigr\} = \bigl\{Y : g_{\mathfrak{q}} Y \in M_r(\widehat{A}_{\mathfrak{q}})\bigr\} = g_{\mathfrak{q}}^{-1} M_r(\widehat{A}_{\mathfrak{q}}).
```

  4. The left order of $`(\widehat{I}_{\mathfrak{q}})^\#`$ is $`g_{\mathfrak{q}}^{-1} M_r(\widehat{A}_{\mathfrak{q}}) g_{\mathfrak{q}} = \widehat{\mathcal{O}}_{R, \mathfrak{q}}`$, and $`\mathop{\mathrm{Nr}}((\widehat{I}_{\mathfrak{q}})^\#) = \det(g_{\mathfrak{q}})^{-1} \widehat{A}_{\mathfrak{q}} = \mathop{\mathrm{Nr}}(\widehat{I}_{\mathfrak{q}})^{-1}`$.

- **Case 2: $`\mathfrak{q} = \mathfrak{p}`$.**
  Because $`D`$ is a central division algebra of degree $`r`$ over $`F`$ ramified only at $`\{\mathfrak{p}, \infty\}`$, the Albert–Brauer–Hasse–Noether theorem gives $`\mathop{\mathrm{lcm}}(\mathop{\mathrm{ord}}\mathop{\mathrm{inv}}_{\mathfrak{p}}(D), \mathop{\mathrm{ord}}\mathop{\mathrm{inv}}_\infty(D)) = r`$, while Hasse reciprocity $`\mathop{\mathrm{inv}}_{\mathfrak{p}}(D) + \mathop{\mathrm{inv}}_\infty(D) \equiv 0 \pmod{\mathbb{Z}}`$ forces $`\mathop{\mathrm{inv}}_{\mathfrak{p}}(D) \equiv -\mathop{\mathrm{inv}}_\infty(D) \pmod{\mathbb{Z}}`$ to have exact denominator $`r`$. Hence $`\widehat{D}_{\mathfrak{p}}`$ is a central division algebra of degree $`r`$ over $`\widehat{F}_{\mathfrak{p}}`$, with unique maximal $`\widehat{A}_{\mathfrak{p}}`$-order $`\mathcal{O}_{\widehat{D}_{\mathfrak{p}}}`$ and maximal two-sided ideal $`\mathfrak{P}_{\mathfrak{p}} = \Pi \mathcal{O}_{\widehat{D}_{\mathfrak{p}}}`$. Thus $`\widehat{\mathcal{O}}_{L, \mathfrak{p}} = \mathcal{O}_{\widehat{D}_{\mathfrak{p}}}`$. Let $`m := \min \{r w_{\mathfrak{p}}(x) : x \in \widehat{I}_{\mathfrak{p}} \setminus \{0\}\} \in \mathbb{Z}`$, achieved by some $`x_0 \in \widehat{I}_{\mathfrak{p}}`$. Then $`\widehat{I}_{\mathfrak{p}} \subseteq \mathfrak{P}_{\mathfrak{p}}^m`$, and since $`x_0 \Pi^{-m} \in \mathcal{O}_{\widehat{D}_{\mathfrak{p}}}^\times`$ we have $`\mathfrak{P}_{\mathfrak{p}}^m = \mathcal{O}_{\widehat{D}_{\mathfrak{p}}} x_0 \subseteq \widehat{I}_{\mathfrak{p}}`$, so $`\widehat{I}_{\mathfrak{p}} = \mathfrak{P}_{\mathfrak{p}}^m`$.
  By Lemma 1(2) applied to $`K = \widehat{F}_{\mathfrak{p}}`$ and $`\mathcal{D} = \widehat{D}_{\mathfrak{p}}`$:
  1. $`\widehat{\mathcal{O}}_{R, \mathfrak{p}} = \mathcal{O}_{\widehat{D}_{\mathfrak{p}}}`$ (maximal).
  2. $`\mathop{\mathrm{Nr}}(\widehat{I}_{\mathfrak{p}}) = \mathop{\mathrm{Nr}}(\Pi)^m \widehat{A}_{\mathfrak{p}} = \mathfrak{p}^m \widehat{A}_{\mathfrak{p}}`$ (since $`\mathop{\mathrm{Nr}}(\Pi) = (-1)^{r-1}\mathfrak{p}`$ in the cyclic presentation).
  3. $`(\widehat{I}_{\mathfrak{p}})^\# = (\mathfrak{P}_{\mathfrak{p}}^m)^\# = \mathfrak{P}_{\mathfrak{p}}^{-(r-1)-m}`$, whose left order is $`\mathcal{O}_{\widehat{D}_{\mathfrak{p}}} = \widehat{\mathcal{O}}_{R, \mathfrak{p}}`$.
  4. $`\mathop{\mathrm{Nr}}((\widehat{I}_{\mathfrak{p}})^\#) = \mathfrak{p}^{-(r-1)-m} \widehat{A}_{\mathfrak{p}} = \mathfrak{p}^{-(r-1)} \mathop{\mathrm{Nr}}(\widehat{I}_{\mathfrak{p}})^{-1}`$.

**Proof of (1):** By the local-to-global principle for $`A`$-lattices, the left order $`\mathcal{O}_L(I^\#)`$ agrees locally at every finite prime $`\mathfrak{q}`$ with $`\mathcal{O}_R(I)`$, which is locally maximal everywhere, hence $`\mathcal{O}_L(I^\#) = \mathcal{O}_R(I)`$ is a maximal $`A`$-order in $`D`$. Moreover, for any full $`A`$-lattice $`J \subset D`$ and any prime $`\mathfrak{q}`$, we have $`\mathop{\mathrm{Nr}}(J) \otimes_A \widehat{A}_{\mathfrak{q}} = \mathop{\mathrm{Nr}}(\widehat{J}_{\mathfrak{q}})`$: the inclusion $`\subseteq`$ is immediate, and conversely $`J`$ is $`\mathfrak{q}`$-adically dense in $`\widehat{J}_{\mathfrak{q}}`$, so by continuity of $`\mathop{\mathrm{Nr}}`$ there exists $`x \in J`$ whose reduced norm has the same $`\mathfrak{q}`$-adic valuation as a generator of $`\mathop{\mathrm{Nr}}(\widehat{J}_{\mathfrak{q}})`$. Comparing completions at all finite primes $`\mathfrak{q}`$ therefore gives the global fractional ideal identity

```math
\mathop{\mathrm{Nr}}(I^\#) = \mathfrak{p}^{-(r-1)} \mathop{\mathrm{Nr}}(I)^{-1}.
```

**Proof of (2) and (3):** Let $`u_1, \dots, u_{r^2}`$ be an SMB of $`I`$ with normalized $`\tau`$-degrees $`e_1(I) \le \dots \le e_{r^2}(I)`$, where $`e_k(I) = \deg_T(\mathop{\mathrm{Nr}}(u_k)) - \deg_T(\mathfrak{n}(I)) = -r w(u_k) - \deg_T(\mathfrak{n}(I))`$, and let $`u_1^\#, \dots, u_{r^2}^\#`$ be the dual $`A`$-basis of $`I^\#`$. Note that rescaling $`\|\cdot\|_D`$ by the constant $`|\mathfrak{n}(I)|_\infty^{-1/r}`$ does not affect norm-orthogonality, so $`\{u_k\}`$ is a norm-orthogonal $`F_\infty`$-basis of $`D_\infty`$. Applying Lemma 2 with $`V = V' = D_\infty`$, $`\iota = \iota' = \mathop{\mathrm{id}}`$, and $`B(x, y) = \mathop{\mathrm{Trd}}_{D_\infty/F_\infty}(yx)`$ yields:
- $`\{u_1^\#, \dots, u_{r^2}^\#\}`$ is a norm-orthogonal $`A`$-basis of $`I^\#`$, hence an SMB of $`I^\#`$;
- for every $`k \in \{1, \dots, r^2\}`$, $`w(u_k) + w(u_k^\#) = 0`$, i.e., $`\deg_T(\mathop{\mathrm{Nr}}(u_k)) + \deg_T(\mathop{\mathrm{Nr}}(u_k^\#)) = 0`$.

By Part (1), $`\mathop{\mathrm{Nr}}(I^\#) = \mathfrak{n}(I^\#) A`$ with $`\mathfrak{n}(I^\#) = \mathfrak{p}^{-(r-1)} \mathfrak{n}(I)^{-1}`$, so $`\deg_T(\mathfrak{n}(I)) + \deg_T(\mathfrak{n}(I^\#)) = -(r-1)d`$. Therefore, for every $`k \in \{1, \dots, r^2\}`$,

```math
\deg_{\tau, I^\#}(u_k^\#) = \deg_T(\mathop{\mathrm{Nr}}(u_k^\#)) - \deg_T(\mathfrak{n}(I^\#)) = -\deg_T(\mathop{\mathrm{Nr}}(u_k)) + (r-1)d + \deg_T(\mathfrak{n}(I)) = (r-1)d - e_k(I).
```

Since $`e_1(I) \le \dots \le e_{r^2}(I)`$, the values $`\deg_{\tau, I^\#}(u_k^\#)`$ are ordered in reverse:

```math
e_1(I^\#) = \deg_{\tau, I^\#}(u_{r^2}^\#) \le \dots \le e_{r^2}(I^\#) = \deg_{\tau, I^\#}(u_1^\#),
```

giving $`e_k(I) + e_{r^2 + 1 - k}(I^\#) = (r-1)d`$ for all $`1 \le k \le r^2`$. For every nonzero $`y \in I^\#`$, $`\mathop{\mathrm{Nr}}(y) \in \mathop{\mathrm{Nr}}(I^\#) = \mathfrak{n}(I^\#) A`$, so $`\mathop{\mathrm{Nr}}(y)/\mathfrak{n}(I^\#) \in A \setminus \{0\}`$ has degree $`\ge 0`$; hence $`e_1(I^\#) \ge 0`$, and $`e_{\max}(I) = (r-1)d - e_1(I^\#) \le (r-1)d`$.

**Proof of (4):** Let $`I = \Lambda`$ be a maximal $`A`$-order in $`D`$. Then every $`x \in \Lambda`$ is integral over $`A`$ and $`1 \in \Lambda`$, so $`\mathop{\mathrm{Nr}}(\Lambda) = A`$ ($`\mathfrak{n}(\Lambda) = 1`$) and $`\deg_{\tau, \Lambda}(x) = \deg_T(\mathop{\mathrm{Nr}}(x)) = \deg_\tau(x)`$. Let $`\mathfrak{P}_\Lambda \triangleleft \Lambda`$ be the unique maximal two-sided ideal of $`\Lambda`$ lying over $`\mathfrak{p}`$ (locally $`\widehat{\mathfrak{P}}_{\Lambda, \mathfrak{q}} = \widehat{\Lambda}_{\mathfrak{q}}`$ for $`\mathfrak{q} \neq \mathfrak{p}`$ and $`\widehat{\mathfrak{P}}_{\Lambda, \mathfrak{p}} = \mathfrak{P}_{\mathfrak{p}}`$). Comparing completions at all finite primes shows $`\mathfrak{P}_\Lambda^r = \mathfrak{p}\Lambda`$ and $`\Lambda^\# = \mathfrak{P}_\Lambda^{-(r-1)} = \mathfrak{p}^{-1} \mathfrak{P}_\Lambda`$.

Hence $`e_{\max}(\Lambda) = (r-1)d \iff e_1(\Lambda^\#) = 0 \iff`$ there exists $`y \in \Lambda^\# \setminus \{0\}`$ with $`\deg_T(\mathop{\mathrm{Nr}}(y)) = -(r-1)d`$. Setting $`z := \mathfrak{p} y \in \mathfrak{P}_\Lambda \setminus \{0\}`$, we have $`\mathop{\mathrm{Nr}}(z) = \mathfrak{p}^r \mathop{\mathrm{Nr}}(y) \in \mathop{\mathrm{Nr}}(\mathfrak{P}_\Lambda) = \mathfrak{p}A`$, and $`\deg_T(\mathop{\mathrm{Nr}}(y)) = -(r-1)d \iff \deg_T(\mathop{\mathrm{Nr}}(z)) = d \iff \mathop{\mathrm{Nr}}(z) \in \mathfrak{p}\mathbb{F}_q^\times`$. Checking locally at every finite prime $`\mathfrak{q}`$: for $`\mathfrak{q} \neq \mathfrak{p}`$, $`\widehat{\Lambda}_{\mathfrak{q}} z = \widehat{\Lambda}_{\mathfrak{q}} \iff v_{\mathfrak{q}}(\mathop{\mathrm{Nr}}(z)) = 0`$; for $`\mathfrak{q} = \mathfrak{p}`$, $`\mathcal{O}_{\widehat{D}_{\mathfrak{p}}} z = \mathfrak{P}_{\mathfrak{p}} \iff w_{\mathfrak{p}}(z) = 1/r \iff v_{\mathfrak{p}}(\mathop{\mathrm{Nr}}(z)) = 1`$. Therefore $`\mathop{\mathrm{Nr}}(z) \in \mathfrak{p}\mathbb{F}_q^\times \iff \Lambda z = \mathfrak{P}_\Lambda`$, so $`e_{\max}(\Lambda) = (r-1)d`$ if and only if $`\mathfrak{P}_\Lambda`$ is principal. $`\square`$

---

### 3.4. Local Structure of $`\mathop{\mathrm{Hom}}(\phi, \psi)`$ and Proof of Theorem B

We now give a direct, self-contained proof of Theorem B valid in all ranks $`r \ge 2`$ without appealing to rank-2 ideal-class formulas.

Let $`\phi, \psi`$ be supersingular Drinfeld modules of rank $`r \ge 2`$ in $`A`$-characteristic $`\mathfrak{p}`$ over $`\overline{\mathbb{F}}_{\mathfrak{p}}`$. Replacing $`\phi`$ and $`\psi`$ by isomorphic Drinfeld modules scales $`\mathop{\mathrm{Hom}}(\phi, \psi)`$ by units in $`\overline{\mathbb{F}}_{\mathfrak{p}}^\times`$, preserving $`\deg_\tau`$, the SMB multiset $`\{e_k\}`$, and the isomorphism class of $`\phi^{(q^{-d})}`$ and $`\psi^{(q^d)}`$. By Lemma 2.2 (`lemEndomSS`) of Micheli–Papikian, we may therefore assume without loss of generality that $`\phi`$ and $`\psi`$ are defined over $`\mathbb{F}_{\mathfrak{p}^r} = \mathbb{F}_{q^{rd}}`$ with monic leading coefficients $`g_r(\phi) = g_r(\psi) = 1`$ and

```math
\phi_{\mathfrak{p}} = \tau^{rd}, \qquad \psi_{\mathfrak{p}} = \tau^{rd}.
```

For any $`u = \sum u_j \tau^j \in \mathop{\mathrm{Hom}}(\phi, \psi)`$, the commutation relation $`u \phi_{\mathfrak{p}} = \psi_{\mathfrak{p}} u`$ reads $`u \tau^{rd} = \tau^{rd} u`$, hence $`u_j^{q^{rd}} = u_j`$ for all $`j`$, so every morphism in $`\mathop{\mathrm{Hom}}(\phi, \psi)`$ (and in $`\mathop{\mathrm{Hom}}(\psi, \phi)`$) is already defined over $`\mathbb{F}_{\mathfrak{p}^r}`$. Furthermore, because $`t = \gamma(T) \in \mathbb{F}_{\mathfrak{p}}`$ satisfies $`t^{q^d} = t`$, for every integer $`m`$ the Frobenius twist $`\phi^{(q^{md})}`$ (obtained by raising all coefficients of $`\phi_T`$ to the $`q^{md}`$-th power) is again a supersingular rank-$`r`$ Drinfeld module over $`\mathbb{F}_{\mathfrak{p}^r}`$ with $`(\phi^{(q^{md})})_{\mathfrak{p}} = \tau^{rd}`$ and $`\phi^{(q^{rd})} = \phi`$.

Set $`\mathcal{O}_\phi := \mathop{\mathrm{End}}(\phi)`$, $`D := \mathcal{O}_\phi \otimes_A F`$, $`\Lambda := \mathop{\mathrm{Hom}}(\phi, \psi)`$, $`\Lambda' := \mathop{\mathrm{Hom}}(\psi, \phi)`$, $`M := \Lambda \otimes_A F`$, and $`M' := \Lambda' \otimes_A F`$. Composition defines an $`F`$-bilinear pairing

```math
B : M \times M' \longrightarrow F, \qquad B(u, v) := \mathop{\mathrm{Trd}}_{D/F}(v \circ u).
```

Let $`\Lambda^\# := \{v \in M' : B(u, v) \in A \text{ for all } u \in \Lambda\}`$ be the $`A`$-dual lattice of $`\Lambda`$.

**Lemma 3 (Identification of $`\Lambda^\#`$ for $`\Lambda = \mathop{\mathrm{Hom}}(\phi, \psi)`$).**
*With $`\phi, \psi`$ normalized as above so that $`\phi_{\mathfrak{p}} = \psi_{\mathfrak{p}} = \tau^{rd}`$ (identifying $`\mathfrak{p}^{-1} \cdot \tau^d = \tau^{-(r-1)d}`$ inside $`\mathbb{F}_{\mathfrak{p}^r}\{\tau\}[\tau^{-1}]`$ via $`\mathfrak{p} \cdot v = \tau^{rd} \circ v = v \circ \tau^{rd}`$), we have*

```math
\Lambda^\# = \mathfrak{p}^{-1} \cdot \bigl(\tau^d \circ \mathop{\mathrm{Hom}}(\psi, \phi^{(q^{-d})})\bigr) = \tau^{-(r-1)d} \circ \mathop{\mathrm{Hom}}\bigl(\psi, \phi^{(q^{-d})}\bigr) = \mathop{\mathrm{Hom}}\bigl(\psi^{(q^d)}, \phi\bigr) \circ \tau^{-(r-1)d}.
```

*Proof.*
First observe that for any supersingular rank-$`r`$ Drinfeld modules $`\psi', \phi'`$ normalized as above, the $`\mathbb{F}_q`$-linear constant-term map

```math
\mathop{\mathrm{ev}}_0 : \mathop{\mathrm{Hom}}(\psi', \phi') \longrightarrow \mathbb{F}_{\mathfrak{p}^r}, \qquad \sum_{j \ge 0} v_j \tau^j \longmapsto v_0
```

has kernel $`\{v \in \mathop{\mathrm{Hom}}(\psi', \phi') : \mathop{\mathrm{Ht}}(v) > 0\}`$. Because $`d = \deg(\mathfrak{p})`$ divides $`\mathop{\mathrm{Ht}}(v)`$ for every nonzero morphism $`v`$ (Papikian [Prop. 3.3.4], cited in Section 2.1 of Micheli–Papikian), $`\mathop{\mathrm{Ht}}(v) > 0 \iff \mathop{\mathrm{Ht}}(v) \ge d`$. In $`\mathbb{F}_{\mathfrak{p}^r}\{\tau\}`$, an element $`v = \sum_{j \ge d} v_j \tau^j`$ with $`\mathop{\mathrm{Ht}}(v) \ge d`$ factors uniquely both on the right as $`v = w' \circ \tau^d`$ (with $`w' \in \mathop{\mathrm{Hom}}(\psi'^{(q^d)}, \phi')`$, since $`\tau^d \psi'_T = \psi'^{(q^d)}_T \tau^d`$) and on the left as $`v = \tau^d \circ w`$ (with $`w = \sum_{j \ge d} v_j^{q^{-d}} \tau^{j-d} \in \mathop{\mathrm{Hom}}(\psi', \phi'^{(q^{-d})})`$, since $`\phi'_T \tau^d = \tau^d \phi'^{(q^{-d})}_T`$). Thus

```math
\ker(\mathop{\mathrm{ev}}_0) = \mathop{\mathrm{Hom}}(\psi'^{(q^d)}, \phi') \circ \tau^d = \tau^d \circ \mathop{\mathrm{Hom}}(\psi', \phi'^{(q^{-d})}),
```

and $`\mathop{\mathrm{ev}}_0`$ induces an injection $`\mathop{\mathrm{Hom}}(\psi', \phi') / (\mathop{\mathrm{Hom}}(\psi'^{(q^d)}, \phi') \circ \tau^d) \hookrightarrow \mathbb{F}_{\mathfrak{p}^r}`$, so the index satisfies

```math
\bigl[\mathop{\mathrm{Hom}}(\psi', \phi') : \mathop{\mathrm{Hom}}(\psi'^{(q^d)}, \phi') \circ \tau^d\bigr] \le \#\mathbb{F}_{\mathfrak{p}^r} = q^{rd}.
```

Composing these $`r`$ inclusions for $`\psi' = \psi, \psi^{(q^d)}, \dots, \psi^{(q^{(r-1)d})}`$ with fixed $`\phi' = \phi`$ gives the chain

```math
\mathop{\mathrm{Hom}}(\psi, \phi) \supseteq \mathop{\mathrm{Hom}}(\psi^{(q^d)}, \phi) \circ \tau^d \supseteq \cdots \supseteq \mathop{\mathrm{Hom}}(\psi^{(q^{rd})}, \phi) \circ \tau^{rd} = \mathop{\mathrm{Hom}}(\psi, \phi) \circ \psi_{\mathfrak{p}} = \mathfrak{p} \cdot \mathop{\mathrm{Hom}}(\psi, \phi).
```

Since $`\mathop{\mathrm{Hom}}(\psi, \phi)`$ is a free $`A`$-module of rank $`r^2`$, the total index is $`[\mathop{\mathrm{Hom}}(\psi, \phi) : \mathfrak{p} \mathop{\mathrm{Hom}}(\psi, \phi)] = (\#(A/\mathfrak{p}))^{r^2} = q^{r^2 d}`$, which equals the product of the $`r`$ upper bounds $`q^{rd}`$. Consequently, every step has exact index $`q^{rd}`$ and $`\mathop{\mathrm{ev}}_0`$ is surjective for every pair $`(\psi', \phi')`$. In particular:
- there exist separable isogenies $`f_0 \in \mathop{\mathrm{Hom}}(\phi, \psi)`$ and $`g_0 \in \mathop{\mathrm{Hom}}(\psi, \phi)`$ with $`\mathop{\mathrm{Ht}}(f_0) = \mathop{\mathrm{Ht}}(g_0) = 0`$;
- setting $`N := \tau^d \circ \mathop{\mathrm{Hom}}(\psi, \phi^{(q^{-d})}) = \mathop{\mathrm{Hom}}(\psi^{(q^d)}, \phi) \circ \tau^d \subset \Lambda'`$, we have $`[\Lambda' : N] = q^{rd}`$.

Set $`L := \mathfrak{p}^{-1} \cdot N = \tau^{-(r-1)d} \circ \mathop{\mathrm{Hom}}(\psi, \phi^{(q^{-d})}) \subset M'`$ (using $`\mathfrak{p} \cdot v = \phi_{\mathfrak{p}} \circ v = \tau^{rd} \circ v`$). Both $`\Lambda^\#`$ and $`L`$ are full $`A`$-lattices in $`M'`$, so to prove $`\Lambda^\# = L`$ it suffices to verify $`\widehat{(\Lambda^\#)}_{\mathfrak{q}} = \widehat{L}_{\mathfrak{q}}`$ at every finite prime $`\mathfrak{q}`$ of $`A`$.

- **Case 1: $`\mathfrak{q} \neq \mathfrak{p}`$.**
  For every $`n \ge 1`$, $`\phi[\mathfrak{q}^n] \cong (A/\mathfrak{q}^n)^r`$ and $`\psi[\mathfrak{q}^n] \cong (A/\mathfrak{q}^n)^r`$ (Papikian [Cor. 3.5.3]). The $`A`$-linear action map $`\rho_{\mathfrak{q}^n} : \Lambda \to \mathop{\mathrm{Hom}}_{A/\mathfrak{q}^n}(\phi[\mathfrak{q}^n], \psi[\mathfrak{q}^n])`$ has kernel $`\mathfrak{q}^n \Lambda`$: indeed, since $`\mathfrak{p} \nmid \mathfrak{q}^n`$, the $`\mathbb{F}_q`$-linear polynomial $`\phi_{\mathfrak{q}^n}(x)`$ is separable with root set $`\phi[\mathfrak{q}^n]`$ of size $`q^{rn\deg(\mathfrak{q})}`$, so by right Euclidean division in $`\overline{\mathbb{F}}_{\mathfrak{p}}\{\tau\}`$, an element $`u \in \Lambda`$ vanishes on $`\phi[\mathfrak{q}^n]`$ if and only if $`u = w \circ \phi_{\mathfrak{q}^n}`$ for some $`w \in \overline{\mathbb{F}}_{\mathfrak{p}}\{\tau\}`$ (which satisfies $`w \phi_T = \psi_T w`$ by right-cancelling $`\phi_{\mathfrak{q}^n}`$ in $`w \phi_T \phi_{\mathfrak{q}^n} = w \phi_{\mathfrak{q}^n} \phi_T = u \phi_T = \psi_T u = \psi_T w \phi_{\mathfrak{q}^n}`$, hence lies in $`\Lambda`$). Because $`\Lambda/\mathfrak{q}^n \Lambda`$ and $`\mathop{\mathrm{Hom}}_{A/\mathfrak{q}^n}(\phi[\mathfrak{q}^n], \psi[\mathfrak{q}^n])`$ have the same finite cardinality $`q^{r^2 n \deg(\mathfrak{q})}`$, $`\rho_{\mathfrak{q}^n}`$ induces an isomorphism $`\Lambda/\mathfrak{q}^n\Lambda \xrightarrow{\sim} \mathop{\mathrm{Hom}}_{A/\mathfrak{q}^n}(\phi[\mathfrak{q}^n], \psi[\mathfrak{q}^n])`$. Passing to the inverse limit over $`n`$ yields
  

```math
\widehat{\Lambda}_{\mathfrak{q}} \xrightarrow{\;\sim\;} \mathop{\mathrm{Hom}}_{\widehat{A}_{\mathfrak{q}}}\bigl(T_{\mathfrak{q}}(\phi), T_{\mathfrak{q}}(\psi)\bigr),
```

  and identically $`\widehat{\Lambda}'_{\mathfrak{q}} \xrightarrow{\sim} \mathop{\mathrm{Hom}}_{\widehat{A}_{\mathfrak{q}}}(T_{\mathfrak{q}}(\psi), T_{\mathfrak{q}}(\phi))`$ and $`\widehat{\mathcal{O}}_{\phi, \mathfrak{q}} \xrightarrow{\sim} \mathop{\mathrm{End}}_{\widehat{A}_{\mathfrak{q}}}(T_{\mathfrak{q}}(\phi))`$, compatibly with composition. Under any $`\widehat{A}_{\mathfrak{q}}`$-bases of $`T_{\mathfrak{q}}(\phi) \cong \widehat{A}_{\mathfrak{q}}^r`$ and $`T_{\mathfrak{q}}(\psi) \cong \widehat{A}_{\mathfrak{q}}^r`$, $`\widehat{\Lambda}_{\mathfrak{q}}`$ and $`\widehat{\Lambda}'_{\mathfrak{q}}`$ both identify with $`M_r(\widehat{A}_{\mathfrak{q}})`$, and since the induced $`\widehat{F}_{\mathfrak{q}}`$-algebra isomorphism $`D \otimes_F \widehat{F}_{\mathfrak{q}} \xrightarrow{\sim} M_r(\widehat{F}_{\mathfrak{q}})`$ preserves reduced trace, $`B(u, v) = \mathop{\mathrm{Trd}}(v \circ u)`$ becomes the matrix trace $`\mathop{\mathrm{tr}}(YX)`$. Since $`M_r(\widehat{A}_{\mathfrak{q}})`$ is self-dual under matrix trace in every characteristic, $`(\widehat{\Lambda}_{\mathfrak{q}})^\# = \widehat{\Lambda}'_{\mathfrak{q}}`$. On the other hand, from the chain above we have $`\mathfrak{p}\Lambda' \subseteq N \subseteq \Lambda'`$, so the finite $`A`$-module $`\Lambda'/N`$ is annihilated by $`\mathfrak{p}`$. Since $`\mathfrak{p} \in \widehat{A}_{\mathfrak{q}}^\times`$ for $`\mathfrak{q} \neq \mathfrak{p}`$, tensoring with the flat $`A`$-module $`\widehat{A}_{\mathfrak{q}}`$ gives $`(\Lambda'/N) \otimes_A \widehat{A}_{\mathfrak{q}} = 0`$, hence $`\widehat{N}_{\mathfrak{q}} = \widehat{\Lambda}'_{\mathfrak{q}}`$ and $`\widehat{L}_{\mathfrak{q}} = \mathfrak{p}^{-1}\widehat{N}_{\mathfrak{q}} = \widehat{\Lambda}'_{\mathfrak{q}} = (\widehat{\Lambda}_{\mathfrak{q}})^\#`$.

- **Case 2: $`\mathfrak{q} = \mathfrak{p}`$.**
  Take separable isogenies $`f_0 \in \Lambda`$ and $`g_0 \in \Lambda'`$ constructed above. Then $`h := g_0 \circ f_0 \in \mathcal{O}_\phi`$ has $`\mathop{\mathrm{Ht}}(h) = \mathop{\mathrm{Ht}}(g_0) + \mathop{\mathrm{Ht}}(f_0) = 0`$. Since $`\phi`$ is supersingular, $`\phi[\mathfrak{p}] = 0`$, so $`\mathfrak{p} \nmid \chi(\ker h)`$ and hence $`\mathfrak{p} \nmid \mathfrak{N}(h)`$ where $`(\mathfrak{N}(h)) = (\mathop{\mathrm{Nr}}(h))`$ (by Gekeler [Lem. 3.10]). Thus $`\mathop{\mathrm{Nr}}(h) \in \widehat{A}_{\mathfrak{p}}^\times`$, which means $`h \in \mathcal{O}_{\widehat{D}_{\mathfrak{p}}}^\times`$ is a unit in the unique maximal order $`\mathcal{O}_{\widehat{D}_{\mathfrak{p}}} = \widehat{\mathcal{O}}_{\phi, \mathfrak{p}}`$ of $`\widehat{D}_{\mathfrak{p}}`$.
  Using $`f_0`$ (which has two-sided inverse $`f_0^{-1} := h^{-1} \circ g_0 \in M'`$, since $`h \neq 0`$ is invertible in the division algebra $`D`$, $`(h^{-1}\circ g_0)\circ f_0 = 1_\phi`$, and $`(f_0 \circ h^{-1} \circ g_0) \circ f_0 = f_0 \implies f_0 \circ (h^{-1}\circ g_0) = 1_\psi`$):
  - For every $`u \in \Lambda`$, $`f_0^{-1} \circ u = h^{-1} \circ (g_0 \circ u) \in \mathcal{O}_{\widehat{D}_{\mathfrak{p}}}`$, and conversely $`f_0 \circ \mathcal{O}_\phi \subseteq \Lambda`$, so $`f_0^{-1} \circ \widehat{\Lambda}_{\mathfrak{p}} = \mathcal{O}_{\widehat{D}_{\mathfrak{p}}}`$.
  - For every $`v \in \Lambda'`$, $`v \circ f_0 \in \mathcal{O}_\phi \subseteq \mathcal{O}_{\widehat{D}_{\mathfrak{p}}}`$, and conversely $`\mathcal{O}_{\widehat{D}_{\mathfrak{p}}} = \mathcal{O}_{\widehat{D}_{\mathfrak{p}}} h = (\mathcal{O}_{\widehat{D}_{\mathfrak{p}}} g_0) \circ f_0 \subseteq \widehat{\Lambda}'_{\mathfrak{p}} \circ f_0`$, so $`\widehat{\Lambda}'_{\mathfrak{p}} \circ f_0 = \mathcal{O}_{\widehat{D}_{\mathfrak{p}}}`$.
  Writing $`u = f_0 \circ x`$ ($`x \in \mathcal{O}_{\widehat{D}_{\mathfrak{p}}}`$) and $`v = y \circ f_0^{-1}`$ ($`y \in \widehat{D}_{\mathfrak{p}}`$), we have $`B(u, v) = \mathop{\mathrm{Trd}}(y x)`$. By Lemma 1(2),
  

```math
v \in (\widehat{\Lambda}_{\mathfrak{p}})^\# \iff y \in \mathcal{O}_{\widehat{D}_{\mathfrak{p}}}^\# = \mathfrak{P}_{\mathfrak{p}}^{-(r-1)} = \mathfrak{p}^{-1} \mathfrak{P}_{\mathfrak{p}},
```

  i.e., $`(\widehat{\Lambda}_{\mathfrak{p}})^\# \circ f_0 = \mathfrak{p}^{-1} \mathfrak{P}_{\mathfrak{p}}`$.
  Finally, compare with $`\widehat{N}_{\mathfrak{p}} \circ f_0`$: every $`v \in N`$ has $`\mathop{\mathrm{Ht}}(v) \ge d`$, so $`\mathop{\mathrm{Ht}}(v \circ f_0) = \mathop{\mathrm{Ht}}(v) \ge d`$, hence $`\mathfrak{p} \mid \mathfrak{N}(v \circ f_0)`$ where $`(\mathfrak{N}(v \circ f_0)) = (\mathop{\mathrm{Nr}}(v \circ f_0))`$ and therefore $`v \circ f_0 \in \mathfrak{P}_{\mathfrak{p}}`$. Thus $`\widehat{N}_{\mathfrak{p}} \circ f_0 \subseteq \mathfrak{P}_{\mathfrak{p}} \subseteq \mathcal{O}_{\widehat{D}_{\mathfrak{p}}} = \widehat{\Lambda}'_{\mathfrak{p}} \circ f_0`$. Since $`\mathfrak{p}\Lambda' \subseteq N \subseteq \Lambda'`$, the finite $`A`$-module $`\Lambda'/N`$ is annihilated by $`\mathfrak{p}`$ and is therefore already an $`\widehat{A}_{\mathfrak{p}}`$-module, so $`\Lambda'/N \xrightarrow{\sim} (\Lambda'/N)\otimes_A \widehat{A}_{\mathfrak{p}} \cong \widehat{\Lambda}'_{\mathfrak{p}}/\widehat{N}_{\mathfrak{p}}`$, giving $`[\widehat{\Lambda}'_{\mathfrak{p}} : \widehat{N}_{\mathfrak{p}}] = [\Lambda' : N] = q^{rd} = [\mathcal{O}_{\widehat{D}_{\mathfrak{p}}} : \mathfrak{P}_{\mathfrak{p}}]`$. Therefore equality holds: $`\widehat{N}_{\mathfrak{p}} \circ f_0 = \mathfrak{P}_{\mathfrak{p}}`$. Dividing by $`\mathfrak{p}`$ gives $`\widehat{L}_{\mathfrak{p}} \circ f_0 = \mathfrak{p}^{-1} \mathfrak{P}_{\mathfrak{p}} = (\widehat{\Lambda}_{\mathfrak{p}})^\# \circ f_0`$, hence $`\widehat{L}_{\mathfrak{p}} = (\widehat{\Lambda}_{\mathfrak{p}})^\#`$.

Thus $`\Lambda^\# = L`$ globally. $`\square`$

---

### 3.5. Proof of Theorem B and Corollaries 1–2

*Proof of Theorem B.*
Normalize $`\phi, \psi`$ as in Section 3.4 so that $`\phi_{\mathfrak{p}} = \psi_{\mathfrak{p}} = \tau^{rd}`$. Set $`V := M \otimes_F F_\infty`$ and $`V' := M' \otimes_F F_\infty`$, equipped with the valuations $`w_V(a^{-1} u) = \deg_T(a) - \deg_\tau(u)/r`$ ($`a \in A \setminus \{0\}`$, $`u \in \Lambda \setminus \{0\}`$) and $`w_{V'}(a^{-1} v) = \deg_T(a) - \deg_\tau(v)/r`$ ($`v \in \Lambda' \setminus \{0\}`$). Fix any nonzero isogeny $`f \in \Lambda`$ (with inverse $`f^{-1} \in M'`$ constructed as in Lemma 3). For any $`x = c^{-1} x_0 \in D`$ ($`c \in A \setminus \{0\}`$, $`x_0 \in \mathcal{O}_\phi \setminus \{0\}`$), writing $`f \circ x = c^{-1}(f \circ x_0)`$ and using $`\deg_\tau(f \circ x_0) = \deg_\tau(f) + \deg_\tau(x_0)`$ gives $`w_V(f \circ x) = \deg_T(c) - (\deg_\tau(f) + \deg_\tau(x_0))/r = w_V(f) + w(x)`$; similarly, for $`v = y \circ f^{-1} \in M'`$ written as $`v = a^{-1} v_0`$ ($`v_0 \in \Lambda' \setminus \{0\}`$) and $`y = c^{-1} y_0`$ ($`y_0 \in \mathcal{O}_\phi \setminus \{0\}`$), the identity $`c \circ (v_0 \circ f) = a \circ y_0`$ in $`\mathcal{O}_\phi`$ gives $`r\deg_T(c) + \deg_\tau(v_0) + \deg_\tau(f) = r\deg_T(a) + \deg_\tau(y_0)`$, hence $`w_{V'}(y \circ f^{-1}) = w(y) - w_V(f)`$. By continuity these identities extend to all $`x, y \in D_\infty`$. Since $`w_V(f) = -\deg_\tau(f)/r \in \frac{1}{r}\mathbb{Z} = w(D_\infty^\times)`$, pick $`d_0 \in D_\infty^\times`$ with $`w(d_0) = -w_V(f)`$ and set $`g := f \circ d_0 \in V`$, $`g^{-1} := d_0^{-1} \circ f^{-1} \in V'`$. Then $`\iota(x) := g \circ x`$ and $`\iota'(y) := y \circ g^{-1}`$ are $`F_\infty`$-linear isometries $`D_\infty \xrightarrow{\sim} V`$ and $`D_\infty \xrightarrow{\sim} V'`$ satisfying $`B(\iota(x), \iota'(y)) = \mathop{\mathrm{Trd}}_{D_\infty/F_\infty}(y \circ g^{-1} \circ g \circ x) = \mathop{\mathrm{Trd}}_{D_\infty/F_\infty}(yx)`$.

Let $`u_1, \dots, u_{r^2}`$ be an SMB of $`\Lambda = \mathop{\mathrm{Hom}}(\phi, \psi)`$ with $`e_k = \deg_\tau(u_k) = -r w_V(u_k)`$ ordered $`e_1 \le \dots \le e_{r^2}`$, and let $`u_1^\#, \dots, u_{r^2}^\#`$ be the dual $`A`$-basis of $`\Lambda^\#`$. By Lemma 2:
1. $`w_{V'}(u_k^\#) = e_k / r`$ for every $`1 \le k \le r^2`$;
2. $`\{u_1^\#, \dots, u_{r^2}^\#\}`$ is a norm-orthogonal $`A`$-basis of $`\Lambda^\#`$.

By Lemma 3, $`\Lambda^\# = \mathfrak{p}^{-1} \cdot (\tau^d \circ \mathop{\mathrm{Hom}}(\psi, \phi^{(q^{-d})}))`$, so for each $`k`$ we can write uniquely

```math
u_k^\# = \mathfrak{p}^{-1} \cdot (\tau^d \circ w_k), \qquad w_k \in \mathop{\mathrm{Hom}}\bigl(\psi, \phi^{(q^{-d})}\bigr) \setminus \{0\},
```

and $`\{w_1, \dots, w_{r^2}\}`$ is an $`A`$-basis of $`\mathop{\mathrm{Hom}}(\psi, \phi^{(q^{-d})})`$. Because the bijection $`w \mapsto \mathfrak{p}^{-1} \cdot (\tau^d \circ w)`$ from $`\mathop{\mathrm{Hom}}(\psi, \phi^{(q^{-d})})`$ onto $`\Lambda^\#`$ is $`A`$-linear (by associativity of composition, $`\tau^d \circ (w \circ \psi_a) = (\tau^d \circ w) \circ \psi_a`$ for every $`a \in A`$) and shifts valuations by the constant

```math
w_{V'}\bigl(\mathfrak{p}^{-1} \cdot (\tau^d \circ w)\bigr) = \mathop{\mathrm{ord}}_\infty(\mathfrak{p}^{-1}) - \frac{\deg_\tau(\tau^d \circ w)}{r} = d - \frac{d + \deg_\tau(w)}{r} = \frac{(r-1)d - \deg_\tau(w)}{r},
```

norm-orthogonality of $`\{u_k^\#\}`$ is equivalent to norm-orthogonality of $`\{w_k\}`$. Hence $`\{w_1, \dots, w_{r^2}\}`$ is an SMB of $`\mathop{\mathrm{Hom}}(\psi, \phi^{(q^{-d})})`$, and equating $`w_{V'}(u_k^\#) = e_k/r`$ yields

```math
\frac{e_k}{r} = \frac{(r-1)d - \deg_\tau(w_k)}{r} \implies e_k + \deg_\tau(w_k) = (r-1)d \qquad (1 \le k \le r^2).
```

Reindexing $`\{w_k\}`$ in non-decreasing order of $`\deg_\tau`$ proves Part (1):

```math
e_k\bigl(\mathop{\mathrm{Hom}}(\phi, \psi)\bigr) + e_{r^2 + 1 - k}\bigl(\mathop{\mathrm{Hom}}(\psi, \phi^{(q^{-d})})\bigr) = (r-1)d \qquad (1 \le k \le r^2).
```

(Note also that the Frobenius map $`w \mapsto w^{(q^d)}`$ is a $`\deg_\tau`$-preserving $`A`$-module isomorphism $`\mathop{\mathrm{Hom}}(\psi, \phi^{(q^{-d})}) \xrightarrow{\sim} \mathop{\mathrm{Hom}}(\psi^{(q^d)}, \phi)`$, so both dual hom-spaces have the identical SMB multiset.)

For Part (2), taking $`k = r^2`$ gives $`e_{\max}(\mathop{\mathrm{Hom}}(\phi, \psi)) = (r-1)d - e_1(\mathop{\mathrm{Hom}}(\psi, \phi^{(q^{-d})})) \le (r-1)d`$, since every nonzero $`w \in \mathop{\mathrm{Hom}}(\psi, \phi^{(q^{-d})}) \subset \overline{\mathbb{F}}_{\mathfrak{p}}\{\tau\}`$ has $`\deg_\tau(w) \ge 0`$. Equality holds if and only if $`e_1(\mathop{\mathrm{Hom}}(\psi, \phi^{(q^{-d})})) = 0`$, i.e., if and only if $`\mathop{\mathrm{Hom}}(\psi, \phi^{(q^{-d})})`$ contains a nonzero element of $`\tau`$-degree $`0`$ (an isomorphism $`\psi \xrightarrow{\sim} \phi^{(q^{-d})}`$, equivalently $`\psi^{(q^d)} \cong \phi`$).

For Part (3), setting $`\psi = \phi`$ gives $`e_{\max}(\mathop{\mathrm{End}}(\phi)) = (r-1)d \iff \phi^{(q^d)} \cong \phi`$; when $`\phi^{(q^d)} \cong \phi`$, $`\mathop{\mathrm{Hom}}(\phi, \phi^{(q^{-d})})`$ is isometric to $`\mathop{\mathrm{End}}(\phi)`$, so Part (1) becomes $`e_k(\mathop{\mathrm{End}}(\phi)) + e_{r^2+1-k}(\mathop{\mathrm{End}}(\phi)) = (r-1)d`$. $`\square`$

*Proof of Corollaries 1 and 2.*
Corollary 1 follows immediately from Theorem B(2) and Theorem 3.17 (`thm:main-stabilization`) of Micheli–Papikian.

For Corollary 2, let $`e_k = e_k(\mathop{\mathrm{Hom}}(\phi, \psi))`$ and $`e'_k = e_{r^2 + 1 - k}(\mathop{\mathrm{Hom}}(\psi, \phi^{(q^{-d})})) = (r-1)d - e_k`$. Using the elementary integer identity $`\lceil N/r \rceil - 1 = \lfloor (N-1)/r \rfloor`$ (valid for all $`N \in \mathbb{Z}`$, $`r \ge 1`$) with $`N = e_k - s = (r-1)d - e'_k - s`$, we compute

```math
\left\lceil \frac{e_k - s}{r} \right\rceil - 1 = \left\lfloor \frac{(r-1)d - s - 1 - e'_k}{r} \right\rfloor = \left\lfloor \frac{\bigl((r-1)(d-1) - 2 - s\bigr) - e'_k}{r} \right\rfloor + 1.
```

Setting $`t := (r-1)(d-1) - 2 - s`$ and substituting into Proposition 3.11 (`prop:dimMs-additive`) and Proposition 4.9 (`prop:h1-explicit`) of Micheli–Papikian,

```math
h^1\bigl(X, \mathcal{E}_{i_s}(j_s\infty)\bigr) = \dim_{\mathbb{F}_q} \mathcal{M}_s(\phi, \psi) - \left(r(s+1) - \frac{r(r-1)(d-1)}{2}\right) = \sum_{k=1}^{r^2} \max\!\left(0,\, \left\lfloor \frac{t - e'_k}{r} \right\rfloor + 1\right).
```

When $`t \ge 0`$, Theorem 3.6 (`thm:dimMs-elementary`) identifies the right-hand side with $`\dim_{\mathbb{F}_q} \mathcal{M}_t(\psi, \phi^{(q^{-d})})`$; when $`t < 0`$, every $`e'_k \ge 0`$ gives $`t - e'_k \le -1`$, so every summand is $`0`$. In particular, for all $`s \ge (r-1)(d-1) - 1`$ we have $`t \le -1`$, so $`h^1(X, \mathcal{E}_{i_s}(j_s\infty)) = 0`$. $`\square`$

---

## 4. Edge-Case Verification

Every boundary and subtle case is covered unconditionally by the proof above:
1. **Wild characteristic $`\mathop{\mathrm{char}}(\mathbb{F}_q) \mid r`$:** Lemma 1 relies only on the separability of the unramified residue field extension $`\mathbb{F}_{Q^r}/\mathbb{F}_Q`$ (always separable for finite fields) and the nondegeneracy of the matrix trace on $`M_r(L)`$ (determinant $`\pm 1`$ over any field). No division by $`r`$ ever occurs.
2. **Arbitrary prime power $`q = p^f`$ ($`f \ge 2`$):** All arguments use $`\mathbb{F}_q`$ directly (with $`\tau c = c^q \tau`$, $`\mathbb{F}_{\mathfrak{p}} = \mathbb{F}_{q^d}`$, $`\mathbb{F}_{\mathfrak{p}^r} = \mathbb{F}_{q^{rd}}`$) without assuming $`q`$ is prime.
3. **Composite $`r`$ and $`\gcd(r, d) > 1`$:** Neither Theorem A nor Theorem B assumes $`\gcd(r, d) = 1`$ or $`r`$ prime. In particular, when $`\gcd(r, d) > 1`$, $`\phi_T = t + \tau^r`$ is not supersingular, yet all supersingular modules satisfy Theorem B.
4. **Degree $`d = 1`$:** All lemmas hold for $`d = 1`$ without modification; $`(r-1)d = r - 1`$ and $`(r-1)(d-1) - 1 = -1`$, so stabilization $`\dim_{\mathbb{F}_q} \mathcal{M}_s(\phi, \psi) = r(s+1)`$ holds for all $`s \ge 0`$.
5. **Non-isomorphic pairs $`\phi \not\cong \psi`$ and non-palindromic SMBs:** Unlike $`\mathop{\mathrm{End}}(\phi)`$ with $`\phi^{(q^d)} \cong \phi`$, when $`\phi^{(q^d)} \not\cong \phi`$ (or $`\phi \not\cong \psi`$), the SMB multiset $`\{e_k\}`$ is generally non-palindromic and $`e_{\max}`$ can be strictly less than $`(r-1)d`$. Theorem B accounts for this exactly via the pairing with $`\mathop{\mathrm{Hom}}(\psi, \phi^{(q^{-d})})`$, and explains the dichotomy observed in Micheli–Papikian Examples 6.6 and 6.7 (`ex:d5`, `ex:d4`).

---

## 5. Independent Exact Computational Verification

The standalone script [`verify.py`](./verify.py) verifies all theorems directly from raw definitions using exact finite-field and rational-function arithmetic (zero floating-point operations, zero reliance on the proof steps):

1. **Part 1 — Direct Supersingular Drinfeld Module Solver (223 $`\mathop{\mathrm{Hom}}(\phi, \psi)`$ lattices):** Directly solves $`u \phi_T = \psi_T u`$ in $`\mathbb{F}_{q^{rd}}\{\tau\}`$ via exact Gaussian elimination over $`\mathbb{F}_p`$, extracts the exact SMB multiset $`\{e_k\}`$ from the dimension jumps of $`\dim_{\mathbb{F}_q}\mathcal{M}_s(\phi, \psi)`$, and verifies Conjecture 3.10 ($`e_{\max} \le (r-1)d`$), exact duality $`e_k(\mathop{\mathrm{Hom}}(\phi, \psi)) + e_{r^2+1-k}(\mathop{\mathrm{Hom}}(\psi, \phi^{(q^{-d})})) = (r-1)d`$, the exact Riemann–Roch identity for all $`s \ge 0`$, and the equality criterion $`e_{\max} = (r-1)d \iff \psi^{(q^d)} \cong \phi`$ across:
   - $`r = 3, q = 2, d = 1`$ (edge case $`d = 1`$, exhaustive);
   - $`r = 2, q = 3, d = 4`$ (reproducing all 10 classes of Micheli–Papikian Example 6.7 and all 100 $`\mathop{\mathrm{Hom}}(\phi_i, \phi_j)`$ pairs);
   - $`r = 2, q = 4, d = 3`$ (non-prime $`q = 2^2`$, wild characteristic $`2 \mid 2`$, 25 pairs);
   - $`r = 3, q = 2, d = 2`$ (exhaustive over all $`\mathbb{F}_{2^6}^2`$, all 3 classes, all 9 pairs);
   - $`r = 3, q = 2, d = 3`$ ($`\gcd(r, d) = 3`$, non-palindromic $`\mathop{\mathrm{End}}(\phi)`$ SMBs `[0,1,2,3,3,4,4,5,5]` and `[0,2,2,3,3,4,4,4,5]` paired with `[1,1,2,2,3,3,4,5,6]` and `[1,2,2,2,3,3,4,4,6]`, 36 pairs);
   - $`r = 3, q = 3, d = 2`$ (wild characteristic $`3 \mid 3`$, 16 pairs);
   - $`r = 4, q = 2, d = 3`$ (composite rank $`r = 4`$, wild characteristic $`2 \mid 4`$, all divisors $`\ell(\phi) \in \{1, 2, 4\}`$ realized, 36 pairs).
2. **Part 2 — Direct Cyclic Division Algebra Gram-Matrix Inversion (12 maximal orders & connecting ideals):** Directly constructs cyclic division algebras $`D = (\mathbb{F}_{q^r}(T)/\mathbb{F}_q(T), \sigma, \mathfrak{p})`$ for $`(r, q, d) \in \{(2, 2, 3), (2, 3, 3), (3, 2, 2), (3, 3, 2)\}`$ (tame and wild characteristics), builds the standard maximal order $`\mathcal{O}_0`$, a non-trivial left ideal $`I`$ of reduced norm $`(T)`$, and its right maximal order $`\mathcal{O}_R(I)`$, computes exact SMBs $`\{u_k\}`$ via ultrametric reduction over $`\mathbb{F}_q[T]`$, inverts the exact $`r^2 \times r^2`$ reduced-trace Gram matrix $`G = (\mathop{\mathrm{Trd}}(u_i u_j))`$ over $`\mathbb{F}_q(T)`$ to obtain $`\{u_k^\#\}`$, and verifies $`\mathop{\mathrm{Trd}}(u_j^\# u_i) = \delta_{ij}`$, $`\deg_T(\mathop{\mathrm{Nr}}(u_k)) + \deg_T(\mathop{\mathrm{Nr}}(u_k^\#)) = 0`$, $`\mathfrak{p}^{r-1} \mathfrak{n}(I) \mathop{\mathrm{Nr}}(u_k^\#) \in \mathbb{F}_q[T] \setminus \{0\}`$, norm-orthogonality of $`\{u_k^\#\}`$, and $`e_k(I) + e_{r^2+1-k}(I^\#) = (r-1)d`$.

All assertions pass cleanly with exit code 0 in ~34 seconds.
