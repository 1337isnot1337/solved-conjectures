# Proof of the Bogo–Li Self-Reciprocity Conjecture for Partial Hasse Polynomials of $`\Pi_{17}`$

## 1. Conjecture Statement and Primary Source

**Primary Source.** Gabriele Bogo and Yingkun Li, *Atkin polynomials for families of abelian varieties with real multiplication*, arXiv:2601.16944 [math.NT], January 2026 (Introduction and Section 5.3, *The Teichmüller curve* $`W_{17}`$).

Let $`F = \mathbb{Q}(\sqrt{17})`$, let $`\alpha := \frac{1 + \sqrt{17}}{2}`$ so that $`\mathcal{O}_{17} = \mathbb{Z}[\alpha]`$ with $`\alpha^2 = \alpha + 4`$, and write $`[a, b] := a + b\alpha \in \mathcal{O}_{17}`$ (and $`\mathbb{Q}(\sqrt{17})`$ for $`a, b \in \mathbb{Q}`$). Consider the one-parameter family of genus-two hyperelliptic curves (equation `(eq:W17)` in Section 5.3 of arXiv:2601.16944):

```math
\begin{aligned}
C_t : \quad Y^2 = f(X, t) := \bigl(X + (At + B)\bigr)\bigl(X + (Bt + A)\bigr)
\bigl(&X^3 + C(t+1)X^2 + \bigl(D(t+1)^2 + Et\bigr)X
\\ &+ F(t+1)^3 + Gt(t+1)\bigr),
\end{aligned}
\tag{1}
```

where

```math
\begin{aligned}
A &= 5[2,1] = [10,5], & B &= -2[5,3] = [-10,-6], & C &= [3,1],
\\ D &= -\tfrac{1}{4}[827,529], & E &= 2^4 \cdot 17\,[3,2] = [816,544],
\\ F &= -\tfrac{1}{2}[4597,2943], & G &= 2\cdot 17\,[271,173] = [9214,5882].
\end{aligned}
```

The family of Jacobians of (1) defines a curve $`\Pi_{17}`$ in the Hilbert modular surface $`\mathbb{H}^2 / \mathrm{SL}(\mathcal{O}_{17} \oplus \mathcal{O}_{17}^\vee)`$ of discriminant $`17`$; it is a double cover of a connected component of the algebraically primitive Teichmüller curve $`W_{17}`$, defined over $`R := \mathcal{O}_{17}[34^{-1}]`$ with Hauptmodul $`J := t^{-1}`$ (having a simple pole at the cusp $`t = 0`$).

Following Section 1 of arXiv:2601.16944, let $`\mathcal{X} \to \mathcal{Y} = \mathop{\mathrm{Spec}}\!\bigl(R[J, \prod_{i=1}^s (J - J_i)^{-1}]\bigr)`$ be the integral model of the family of polarized abelian surfaces with real multiplication by $`\mathcal{O}_{17}`$ over $`\Pi_{17}`$. For any rational prime $`p \neq 2, 17`$ and any prime ideal $`\mathfrak{p} \subset \mathcal{O}_{17}`$ above $`p`$, let $`\mathcal{X}_{\bar{\mathfrak{p}}} \to \mathcal{Y}_{\bar{\mathfrak{p}}}`$ be the base change to $`\overline{\mathbb{F}}_p`$, and let $`D_1, D_2`$ be the two components of the non-ordinary locus in the special fiber $`\mathcal{M}_{F, s}`$ over $`s = \mathop{\mathrm{Spec}}(\overline{\mathbb{F}}_p)`$, i.e., the divisors of Goren's partial Hasse invariants $`h_1, h_2`$. For $`j \in \{1, 2\}`$, the *partial Hasse polynomial* at $`\mathfrak{p}`$ is defined in Section 1 of arXiv:2601.16944 as the monic squarefree polynomial

```math
\mathrm{ph}_{\mathfrak{p}, j}^{\Pi_{17}}(J) := \prod_{\substack{J_0 \in \mathcal{Y}_{\bar{\mathfrak{p}}}(\overline{\mathbb{F}}_p) \\ \mathcal{X}_{\bar{\mathfrak{p}}, J_0} \in D_j}} (J - J_0) \in \overline{\mathbb{F}}_p[J],
\tag{2}
```

and $`\mathrm{ph}_{p, j}^{\Pi_{17}}(J) := \bigl(\mathrm{ph}_{\mathfrak{p}, j}^{\Pi_{17}}(J)\bigr)_{\mathfrak{p} \mid p} \in \prod_{\mathfrak{p} \mid p} \overline{\mathbb{F}}_p[J]`$.

**Conjecture (Bogo–Li, arXiv:2601.16944, Introduction).**
*For $`j \in \{1, 2\}`$ and every prime $`p \neq 2, 17`$, the partial Hasse polynomials of the double cover $`\Pi_{17}`$ of the Teichmüller curve $`W_{17} \hookrightarrow \mathbb{H}^2/\mathrm{SL}(\mathcal{O}_{17} \oplus \mathcal{O}_{17}^\vee)`$ satisfy*

```math
\mathrm{ph}_{p, j}^{\Pi_{17}}(J) = \mathrm{ph}_{p, j}^{\Pi_{17}}(J^{-1}) \cdot J^{n_{p, j}},
```

*where $`n_{p, j}`$ is the degree of $`\mathrm{ph}_{p, j}`$.*

---

## 2. Main Results

We completely prove the Bogo–Li Self-Reciprocity Conjecture for every prime $`p \neq 2, 17`$, every prime ideal $`\mathfrak{p} \subset \mathcal{O}_{17}`$ above $`p`$, and both $`j \in \{1, 2\}`$, and we also establish an explicit formula in terms of the Cartier–Manin matrix of (1). In addition, we uncover and rigorously prove a subtle arithmetic phenomenon at $`p = 31327`$: at one prime ideal above $`31327`$, the curve $`\Pi_{17}`$ meets $`D_2`$ tangentially (to order $`2`$) at a reciprocal pair of Kodaira–Spencer zeros, causing $`\deg(\mathrm{ph}_{\mathfrak{p}_1, 2}^{\Pi_{17}}) = 15661 \neq 15663 = \deg(\mathrm{ph}_{\mathfrak{p}_2, 2}^{\Pi_{17}})`$.

### Theorem 1 (Proof of the Bogo–Li Self-Reciprocity Conjecture)
Let $`p \neq 2, 17`$ be a rational prime, let $`\mathfrak{p} \subset \mathcal{O}_{17}`$ be any prime ideal above $`p`$, and let $`j \in \{1, 2\}`$.

1. **Exact Cartier–Manin characterization.** Over $`\overline{\mathbb{F}}_p[t, X]`$, expand $`f(X, t)^{\frac{p-1}{2}} = \sum_{k \ge 0} c_k(t) X^k`$, and define
   

```math
(h_{\mathfrak{p}, 1}(t),\, h_{\mathfrak{p}, 2}(t)) :=
\begin{cases}
\bigl(c_{p-1}(t),\, c_{2p-2}(t)\bigr) & \text{if } \left(\frac{17}{p}\right) = +1 \text{ (}p\text{ split in }\mathbb{Q}(\sqrt{17})\text{)},
\\ \bigl(c_{2p-1}(t),\, c_{p-2}(t)\bigr) & \text{if } \left(\frac{17}{p}\right) = -1 \text{ (}p\text{ inert in }\mathbb{Q}(\sqrt{17})\text{)}.
\end{cases}
```

   Then the complementary Cartier–Manin entries vanish identically ($`c_{p-2} = c_{2p-1} = 0`$ when $`p`$ splits; $`c_{p-1} = c_{2p-2} = 0`$ when $`p`$ is inert). Each $`h_{\mathfrak{p}, j}(t)`$ is non-vanishing at all four finite cusps $`\{0, 1, \bar{t}_1, \bar{t}_1^{-1}\}`$ (where $`t_1 = 19 - 7\alpha`$), has exact degree
   

```math
d_{p, 1} = \begin{cases} \frac{3(p-1)}{2} & \text{if } \left(\frac{17}{p}\right) = +1, \\ \frac{p-3}{2} & \text{if } \left(\frac{17}{p}\right) = -1, \end{cases}
\qquad
d_{p, 2} = \begin{cases} \frac{p-1}{2} & \text{if } \left(\frac{17}{p}\right) = +1, \\ \frac{3p-1}{2} & \text{if } \left(\frac{17}{p}\right) = -1, \end{cases}
```

   satisfies the exact self-reciprocity identity
   

```math
h_{\mathfrak{p}, j}(J) = h_{\mathfrak{p}, j}(J^{-1}) \cdot J^{d_{p, j}},
```

   and cuts out the divisor $`D_j`$ on $`\mathcal{Y}_{\bar{\mathfrak{p}}}`$: for every $`J_0 \in \mathcal{Y}_{\bar{\mathfrak{p}}}(\overline{\mathbb{F}}_p)`$, $`\mathcal{X}_{\bar{\mathfrak{p}}, J_0} \in D_j \iff h_{\mathfrak{p}, j}(J_0^{-1}) = 0 \iff h_{\mathfrak{p}, j}(J_0) = 0`$.

2. **Self-reciprocity of $`\mathrm{ph}_{\mathfrak{p}, j}^{\Pi_{17}}(J)`$.** Let $`n_{\mathfrak{p}, j} := \deg_J\!\bigl(\mathrm{ph}_{\mathfrak{p}, j}^{\Pi_{17}}(J)\bigr)`$. Then $`\mathrm{ph}_{\mathfrak{p}, j}^{\Pi_{17}}(J)`$ is the monic squarefree radical of $`h_{\mathfrak{p}, j}(J)`$,
   

```math
\mathrm{ph}_{\mathfrak{p}, j}^{\Pi_{17}}(J) = \mathop{\mathrm{rad}}\bigl(h_{\mathfrak{p}, j}(J)\bigr) := \prod_{\substack{r \in \overline{\mathbb{F}}_p \\ h_{\mathfrak{p}, j}(r) = 0}} (J - r)
```

   (which in particular equals $`\mathop{\mathrm{monic}}\bigl(h_{\mathfrak{p}, j}(J) / \gcd(h_{\mathfrak{p}, j}(J), h'_{\mathfrak{p}, j}(J))\bigr)`$ whenever $`\deg h_{\mathfrak{p}, j} < p`$, such as $`j = 2`$ for split $`p`$ and $`j = 1`$ for inert $`p`$), and
   

```math
\mathrm{ph}_{\mathfrak{p}, j}^{\Pi_{17}}(J) = \mathrm{ph}_{\mathfrak{p}, j}^{\Pi_{17}}(J^{-1}) \cdot J^{n_{\mathfrak{p}, j}}.
```

3. **Pairing of non-ordinary, superspecial, and supersingular points.** For every $`p \neq 2, 17`$ and every $`\mathfrak{p} \mid p`$, the polynomials $`\mathrm{no}_{\mathfrak{p}}^{\Pi_{17}}(J)`$, $`\mathrm{sp}_{\mathfrak{p}}^{\Pi_{17}}(J)`$, and $`\mathrm{ss}_{\mathfrak{p}}^{\Pi_{17}}(J)`$ are all self-reciprocal (with sign $`+1`$). In particular, the supersingular points of $`\Pi_{17, \bar{\mathfrak{p}}}`$ occur in reciprocal pairs $`\{J_0, J_0^{-1}\}`$, with the only possible fixed point being $`J_0 = -1`$ (since $`J_0 = 1`$ is a cusp for every $`p \neq 2, 17`$).

### Theorem 2 (Tangency at Apparent Singularities and Degree Discrepancy at $`p = 31327`$)
Let $`p = 31327`$, which splits in $`\mathbb{Q}(\sqrt{17})`$ as $`31327 \mathcal{O}_{17} = \mathfrak{p}_1 \mathfrak{p}_2`$, where $`\alpha \equiv 30425 \pmod{\mathfrak{p}_1}`$ and $`\alpha \equiv 903 \pmod{\mathfrak{p}_2}`$. Then for $`j = 2`$:
1. Modulo $`\mathfrak{p}_1`$, the unreduced partial Hasse polynomial $`h_{\mathfrak{p}_1, 2}(J)`$ of degree $`d_{31327, 2} = 15663`$ vanishes to **exact order** $`2`$ at both roots $`J = 5839`$ and $`J = 1631 = 5839^{-1} \bmod 31327`$ of the apparent-singularity polynomial $`P_{\mathrm{app}}(J) = J^2 + \frac{116 - 95\alpha}{64} J + 1`$ of the second Picard–Fuchs operator $`L_2`$, and has simple roots elsewhere. Hence
   

```math
\deg_J\!\bigl(\mathrm{ph}_{\mathfrak{p}_1, 2}^{\Pi_{17}}(J)\bigr) = 15661.
```

2. Modulo $`\mathfrak{p}_2`$, $`P_{\mathrm{app}}(J)`$ is irreducible over $`\mathbb{F}_{31327}`$ and $`h_{\mathfrak{p}_2, 2}(J)`$ does not vanish at its roots in $`\mathbb{F}_{31327^2}`$, so all roots of $`h_{\mathfrak{p}_2, 2}(J)`$ are simple, and
   

```math
\deg_J\!\bigl(\mathrm{ph}_{\mathfrak{p}_2, 2}^{\Pi_{17}}(J)\bigr) = 15663.
```

**Remark on the $`\mathfrak{p}`$-dependence of $`n_{\mathfrak{p}, j}`$ and prior partial formalization.** Theorem 2 refines Section 3.4 (Proof of Theorem 1) and Section 5.3 of arXiv:2601.16944, where it is stated that $`\deg(\mathrm{ph}_{\mathfrak{p}, j}^{\Pi_{17}})`$ depends only on $`p`$ and equals $`d_{p, j}`$ for all $`p \neq 2, 17`$. The degree of the *unreduced* Cartier–Manin / modular-form polynomial $`h_{\mathfrak{p}, j}`$ is indeed always $`d_{p, j}`$ (independent of $`\mathfrak{p} \mid p`$), and **both** $`h_{\mathfrak{p}, j}`$ and the reduced polynomial $`\mathrm{ph}_{\mathfrak{p}, j}^{\Pi_{17}}`$ satisfy self-reciprocity for every prime ideal $`\mathfrak{p} \mid p`$. However, for the reduced polynomial $`\mathrm{ph}_{\mathfrak{p}, 2}^{\Pi_{17}}`$ at $`p = 31327`$, the exponent $`n_{\mathfrak{p}, 2} = \deg(\mathrm{ph}_{\mathfrak{p}, 2}^{\Pi_{17}})`$ depends on $`\mathfrak{p} \mid p`$ ($`15661`$ vs. $`15663`$), so the tuple $`\mathrm{ph}_{31327, 2}^{\Pi_{17}} \in \overline{\mathbb{F}}_{31327}[J] \times \overline{\mathbb{F}}_{31327}[J]`$ is self-reciprocal *componentwise* (at each $`\mathfrak{p} \mid p`$ with its own degree $`n_{\mathfrak{p}, 2}`$), rather than with a single shared scalar exponent $`n_{31327, 2}`$.

*(Note on prior work: an earlier Lean snippet in `lefttosolve2/open-math-agents` [PR #96322, 30 November 2026] formalized the elementary $`s \leftrightarrow t`$ monomial symmetry of the homogenized quintic $`f(X, t)^{(p-1)/2}`$ while leaving all arithmetic hypotheses unused and omitting the entire discriminant/cusp non-vanishing and Gauss–Manin/RM/Cartier–Manin bridge; moreover, its informal docstring identification of the monic Cartier–Manin entry with $`\mathrm{ph}_{\mathfrak{p}, j}^{\Pi_{17}}`$ via the degree formula $`d_{p, j}`$ is refuted at $`p = 31327`$ by Theorem 2 above.)*

---

## 3. Complete Proof of Theorem 1

Let $`K := \mathbb{Q}(\sqrt{17})`$ and $`R := \mathcal{O}_{17}[34^{-1}]`$. We proceed in five self-contained steps.

### Lemma 1 (Discriminant, Smooth Model over $`R`$, and Nodal Cusp Fibers)
Let $`t_1 := 19 - 7\alpha \in \mathcal{O}_{17}`$, so $`t_1^{-1} = \frac{12 + 7\alpha}{32} \in \mathcal{O}_{17}[2^{-1}]`$.
1. The $`X`$-discriminant of the monic quintic $`f(X, t) \in \mathcal{O}_{17}[2^{-1}][t, X]`$ in (1) factors identically as
   

```math
\mathop{\mathrm{Disc}}_X\bigl(f(X, t)\bigr) = u \cdot t^5 (t - 1)^4 (t - t_1)^3 (t - t_1^{-1})^3,
```

   where $`u \in R^\times`$ has norm $`\mathop{\mathrm{Nm}}_{K/\mathbb{Q}}(u) = -2^{37} \cdot 17^{20}`$.
2. The five cusps $`\{0, \infty, 1, t_1, t_1^{-1}\} \subset \mathbb{P}^1(R)`$ remain pairwise distinct modulo every prime ideal $`\mathfrak{p} \subset \mathcal{O}_{17}`$ lying above any rational prime $`p \neq 2, 17`$. Over the punctured base
   

```math
\mathcal{Y} := \mathop{\mathrm{Spec}}\!\left(R\!\left[t,\, \frac{1}{t(t-1)(t-t_1)(t-t_1^{-1})}\right]\right)
= \mathop{\mathrm{Spec}}\!\left(R\!\left[J,\, \frac{1}{J(J-1)(J-t_1)(J-t_1^{-1})}\right]\right),
```

   equation (1) defines a smooth projective genus-two curve $`\pi: \mathcal{C} \to \mathcal{Y}`$.
3. At each of the four finite cusps $`t_c \in \{0, 1, t_1, t_1^{-1}\}`$, the specialized quintic factors as $`f(X, t_c) = g_c(X)^2 (X - \gamma_c)`$ where $`g_c(X) \in R[X]`$ is a monic quadratic and $`\gamma_c \in R`$, with both $`\mathop{\mathrm{disc}}(g_c)`$ and $`g_c(\gamma_c)`$ lying in $`R^\times`$.

*Proof.* Write $`f(X, t) = L_1(X, t) L_2(X, t) Q(X, t)`$ where $`L_1(X, t) = X - r_1(t)`$ with $`r_1(t) = -(At + B)`$, $`L_2(X, t) = X - r_2(t)`$ with $`r_2(t) = -(Bt + A)`$, and $`Q(X, t) = X^3 + c_2(t) X^2 + c_1(t) X + c_0(t)`$. Then

```math
\mathop{\mathrm{Disc}}_X(f) = (r_1 - r_2)^2 \, Q(r_1)^2 \, Q(r_2)^2 \, \mathop{\mathrm{Disc}}_X(Q).
```

Direct polynomial evaluation in $`\mathcal{O}_{17}[2^{-1}][t]`$ gives:
- $`r_1(t) - r_2(t) = (B - A)(t - 1) = -[20, 11](t - 1)`$, with $`\mathop{\mathrm{Nm}}([20, 11]) = 2^3 \cdot 17`$;
- $`Q(r_1(t)) = -[986, 629]\, t^2 (t - t_1)`$, with $`\mathop{\mathrm{Nm}}([986, 629]) = 2 \cdot 17^3`$;
- $`Q(r_2(t)) = [1122, 646]\, (t - t_1^{-1})`$, with $`\mathop{\mathrm{Nm}}([1122, 646]) = 2^6 \cdot 17^3`$;
- $`\mathop{\mathrm{Disc}}_X(Q(X, t)) = [-1020140233, -653286523]\, t(t - 1)^2 (t - t_1)(t - t_1^{-1})`$, with leading-coefficient norm $`-2^{17} \cdot 17^6`$.

Multiplying gives $`\mathop{\mathrm{Disc}}_X(f) = u \cdot t^5 (t-1)^4 (t-t_1)^3 (t-t_1^{-1})^3`$ with $`\mathop{\mathrm{Nm}}(u) = (2^3\cdot 17)^2 (2\cdot 17^3)^2 (2^6\cdot 17^3)^2 (-2^{17}\cdot 17^6) = -2^{37}\cdot 17^{20}`$, so $`u \in R^\times`$.

For the cusp pairwise differences:

```math
\mathop{\mathrm{Nm}}(t_1) = 2^5, \quad \mathop{\mathrm{Nm}}(t_1^{-1}) = 2^{-5}, \quad \mathop{\mathrm{Nm}}(t_1 - 1) = 2, \quad \mathop{\mathrm{Nm}}(t_1^{-1} - 1) = 2^{-4}, \quad \mathop{\mathrm{Nm}}(t_1 - t_1^{-1}) = 2^2,
```

and $`1 - 0 = 1 \in R^\times`$. Hence $`\{0, \infty, 1, t_1, t_1^{-1}\}`$ are pairwise distinct modulo every $`\mathfrak{p} \nmid 34`$. Since $`2 \in R^\times`$ and $`f(X, t)`$ is monic of degree $`5`$ with $`\mathop{\mathrm{Disc}}_X(f) \in \mathcal{O}(\mathcal{Y})^\times`$, the affine chart $`Y^2 = f(X, t)`$ and the chart at infinity $`W^2 = U^6 f(U^{-1}, t) = U + \dots`$ ($`U = X^{-1}, W = Y X^{-3}`$, smooth at $`U = W = 0`$ since $`\partial_U(U + \dots)|_{U=0} = 1`$) glue to a smooth projective curve $`\pi: \mathcal{C} \to \mathcal{Y}`$ of genus $`2`$.

Finally, direct specialization at $`t_c \in \{0, 1, t_1, t_1^{-1}\}`$ yields $`f(X, t_c) = g_c(X)^2 (X - \gamma_c)`$ with:
- $`t_c = 0`$: $`g_0(X) = X^2 + [-\tfrac{7}{2}, -\tfrac{5}{2}]X + [-149, -95]`$, $`\gamma_0 = [-10, -5]`$, $`\mathop{\mathrm{Nm}}(\mathop{\mathrm{disc}} g_0) = 2^4 \cdot 17^2`$, $`\mathop{\mathrm{Nm}}(g_0(\gamma_0)) = 2^2 \cdot 17^2`$;
- $`t_c = 1`$: $`g_1(X) = X^2 - X - 4`$, $`\gamma_1 = -8`$, $`\mathop{\mathrm{disc}}(g_1) = 17`$, $`g_1(\gamma_1) = 68 = 2^2 \cdot 17`$;
- $`t_c = t_1`$: $`g_{t_1}(X) = X^2 + [36, -12]X + [-416, 160]`$, $`\gamma_{t_1} = [12, -3]`$, $`\mathop{\mathrm{Nm}}(\mathop{\mathrm{disc}} g_{t_1}) = 2^{10} \cdot 17^2`$, $`\mathop{\mathrm{Nm}}(g_{t_1}(\gamma_{t_1})) = 2^6 \cdot 17^2`$;
- $`t_c = t_1^{-1}`$: $`g_{t_1^{-1}}(X) = X^2 + [3, \tfrac{3}{4}]X + [-\tfrac{5}{2}, -\tfrac{9}{8}]`$, $`\gamma_{t_1^{-1}} = [\tfrac{15}{8}, \tfrac{27}{32}]`$, $`\mathop{\mathrm{Nm}}(\mathop{\mathrm{disc}} g_{t_1^{-1}}) = 17^2`$, $`\mathop{\mathrm{Nm}}(g_{t_1^{-1}}(\gamma_{t_1^{-1}})) = 2^{-4} \cdot 17^2`$.

All eight norms are units in $`\mathbb{Z}[34^{-1}]^\times`$, so $`\mathop{\mathrm{disc}}(g_c), g_c(\gamma_c) \in R^\times`$. $`\square`$

---

### Lemma 2 (Scaling Symmetry, Cartier–Manin Reciprocity, and Non-Vanishing at Cusps)
1. In $`\mathcal{O}_{17}[2^{-1}][t, t^{-1}, X]`$, the polynomial $`f(X, t)`$ of (1) satisfies the exact scaling identity
   

```math
f(tX,\, t) = t^5 \cdot f(X,\, t^{-1}).
\tag{3}
```

2. For any rational prime $`p \neq 2, 17`$ and any prime ideal $`\mathfrak{p} \mid p`$ of $`\mathcal{O}_{17}`$, write $`f(X, t)^{\frac{p-1}{2}} = \sum_{k \ge 0} c_k(t) X^k \in (\mathcal{O}_{17}/\mathfrak{p})[t, X]`$. Then for every $`k \ge 0`$, $`\deg_t c_k(t) \le \frac{5(p-1)}{2} - k`$ and
   

```math
c_k(t) = t^{\frac{5(p-1)}{2} - k} \cdot c_k(t^{-1}).
\tag{4}
```

3. Define the $`2 \times 2`$ Cartier–Manin matrix $`M(t) := \begin{pmatrix} c_{p-1}(t) & c_{p-2}(t) \\ c_{2p-1}(t) & c_{2p-2}(t) \end{pmatrix}`$. At every finite cusp $`t_c \in \{0, 1, \bar{t}_1, \bar{t}_1^{-1}\}`$,
   

```math
\det M(t_c) = \bigl(\mathop{\mathrm{disc}}(g_c) \cdot g_c(\gamma_c)\bigr)^{\frac{p-1}{2}} \neq 0 \quad \text{in } \overline{\mathbb{F}}_p.
\tag{5}
```

*Proof.*
(1) Substituting $`(X, t) \mapsto (tX, t)`$ into each of the three factors of (1):
- $`tX + (At + B) = t\bigl(X + (Bt^{-1} + A)\bigr) = t \cdot L_2(X, t^{-1})`$,
- $`tX + (Bt + A) = t\bigl(X + (At^{-1} + B)\bigr) = t \cdot L_1(X, t^{-1})`$,
- $`t^3 X^3 + C(t+1)t^2 X^2 + (D(t+1)^2 + Et) t X + F(t+1)^3 + Gt(t+1) = t^3 \bigl(X^3 + C(t^{-1}+1)X^2 + (D(t^{-1}+1)^2 + Et^{-1})X + F(t^{-1}+1)^3 + Gt^{-1}(t^{-1}+1)\bigr) = t^3 \cdot Q(X, t^{-1})`$.

Multiplying yields $`f(tX, t) = t^5 f(X, t^{-1})`$.

(2) Raising (3) to the power $`\frac{p-1}{2}`$ modulo $`\mathfrak{p}`$ gives $`f(tX, t)^{\frac{p-1}{2}} = t^{\frac{5(p-1)}{2}} f(X, t^{-1})^{\frac{p-1}{2}}`$. Extracting the coefficient of $`X^k`$ on both sides yields $`c_k(t) t^k = t^{\frac{5(p-1)}{2}} c_k(t^{-1})`$, which is (4). Since $`c_k(t)`$ is a polynomial in $`t`$, the right-hand side of (4) has no negative powers of $`t`$, whence $`\deg_t c_k(t) \le \frac{5(p-1)}{2} - k`$.

(3) Fix a finite cusp $`t_c \in \{0, 1, \bar{t}_1, \bar{t}_1^{-1}\}`$ and work over $`\overline{\mathbb{F}}_p`$. By Lemma 1(3), $`f(X, t_c) = (X - a)^2 (X - b)^2 (X - c)`$ where $`a, b`$ are the roots of $`g_c(X)`$ and $`c = \gamma_c`$; since $`\mathop{\mathrm{disc}}(g_c) = (a-b)^2 \neq 0`$ and $`g_c(\gamma_c) = (a-c)(b-c) \neq 0`$ in $`\overline{\mathbb{F}}_p`$, the elements $`a, b, c \in \overline{\mathbb{F}}_p`$ are pairwise distinct. Put $`P(X) := f(X, t_c)^{\frac{p-1}{2}} = (X-a)^{p-1}(X-b)^{p-1}(X-c)^{\frac{p-1}{2}}`$, and define the $`\overline{\mathbb{F}}_p`$-linear map $`\Lambda: \overline{\mathbb{F}}_p[X] \to \overline{\mathbb{F}}_p[X]`$ by $`\Lambda(X^{ps + p - 1}) = X^s`$ for $`s \ge 0`$ and $`\Lambda(X^m) = 0`$ when $`m \not\equiv p - 1 \pmod p`$. Note that for any $`\beta \in \overline{\mathbb{F}}_p`$ and $`R(X) \in \overline{\mathbb{F}}_p[X]`$,

```math
\Lambda\bigl((X^p - \beta) R(X)\bigr) = (X - \beta) \Lambda\bigl(R(X)\bigr).
```

Since $`\deg(X P) = \frac{5(p-1)}{2} + 1 < 3p - 1`$, the map $`T: H \mapsto \Lambda(H \cdot P)`$ preserves the $`2`$-dimensional subspace $`V := \overline{\mathbb{F}}_p \cdot 1 \oplus \overline{\mathbb{F}}_p \cdot X`$, and in the basis $`\{1, X\}`$ its matrix is precisely $`M(t_c)`$:

```math
T(1) = c_{p-1}(t_c) \cdot 1 + c_{2p-1}(t_c) \cdot X, \qquad T(X) = c_{p-2}(t_c) \cdot 1 + c_{2p-2}(t_c) \cdot X.
```

Now compute $`T`$ on the basis $`\{X - b,\, X - a\}`$ of $`V`$ (a basis since $`a \neq b`$). Write $`(X - c)^{\frac{p-1}{2}} = (a - c)^{\frac{p-1}{2}} + (X - a) Q_a(X)`$ where $`\deg Q_a = \frac{p-3}{2} < p - 1`$. Then

```math
(X - b) P(X) = (X - b)^p (X - a)^{p-1} (X - c)^{\frac{p-1}{2}}
= (X^p - b^p) \bigl((a-c)^{\frac{p-1}{2}} (X-a)^{p-1} + (X^p - a^p) Q_a(X)\bigr).
```

Since $`\Lambda((X-a)^{p-1}) = 1`$ (as $`(X-a)^{p-1}`$ is monic of degree $`p - 1`$) and $`\Lambda((X^p - a^p) Q_a(X)) = (X - a^p)\Lambda(Q_a(X)) = 0`$ (as $`\deg Q_a < p - 1`$), we obtain

```math
T(X - b) = (a - c)^{\frac{p-1}{2}} (X - b^p), \qquad T(X - a) = (b - c)^{\frac{p-1}{2}} (X - a^p),
```

the second equality following by symmetry. Expressing $`\{X - b^p, X - a^p\}`$ in terms of $`\{X - b, X - a\}`$, the change-of-basis determinant is

```math
\frac{\det\begin{pmatrix} -b^p & -a^p \\ 1 & 1 \end{pmatrix}}{\det\begin{pmatrix} -b & -a \\ 1 & 1 \end{pmatrix}} = \frac{a^p - b^p}{a - b} = (a - b)^{p-1} = \bigl(\mathop{\mathrm{disc}}(g_c)\bigr)^{\frac{p-1}{2}}.
```

Hence $`\det M(t_c) = \det T = (a - c)^{\frac{p-1}{2}} (b - c)^{\frac{p-1}{2}} \mathop{\mathrm{disc}}(g_c)^{\frac{p-1}{2}} = \bigl(\mathop{\mathrm{disc}}(g_c) g_c(\gamma_c)\bigr)^{\frac{p-1}{2}} \neq 0`$. $`\square`$

---

### Lemma 3 (Explicit Gauss–Manin Decomposition $`\mathcal{H} = \mathcal{V}_0 \oplus \mathcal{V}_1`$ over $`K(t)`$)
Let $`\mathcal{H} := H^1_{\mathrm{dR}}(\mathcal{C}_{K(t)} / K(t))`$ be the $`4`$-dimensional algebraic de Rham cohomology space with basis $`\eta_r := [X^r \, dX / Y]`$ ($`r = 0, 1, 2, 3`$) and Gauss–Manin connection $`\nabla_{\partial_t}`$. Define

```math
S(t) := t(t - 1)(t - t_1)(t - t_1^{-1}) = t^4 - \kappa t^3 + \kappa t^2 - t, \qquad \kappa := \frac{163}{8} - \frac{217}{32}\alpha,
```

```math
P_{\mathrm{app}}(t) := t^2 + \mu t + 1, \qquad \mu := \frac{29}{16} - \frac{95}{64}\alpha,
```

and the two second-order linear differential operators

```math
\begin{aligned}
L_1 &:= S(t)\,\partial_t^2 + S'(t)\,\partial_t + A_{1, 0}(t),
\\ L_2 &:= S(t) P_{\mathrm{app}}(t)\,\partial_t^2 + \bigl(S'(t) P_{\mathrm{app}}(t) - S(t) P_{\mathrm{app}}'(t)\bigr)\,\partial_t + A_{2, 0}(t),
\end{aligned}
\tag{6}
```

where

```math
\begin{aligned}
A_{1, 0}(t) &:= \frac{9}{4} t^2 + \left(-\frac{681}{32} + \frac{891}{128}\alpha\right) t + \left(6 - \frac{15}{8}\alpha\right),
\\ A_{2, 0}(t) &:= \frac{1}{4} t^4 + \left(\frac{189}{64} - \frac{399}{256}\alpha\right) t^3 + \left(-\frac{41251}{2048} + \frac{69633}{8192}\alpha\right) t^2 + \left(-\frac{211}{16} + \frac{301}{64}\alpha\right) t + \left(\frac{7}{2} - \frac{5}{4}\alpha\right).
\end{aligned}
```

Then:
1. There exist explicit polynomials $`Q_1(X, t), Q_2(X, t) \in \mathcal{O}_{17}[2^{-1}][t, X]`$ (of $`X`$-degrees $`6`$ and $`7`$ respectively, with denominator $`2`$-powers at most $`2^6`$ and $`2^{12}`$) satisfying the exact polynomial identities in $`\mathcal{O}_{17}[2^{-1}][t, X]`$:
   

```math
A_{j, 2}(t) X^{j-1}\!\left(\tfrac{3}{4} f_t^2 - \tfrac{1}{2} f f_{tt}\right)
- \tfrac{1}{2} A_{j, 1}(t) X^{j-1} f f_t
+ A_{j, 0}(t) X^{j-1} f^2
= \frac{\partial Q_j}{\partial X} f - \frac{3}{2} Q_j f_X \qquad (j = 1, 2),
\tag{7}
```

   where $`L_j = A_{j, 2}(t) \partial_t^2 + A_{j, 1}(t) \partial_t + A_{j, 0}(t)`$.
2. Consequently, $`L_1(\eta_0) = 0`$ and $`L_2(\eta_1) = 0`$ in $`\mathcal{H}`$.
3. The four classes $`\{\eta_0, \nabla_{\partial_t}\eta_0, \eta_1, \nabla_{\partial_t}\eta_1\}`$ form a $`K(t)`$-basis of $`\mathcal{H}`$, so $`\mathcal{H} = \mathcal{V}_0 \oplus \mathcal{V}_1`$ as differential modules over $`K(t)`$, where $`\mathcal{V}_0 := \mathop{\mathrm{span}}_{K(t)}(\eta_0, \nabla_{\partial_t}\eta_0)`$ and $`\mathcal{V}_1 := \mathop{\mathrm{span}}_{K(t)}(\eta_1, \nabla_{\partial_t}\eta_1)`$ each have dimension $`2`$.

*Proof.*
(1) Since $`f(X, t)`$ is monic of degree $`5`$ in $`X`$, for any polynomial $`q(t) X^m`$ the expression $`\partial_X(q X^m) f - \frac{3}{2}(q X^m) f_X`$ has leading $`X`$-term $`(m - \frac{15}{2}) q(t) X^{m+4}`$, whose coefficient $`m - \frac{15}{2}`$ is a nonzero half-integer for every $`m \in \mathbb{Z}_{\ge 0}`$. The left-hand side $`M_j(X, t)`$ of (7) has $`X`$-degree $`9 + j`$ ($`10`$ for $`j = 1`$, $`11`$ for $`j = 2`$). Downward elimination on $`X`$-degree uniquely determines $`Q_j(X, t) = \sum_{m=0}^{5+j} q_{j, m}(t) X^m \in K[t, X]`$ with exact remainder $`0`$ in $`K[t, X]`$; moreover, exact rational computation (verified in `verify.py`) confirms that all odd denominators cancel and $`2^6 Q_1, 2^{12} Q_2 \in \mathcal{O}_{17}[t, X]`$.

(2) In the meromorphic-differentials-of-the-second-kind model $`H^1_{\mathrm{dR}}(\mathcal{C}_{K(t)}/K(t)) \cong \{\text{meromorphic } 1\text{-forms with zero residue at all points}\} / d(K(t)(\mathcal{C}))`$, every differential $`P(X)\,dX / Y^{2k+1}`$ is odd under the hyperelliptic involution $`(X, Y) \mapsto (X, -Y)`$ and holomorphic away from the Weierstrass points, hence has zero residue at every point. Lifting $`\partial_t`$ to the derivation fixing $`X`$ gives $`\nabla_{\partial_t}(X^{j-1} dX / Y) = -\frac{1}{2} X^{j-1} f_t \, dX / Y^3`$ and $`\nabla_{\partial_t}^2(X^{j-1} dX / Y) = X^{j-1}(\frac{3}{4} f_t^2 - \frac{1}{2} f f_{tt})\, dX / Y^5`$. Dividing (7) by $`Y^5`$ yields $`L_j(\eta_{j-1}) = d(Q_j(X, t) / Y^3) = 0`$ in $`\mathcal{H}`$.

(3) Specializing to the smooth fiber $`t = -1`$ and performing Griffiths–Dwork reduction of $`-\frac{1}{2} X^{j-1} f_t(X, -1)\, dX / Y^3`$ in the basis $`(\eta_0, \eta_1, \eta_2, \eta_3)`$ gives

```math
\nabla_{\partial_t}\eta_0\big|_{t=-1} = \left(\frac{3}{4},\; \frac{-771 + 471\alpha}{17408},\; 0,\; \frac{-1671 + 651\alpha}{278528}\right),
```

```math
\nabla_{\partial_t}\eta_1\big|_{t=-1} = \left(\frac{61 + 39\alpha}{16},\; \frac{1}{4},\; \frac{3 - 23\alpha}{8704},\; 0\right).
```

The $`4 \times 4`$ matrix of $`\{\eta_0, \eta_1, \nabla_{\partial_t}\eta_0, \nabla_{\partial_t}\eta_1\}`$ at $`t = -1`$ has determinant $`-\left(\frac{-1671 + 651\alpha}{278528}\right)\left(\frac{3 - 23\alpha}{8704}\right) \neq 0`$, proving linear independence over $`K(t)`$. By (2), $`\mathcal{V}_0`$ and $`\mathcal{V}_1`$ are $`\nabla_{\partial_t}`$-invariant $`2`$-dimensional subspaces with $`\mathcal{H} = \mathcal{V}_0 \oplus \mathcal{V}_1`$. $`\square`$

---

### Lemma 4 (Irreducibility and Non-Isomorphism of $`\mathcal{V}_0`$ and $`\mathcal{V}_1`$ over $`\overline{K}(t)`$)
As differential modules over $`\overline{K}(t)`$:
1. Both $`\mathcal{V}_0`$ and $`\mathcal{V}_1`$ are irreducible.
2. $`\mathcal{V}_0`$ and $`\mathcal{V}_1`$ are not isomorphic.

*Proof.* Write $`L_j = A_{j,2}(t)\bigl(\partial_t^2 + p_j(t)\partial_t + q_j(t)\bigr)`$, where by (6):

```math
p_1(t) = \frac{S'(t)}{S(t)}, \qquad q_1(t) = \frac{A_{1,0}(t)}{S(t)}, \qquad
p_2(t) = \frac{S'(t)}{S(t)} - \frac{P_{\mathrm{app}}'(t)}{P_{\mathrm{app}}(t)}, \qquad q_2(t) = \frac{A_{2,0}(t)}{S(t) P_{\mathrm{app}}(t)}.
```

Note that $`\mathop{\mathrm{disc}}(P_{\mathrm{app}}) = \mu^2 - 4 = \frac{8293}{1024} - \frac{13015}{4096}\alpha`$ has norm $`-\frac{17}{32} \neq 0`$, so $`P_{\mathrm{app}}(t) = (t - \alpha_1)(t - \alpha_2)`$ has two distinct roots $`\alpha_1, \alpha_2 \in \overline{K}`$; moreover $`\gcd(P_{\mathrm{app}}, S) = 1`$ (since $`P_{\mathrm{app}}(0) = 1`$, $`\mathop{\mathrm{Nm}}(P_{\mathrm{app}}(1)) = 2^{-4}`$, $`\mathop{\mathrm{Nm}}(P_{\mathrm{app}}(t_1)) = 2^4`$, $`\mathop{\mathrm{Nm}}(P_{\mathrm{app}}(t_1^{-1})) = 2^{-6}`$).

Both $`L_1`$ and $`L_2`$ are Fuchsian with all poles of $`p_j`$ and $`q_j`$ simple, so the local indicial equations $`r(r - 1) + p_{\mathrm{res}, a} r + q_{\mathrm{res}, a} = 0`$ at finite singular points and $`r^2 + (1 - p_\infty) r + q_\infty = 0`$ at $`t = \infty`$ (where $`p_j(t) = p_\infty t^{-1} + O(t^{-2})`$ and $`q_j(t) = q_\infty t^{-2} + O(t^{-3})`$) are read off directly from (6):
- For $`L_1`$: $`r^2 = 0`$ at $`a \in \{0, 1, t_1, t_1^{-1}\}`$ (since $`p_{\mathrm{res}, a} = 1`$, $`q_{\mathrm{res}, a} = 0`$), and $`r^2 - 3r + \frac{9}{4} = (r - \frac{3}{2})^2 = 0`$ at $`t = \infty`$ (since $`p_\infty = 4, q_\infty = \frac{9}{4}`$).
- For $`L_2`$: $`r^2 = 0`$ at $`a \in \{0, 1, t_1, t_1^{-1}\}`$, $`r(r - 2) = 0`$ at $`a \in \{\alpha_1, \alpha_2\}`$ (since $`p_{\mathrm{res}, a} = -1, q_{\mathrm{res}, a} = 0`$), and $`r^2 - r + \frac{1}{4} = (r - \frac{1}{2})^2 = 0`$ at $`t = \infty`$ (since $`p_\infty = 2, q_\infty = \frac{1}{4}`$).

**(1) Irreducibility.** Suppose $`\mathcal{V}_{j-1}`$ had a $`1`$-dimensional $`\nabla_{\partial_t}`$-invariant subspace over $`\overline{K}(t)`$ (for $`j \in \{1, 2\}`$). Equivalently, the Riccati equation $`w' + w^2 + p_j(t) w + q_j(t) = 0`$ admits a rational solution $`w(t) \in \overline{K}(t)`$. Because $`p_j`$ and $`q_j`$ have only simple finite poles and satisfy $`p_j(t) = O(t^{-1})`$, $`q_j(t) = O(t^{-2})`$ as $`t \to \infty`$, balancing leading pole orders in $`w^2 = -(w' + p_j w + q_j)`$ shows that $`w(t)`$ has no poles of order $`\ge 2`$ and vanishes at $`\infty`$, so $`w(t) = \sum_{a \in \overline{K}} \frac{\rho_a}{t - a}`$ is a finite sum of simple poles. Equating $`(t - a)^{-2}`$ coefficients gives $`\rho_a(\rho_a - 1) + p_{\mathrm{res}, a} \rho_a = 0`$, so:
- at every ordinary point $`a`$: $`\rho_a \in \{0, 1\}`$;
- at $`a \in \{0, 1, t_1, t_1^{-1}\}`$: $`\rho_a = 0`$;
- at $`a \in \{\alpha_1, \alpha_2\}`$ (for $`L_2`$): $`\rho_a \in \{0, 2\}`$.

In all cases $`\rho_a \in \mathbb{Z}_{\ge 0}`$, so $`c := \sum_{a \in \overline{K}} \rho_a \in \mathbb{Z}_{\ge 0}`$. Expanding $`w(t) = c t^{-1} + O(t^{-2})`$ at $`t = \infty`$ and equating $`t^{-2}`$ coefficients in the Riccati equation gives $`-c + c^2 + p_\infty c + q_\infty = 0`$, meaning $`-c`$ is a root of the indicial equation at $`t = \infty`$. Hence $`-c = \frac{3}{2}`$ (for $`L_1`$) or $`-c = \frac{1}{2}`$ (for $`L_2`$), contradicting $`c \in \mathbb{Z}_{\ge 0}`$. Therefore both $`\mathcal{V}_0`$ and $`\mathcal{V}_1`$ are irreducible over $`\overline{K}(t)`$.

**(2) Non-isomorphism.** Suppose for contradiction that $`\Psi: \mathcal{V}_0 \xrightarrow{\sim} \mathcal{V}_1`$ is an isomorphism of differential modules over $`\overline{K}(t)`$ (embedded into $`\mathbb{C}(t)`$ via a fixed embedding $`\overline{K} \hookrightarrow \mathbb{C}`$). Write $`\Psi(\eta_0) = a(t)\eta_1 + b(t)\nabla_{\partial_t}\eta_1`$ with $`a, b \in \overline{K}(t)`$. For every local flat section $`\varphi`$ of $`\mathcal{V}_1^\vee`$, $`v(t) := \varphi(\eta_1)`$ satisfies $`L_2 v = 0`$, and $`u(t) := (\varphi \circ \Psi)(\eta_0) = a(t) v(t) + b(t) v'(t)`$ satisfies $`L_1 u = 0`$. Moreover, the determinant $`D(t) := \det(\Psi)`$ in the bases $`(\eta_0, \nabla_{\partial_t}\eta_0)`$ and $`(\eta_1, \nabla_{\partial_t}\eta_1)`$ satisfies $`\nabla_{\partial_t}(\eta_0 \wedge \nabla_{\partial_t}\eta_0) = -p_1(\eta_0 \wedge \nabla_{\partial_t}\eta_0)`$ and $`\nabla_{\partial_t}(\eta_1 \wedge \nabla_{\partial_t}\eta_1) = -p_2(\eta_1 \wedge \nabla_{\partial_t}\eta_1)`$, whence

```math
\frac{D'(t)}{D(t)} = p_2(t) - p_1(t) = -\frac{P_{\mathrm{app}}'(t)}{P_{\mathrm{app}}(t)}, \qquad \text{so } D(t) = \frac{c_0}{P_{\mathrm{app}}(t)}
\tag{8}
```

for some nonzero constant $`c_0 \in \overline{K}^\times`$.

We now bound the poles and degree of $`a(t)`$ and $`b(t)`$ locally at every point of $`\mathbb{P}^1(\mathbb{C})`$:
- **Ordinary points $`t_0 \notin \{0, 1, t_1, t_1^{-1}, \alpha_1, \alpha_2, \infty\}`$:** Taking a fundamental pair of holomorphic solutions $`v_1, v_2`$ of $`L_2 v = 0`$ near $`t_0`$, their Wronskian $`W(v_1, v_2)(t_0) \neq 0`$, while $`u_i = a v_i + b v_i'`$ are holomorphic at $`t_0`$. Inverting $`\begin{pmatrix} v_1 & v_1' \\ v_2 & v_2' \end{pmatrix}`$ shows $`a`$ and $`b`$ are holomorphic at $`t_0`$.
- **Apparent singularities $`\alpha_i \in \{\alpha_1, \alpha_2\}`$:** Every solution of $`L_2 v = 0`$ is holomorphic at $`\alpha_i`$ (as a period of $`\eta_1`$ on the smooth fiber $`C_{\alpha_i}`$; equivalently, the Frobenius no-logarithm condition $`(A_{2,1}' + A_{2,0}) A_{2,0} + A_{2,0}' A_{2,2}' \equiv 0 \pmod{P_{\mathrm{app}}}`$ holds identically in $`K[t]`$). With indicial exponents $`(0, 2)`$, a basis of solutions near $`z = t - \alpha_i`$ is $`v_1 = 1 + c_1 z + O(z^3)`$, $`v_2 = z^2 + O(z^3)`$, with Wronskian $`W(v_1, v_2) = 2z + O(z^2)`$. Since $`u_1, u_2`$ are holomorphic at $`\alpha_i`$, $`a(t)`$ and $`b(t)`$ have at most simple poles at $`\alpha_1, \alpha_2`$.
- **Finite cusps $`t_c \in \{0, 1, t_1, t_1^{-1}\}`$:** Put $`z = t - t_c`$. Since $`L_2`$ has repeated indicial root $`0`$, Frobenius theory gives a basis $`v_1(z) = 1 + O(z)`$ and $`v_2(z) = v_1(z) \log z + h(z)`$ with $`h(z) = O(z)`$ holomorphic at $`z = 0`$. Then $`u_1 = a v_1 + b v_1'`$ is single-valued (meromorphic) at $`z = 0`$, and $`u_2 = u_1 \log z + g`$ where $`g := a h + b(v_1/z + h')`$ is also single-valued at $`z = 0`$. Because $`L_1`$ also has repeated indicial root $`0`$, any single-valued solution $`u_1`$ of $`L_1`$ near $`z = 0`$ is a scalar multiple of the holomorphic solution $`u_0(z) = 1 + O(z)`$, and $`g = u_2 - u_1 \log z`$ is likewise holomorphic at $`z = 0`$. Solving
  

```math
\begin{pmatrix} v_1 & v_1' \\ h & v_1/z + h' \end{pmatrix} \begin{pmatrix} a \\ b \end{pmatrix} = \begin{pmatrix} u_1 \\ g \end{pmatrix},
```

  whose determinant is $`\Delta(z) = z^{-1} + O(1)`$, gives $`a(z) = O(1)`$ and $`b(z) = \Delta(z)^{-1}(v_1 g - h u_1) = O(z)`$. Thus $`a(t)`$ is holomorphic at $`t_c`$ and $`b(t)`$ vanishes at $`t_c`$.
- **Point at infinity $`t = \infty`$:** Put $`z = t^{-1}`$, so $`\frac{d}{dt} = -z^2 \frac{d}{dz}`$. Since $`L_2`$ has repeated indicial root $`\frac{1}{2}`$ at $`z = 0`$, a basis of solutions is $`v_1(z) = z^{1/2}(1 + O(z))`$ and $`v_2(z) = v_1(z)\log z + z^{1/2} h(z)`$ with $`h(z) = O(z)`$ holomorphic at $`z = 0`$. Differentiating with respect to $`t`$:
  

```math
v_1' = -\frac{1}{2} z^{3/2}(1 + O(z)), \qquad v_2' = v_1'\log z - z^{3/2}(1 + O(z)).
```

  Under local monodromy $`z \mapsto e^{2\pi i} z`$, $`v_1 \mapsto -v_1`$ and $`v_1' \mapsto -v_1'`$ while $`a, b \in \overline{K}(z)`$ are single-valued, so $`u_1 = a v_1 + b v_1'`$ satisfies $`u_1(e^{2\pi i} z) = -u_1(z)`$. Since $`L_1`$ has repeated indicial root $`\frac{3}{2}`$ at $`z = 0`$, this forces $`u_1(z) = z^{3/2} O(1)`$ and $`g(z) := u_2(z) - u_1(z)\log z = z^{3/2} O(1)`$. Dividing the system by $`z^{1/2}`$ gives
  

```math
\begin{pmatrix} 1 + O(z) & -\frac{1}{2} z(1 + O(z)) \\ h(z) & -z(1 + O(z)) \end{pmatrix} \begin{pmatrix} a \\ b \end{pmatrix} = \begin{pmatrix} z \cdot O(1) \\ z \cdot O(1) \end{pmatrix},
```

  whose determinant is $`-z + O(z^2)`$. By Cramer's rule, $`b(z) = O(1)`$ (and $`a(z) = O(z)`$) as $`z \to 0`$.

Combining these four local bounds, $`B(t) := P_{\mathrm{app}}(t) b(t)`$ is a polynomial in $`\overline{K}[t]`$ of degree at most $`\deg P_{\mathrm{app}} = 2`$, yet $`b(t)`$ vanishes at all four distinct finite cusps $`0, 1, t_1, t_1^{-1}`$, so the degree-$`4`$ polynomial $`S(t)`$ divides $`B(t)`$. Therefore $`B(t) \equiv 0`$, hence $`b(t) \equiv 0`$.

With $`b(t) \equiv 0`$, we have $`\Psi(\eta_0) = a(t)\eta_1`$ and $`\Psi(\nabla_{\partial_t}\eta_0) = a'(t)\eta_1 + a(t)\nabla_{\partial_t}\eta_1`$, so $`D(t) = \det(\Psi) = a(t)^2`$. Comparing with (8) yields $`a(t)^2 P_{\mathrm{app}}(t) = c_0 \in \overline{K}^\times`$, which is impossible for a rational function $`a(t) \in \overline{K}(t)`$ because $`P_{\mathrm{app}}(t)`$ has two distinct roots ($`\mathop{\mathrm{disc}}(P_{\mathrm{app}}) \neq 0`$). Contradiction. $`\square`$

---

### Proposition 5 (Real Multiplication Eigenspaces and Cartier–Manin Criterion Mod $`\mathfrak{p}`$)
Let $`\mathcal{X} = \mathop{\mathrm{Pic}}^0_{\mathcal{C}/\mathcal{Y}} \to \mathcal{Y}`$ be the relative Jacobian of $`\pi: \mathcal{C} \to \mathcal{Y}`$ over $`R = \mathcal{O}_{17}[34^{-1}]`$, equipped with its real multiplication $`\iota: \mathcal{O}_{17} \hookrightarrow \mathop{\mathrm{End}}_{\mathcal{Y}}(\mathcal{X})`$.
1. On the free rank-$`2`$ $`\mathcal{O}_{\mathcal{Y}}`$-module $`\pi_* \Omega^1_{\mathcal{C}/\mathcal{Y}} = \mathcal{O}_{\mathcal{Y}} \cdot \eta_0 \oplus \mathcal{O}_{\mathcal{Y}} \cdot \eta_1`$ (where $`\eta_0 = \frac{dX}{Y}`$ and $`\eta_1 = \frac{X\,dX}{Y}`$), the $`\mathcal{O}_{17}`$-action is diagonal:
   

```math
\iota(\beta)^* \eta_0 = \sigma_1(\beta)\,\eta_0, \qquad \iota(\beta)^* \eta_1 = \sigma_2(\beta)\,\eta_1 \qquad (\forall \beta \in \mathcal{O}_{17}),
```

   where $`\sigma_1, \sigma_2: \mathcal{O}_{17} \hookrightarrow R`$ are the two embeddings of $`\mathcal{O}_{17}`$ into $`K = \mathbb{Q}(\sqrt{17})`$ (with $`\sigma_1`$ the identity embedding corresponding to $`L_1`$ and $`\lambda_1 = 1`$, and $`\sigma_2`$ the conjugate embedding corresponding to $`L_2`$ and $`\lambda_2 = \frac{1}{3}`$).
2. For every prime $`p \neq 2, 17`$ and every prime ideal $`\mathfrak{p} \mid p`$ of $`\mathcal{O}_{17}`$, the Cartier–Manin matrix $`M(t)`$ of Lemma 2 is identically diagonal if $`\left(\frac{17}{p}\right) = +1`$ ($`c_{p-2} = c_{2p-1} = 0`$) and identically anti-diagonal if $`\left(\frac{17}{p}\right) = -1`$ ($`c_{p-1} = c_{2p-2} = 0`$). For every smooth point $`J_0 \in \mathcal{Y}_{\bar{\mathfrak{p}}}(\overline{\mathbb{F}}_p)`$ (with $`t_0 = J_0^{-1}`$):
   - if $`\left(\frac{17}{p}\right) = +1`$, then $`\mathcal{X}_{\bar{\mathfrak{p}}, J_0} \in D_1 \iff c_{p-1}(t_0) = 0`$ and $`\mathcal{X}_{\bar{\mathfrak{p}}, J_0} \in D_2 \iff c_{2p-2}(t_0) = 0`$;
   - if $`\left(\frac{17}{p}\right) = -1`$, then $`\mathcal{X}_{\bar{\mathfrak{p}}, J_0} \in D_1 \iff c_{2p-1}(t_0) = 0`$ and $`\mathcal{X}_{\bar{\mathfrak{p}}, J_0} \in D_2 \iff c_{p-2}(t_0) = 0`$.

*Proof.*
(1) Over the generic fiber $`\mathcal{Y}_K`$, the $`\mathcal{O}_{17}`$-endomorphism action on $`\mathcal{X}_K`$ induces a horizontal action (commuting with $`\nabla_{\partial_t}`$) on $`\mathcal{H} = H^1_{\mathrm{dR}}(\mathcal{C}_{K(t)}/K(t)) \cong H^1_{\mathrm{dR}}(\mathcal{X}_{K(t)}/K(t))`$. Since $`\mathcal{O}_{17} \otimes_{\mathbb{Z}} K \cong K \times K`$ via $`(\sigma_1, \sigma_2)`$, $`\mathcal{H}`$ decomposes into two $`2`$-dimensional $`\nabla_{\partial_t}`$-invariant eigenbundles $`\mathcal{H} = \mathcal{H}_1 \oplus \mathcal{H}_2`$. By Lemma 3 and Lemma 4, $`\mathcal{H} = \mathcal{V}_0 \oplus \mathcal{V}_1`$ where $`\mathcal{V}_0, \mathcal{V}_1`$ are irreducible and non-isomorphic differential modules of dimension $`2`$. For each $`j \in \{1, 2\}`$, the two projections $`\pi_0: \mathcal{H}_j \to \mathcal{V}_0`$ and $`\pi_1: \mathcal{H}_j \to \mathcal{V}_1`$ are morphisms of differential modules; by irreducibility each is either $`0`$ or an isomorphism, and they cannot both be isomorphisms (else $`\pi_1 \circ \pi_0^{-1}: \mathcal{V}_0 \xrightarrow{\sim} \mathcal{V}_1`$, contradicting Lemma 4(2)). Hence $`\{\mathcal{H}_1, \mathcal{H}_2\} = \{\mathcal{V}_0, \mathcal{V}_1\}`$. Intersecting with the Hodge subbundle $`H^0(\mathcal{C}_{K(t)}, \Omega^1) = K(t)\eta_0 \oplus K(t)\eta_1 \subset \mathcal{H}`$ gives

```math
\mathcal{V}_0 \cap H^0(\mathcal{C}_{K(t)}, \Omega^1) = K(t)\cdot \eta_0, \qquad \mathcal{V}_1 \cap H^0(\mathcal{C}_{K(t)}, \Omega^1) = K(t)\cdot \eta_1,
```

so $`\eta_0`$ and $`\eta_1`$ are the two $`\mathcal{O}_{17}`$-eigendifferentials over $`K(t)`$. (Moreover, the holomorphic solutions $`y_1(t), y_2(t)`$ of $`L_1, L_2`$ at $`t = 0`$ produce the generating functions $`\Phi_1(J), \Phi_2(J)`$ of Section 5.3 of arXiv:2601.16944 with Lyapunov exponents $`\lambda_1 = 1, \lambda_2 = \frac{1}{3}`$, identifying $`\mathcal{H}_1 = \mathcal{V}_0`$ and $`\mathcal{H}_2 = \mathcal{V}_1`$; note that Theorem 1 holds for both $`j \in \{1, 2\}`$ regardless of labeling.)

Since $`\mathcal{C} \to \mathcal{Y}`$ is smooth over $`R`$ with $`2 \in R^\times`$ and $`h^0(C_{t_0}, \Omega^1) = 2`$ on every fiber, $`\pi_* \Omega^1_{\mathcal{C}/\mathcal{Y}} = \mathcal{O}_{\mathcal{Y}} \cdot \eta_0 \oplus \mathcal{O}_{\mathcal{Y}} \cdot \eta_1`$ commutes with arbitrary base change. The matrix of $`\iota(\beta)^*`$ in the basis $`\{\eta_0, \eta_1\}`$ lies in $`M_2(\mathcal{O}(\mathcal{Y})) \subset M_2(K(t))`$, and therefore equals $`\mathop{\mathrm{diag}}(\sigma_1(\beta), \sigma_2(\beta))`$ over all of $`\mathcal{Y}`$.

(2) Fix a prime $`p \neq 2, 17`$ and a prime ideal $`\mathfrak{p} \mid p`$ of $`\mathcal{O}_{17}`$, and let $`\overline{\sigma}_1, \overline{\sigma}_2: \mathcal{O}_{17} \to R \to R/\mathfrak{p} \hookrightarrow \overline{\mathbb{F}}_p`$ be the reductions of $`\sigma_1, \sigma_2`$ modulo $`\mathfrak{p}`$. Because $`\overline{\sigma}_1(\alpha) - \overline{\sigma}_2(\alpha) = 2\alpha - 1 = \sqrt{17} \not\equiv 0 \pmod{\mathfrak{p}}`$ (as $`p \neq 17`$), the two characters $`\overline{\sigma}_1, \overline{\sigma}_2`$ are distinct, and on every smooth fiber $`C_{t_0}`$ ($`t_0 = J_0^{-1} \in \overline{\mathbb{F}}_p \setminus \{0, 1, \bar{t}_1, \bar{t}_1^{-1}\}`$),

```math
H^0(C_{t_0}, \Omega^1)_{\overline{\sigma}_1} = \overline{\mathbb{F}}_p \cdot \eta_0, \qquad H^0(C_{t_0}, \Omega^1)_{\overline{\sigma}_2} = \overline{\mathbb{F}}_p \cdot \eta_1.
```

By definition of Goren's partial Hasse invariants ([GHi], [AG]; see also Section 1 and Example 2 of arXiv:2601.16944), on $`A = \mathop{\mathrm{Jac}}(C_{t_0})`$ the Verschiebung pullback $`V^*: H^0(A, \Omega^1_A) \to H^0(A^{(p)}, \Omega^1_{A^{(p)}}) \cong H^0(A, \Omega^1_A) \otimes_{\overline{\mathbb{F}}_p, \mathrm{Frob}_p} \overline{\mathbb{F}}_p`$ is $`\mathcal{O}_{17}`$-equivariant and therefore maps $`\omega_{\overline{\sigma}_j}`$ into $`\omega_{\overline{\sigma}_{j'}}^{\otimes p}`$ where $`\overline{\sigma}_{j'} = \mathrm{Frob}_p \circ \overline{\sigma}_j`$ (so $`j' = j`$ if $`\left(\frac{17}{p}\right) = +1`$, and $`j' = 3 - j`$ if $`\left(\frac{17}{p}\right) = -1`$); the point $`A`$ lies on $`D_j`$ if and only if $`V^*|_{\omega_{\overline{\sigma}_j}} = 0`$.

Under the canonical identification $`H^0(A, \Omega^1_A) \cong H^0(C_{t_0}, \Omega^1_{C_{t_0}})`$, $`V^*`$ corresponds to the Cartier operator $`\mathcal{C}`$ on $`H^0(C_{t_0}, \Omega^1_{C_{t_0}})`$ (Oda, *The first de Rham cohomology group and Dieudonné modules*, 1969, Thm. 5.10). For $`C_{t_0}: Y^2 = f(X, t_0)`$ of degree $`5`$, writing $`\eta_r = X^r f(X, t_0)^{\frac{p-1}{2}} dX / Y^p`$ and using $`\mathcal{C}(g^p \omega) = g \mathcal{C}(\omega)`$ and $`\mathcal{C}(X^m dX) = X^{(m+1)/p - 1} dX`$ if $`p \mid (m+1)`$ (and $`0`$ otherwise), since $`\frac{5(p-1)}{2} < 3p - 2`$ we have

```math
\mathcal{C}(\eta_0) = c_{p-1}(t_0)^{1/p}\,\eta_0 + c_{2p-1}(t_0)^{1/p}\,\eta_1, \qquad
\mathcal{C}(\eta_1) = c_{p-2}(t_0)^{1/p}\,\eta_0 + c_{2p-2}(t_0)^{1/p}\,\eta_1.
```

By $`\mathcal{O}_{17}`$-equivariance of $`\mathcal{C}`$:
- If $`\left(\frac{17}{p}\right) = +1`$, then $`\mathcal{C}(\eta_0) \in \overline{\mathbb{F}}_p \eta_0`$ and $`\mathcal{C}(\eta_1) \in \overline{\mathbb{F}}_p \eta_1`$ for every $`t_0 \in \overline{\mathbb{F}}_p \setminus \{0, 1, \bar{t}_1, \bar{t}_1^{-1}\}`$, so $`c_{p-2}(t) \equiv c_{2p-1}(t) \equiv 0`$, $`A \in D_1 \iff \mathcal{C}(\eta_0) = 0 \iff c_{p-1}(t_0) = 0`$, and $`A \in D_2 \iff \mathcal{C}(\eta_1) = 0 \iff c_{2p-2}(t_0) = 0`$.
- If $`\left(\frac{17}{p}\right) = -1`$, then $`\mathcal{C}(\eta_0) \in \overline{\mathbb{F}}_p \eta_1`$ and $`\mathcal{C}(\eta_1) \in \overline{\mathbb{F}}_p \eta_0`$ for every $`t_0 \in \overline{\mathbb{F}}_p \setminus \{0, 1, \bar{t}_1, \bar{t}_1^{-1}\}`$, so $`c_{p-1}(t) \equiv c_{2p-2}(t) \equiv 0`$, $`A \in D_1 \iff \mathcal{C}(\eta_0) = 0 \iff c_{2p-1}(t_0) = 0`$, and $`A \in D_2 \iff \mathcal{C}(\eta_1) = 0 \iff c_{p-2}(t_0) = 0`$. $`\square`$

---

### Proof of Theorem 1
Fix any prime $`p \neq 2, 17`$, any prime ideal $`\mathfrak{p} \mid p`$ of $`\mathcal{O}_{17}`$, and $`j \in \{1, 2\}`$.

**Part 1.** Let $`k(p, j)`$ denote the Cartier–Manin index of $`h_{\mathfrak{p}, j}`$ in Proposition 5(2):

```math
k(p, 1) = \begin{cases} p - 1 & (\text{split}), \\ 2p - 1 & (\text{inert}), \end{cases} \qquad
k(p, 2) = \begin{cases} 2p - 2 & (\text{split}), \\ p - 2 & (\text{inert}). \end{cases}
```

Direct arithmetic gives $`\frac{5(p-1)}{2} - k(p, j) = d_{p, j}`$ in all four cases:
- split, $`j = 1`$: $`\frac{5(p-1)}{2} - (p-1) = \frac{3(p-1)}{2}`$;
- split, $`j = 2`$: $`\frac{5(p-1)}{2} - (2p-2) = \frac{p-1}{2}`$;
- inert, $`j = 1`$: $`\frac{5(p-1)}{2} - (2p-1) = \frac{p-3}{2}`$;
- inert, $`j = 2`$: $`\frac{5(p-1)}{2} - (p-2) = \frac{3p-1}{2}`$.

By Lemma 2(2), $`h_{\mathfrak{p}, j}(t) = c_{k(p, j)}(t)`$ has degree $`\le d_{p, j}`$ and satisfies

```math
h_{\mathfrak{p}, j}(t) = t^{d_{p, j}}\, h_{\mathfrak{p}, j}(t^{-1}).
\tag{9}
```

By Proposition 5(2), $`\det M(t) = \pm h_{\mathfrak{p}, 1}(t) h_{\mathfrak{p}, 2}(t)`$ (with $`+`$ if $`p`$ splits, $`-`$ if $`p`$ is inert). By Lemma 2(3), $`\det M(t_c) \neq 0`$ at every finite cusp $`t_c \in \{0, 1, \bar{t}_1, \bar{t}_1^{-1}\}`$, so $`h_{\mathfrak{p}, 1}(t_c) \neq 0`$ and $`h_{\mathfrak{p}, 2}(t_c) \neq 0`$ for all four finite cusps. In particular, $`h_{\mathfrak{p}, j}(0) \neq 0`$; by (9), the coefficient of $`t^{d_{p, j}}`$ in $`h_{\mathfrak{p}, j}(t)`$ equals $`h_{\mathfrak{p}, j}(0) \neq 0`$, so $`\deg h_{\mathfrak{p}, j} = d_{p, j}`$ exactly. Replacing the variable $`t`$ by $`J`$ in (9) gives $`h_{\mathfrak{p}, j}(J) = J^{d_{p, j}} h_{\mathfrak{p}, j}(J^{-1})`$. For every $`J_0 \in \mathcal{Y}_{\bar{\mathfrak{p}}}(\overline{\mathbb{F}}_p)`$, Proposition 5(2) and (9) give $`\mathcal{X}_{\bar{\mathfrak{p}}, J_0} \in D_j \iff h_{\mathfrak{p}, j}(J_0^{-1}) = 0 \iff h_{\mathfrak{p}, j}(J_0) = 0`$.

**Part 2.** Since $`h_{\mathfrak{p}, j}`$ vanishes at none of the four finite cusps $`\{0, 1, \bar{t}_1, \bar{t}_1^{-1}\}`$, the zero set $`S_{\mathfrak{p}, j} := \{J_0 \in \mathcal{Y}_{\bar{\mathfrak{p}}}(\overline{\mathbb{F}}_p) : \mathcal{X}_{\bar{\mathfrak{p}}, J_0} \in D_j\}`$ coincides with the full set of roots of $`h_{\mathfrak{p}, j}(J)`$ in $`\overline{\mathbb{F}}_p`$. Hence $`\mathrm{ph}_{\mathfrak{p}, j}^{\Pi_{17}}(J) = \prod_{r \in S_{\mathfrak{p}, j}} (J - r) = \mathop{\mathrm{rad}}(h_{\mathfrak{p}, j}(J))`$ is the monic squarefree radical of $`h_{\mathfrak{p}, j}(J)`$ (and coincides with $`\mathop{\mathrm{monic}}(h_{\mathfrak{p}, j} / \gcd(h_{\mathfrak{p}, j}, h'_{\mathfrak{p}, j}))`$ whenever $`\deg h_{\mathfrak{p}, j} < p`$, since no root can then have multiplicity divisible by $`p`$).

Moreover, $`S_{\mathfrak{p}, j}`$ satisfies three key properties:
1. $`0 \notin S_{\mathfrak{p}, j}`$ and $`1 \notin S_{\mathfrak{p}, j}`$ (both $`0`$ and $`1`$ are cusps, excluded from $`\mathcal{Y}_{\bar{\mathfrak{p}}}(\overline{\mathbb{F}}_p)`$, and $`h_{\mathfrak{p}, j}(0), h_{\mathfrak{p}, j}(1) \neq 0`$).
2. $`S_{\mathfrak{p}, j}`$ is invariant under the involution $`r \mapsto r^{-1}`$ (by (9), $`h_{\mathfrak{p}, j}(r) = 0 \iff h_{\mathfrak{p}, j}(r^{-1}) = 0`$ for all $`r \neq 0`$).
3. $`S_{\mathfrak{p}, j}`$ is a finite set (with cardinality $`n_{\mathfrak{p}, j} = |S_{\mathfrak{p}, j}| = \deg_J(\mathrm{ph}_{\mathfrak{p}, j}^{\Pi_{17}})`$; note that if $`S_{\mathfrak{p}, j} = \emptyset`$, as for $`p = 3, j = 1`$, then $`\mathrm{ph}_{\mathfrak{p}, j}^{\Pi_{17}}(J) = 1`$ and $`1 = 1 \cdot J^0`$ trivially).

For arbitrary $`n_{\mathfrak{p}, j} = |S_{\mathfrak{p}, j}|`$, we compute directly:

```math
J^{n_{\mathfrak{p}, j}} \mathrm{ph}_{\mathfrak{p}, j}^{\Pi_{17}}(J^{-1})
= \prod_{r \in S_{\mathfrak{p}, j}} (1 - r J)
= \left(\prod_{r \in S_{\mathfrak{p}, j}} (-r)\right) \prod_{r \in S_{\mathfrak{p}, j}} (J - r^{-1})
= \left(\prod_{r \in S_{\mathfrak{p}, j}} (-r)\right) \mathrm{ph}_{\mathfrak{p}, j}^{\Pi_{17}}(J),
```

using $`r \mapsto r^{-1}`$ being a bijection of $`S_{\mathfrak{p}, j}`$. Partition $`S_{\mathfrak{p}, j}`$ into orbits under $`r \mapsto r^{-1}`$:
- Each $`2`$-element orbit $`\{r, r^{-1}\}`$ ($`r \neq \pm 1`$) contributes $`(-r)(-r^{-1}) = +1`$ to the product.
- The only fixed points of $`r \mapsto r^{-1}`$ in $`\overline{\mathbb{F}}_p^\times`$ are $`+1`$ and $`-1`$. Since $`+1 \notin S_{\mathfrak{p}, j}`$, the only possible $`1`$-element orbit is $`\{-1\}`$, which contributes $`-(-1) = +1`$ to the product!

Therefore $`\prod_{r \in S_{\mathfrak{p}, j}} (-r) = +1`$, proving

```math
\mathrm{ph}_{\mathfrak{p}, j}^{\Pi_{17}}(J) = \mathrm{ph}_{\mathfrak{p}, j}^{\Pi_{17}}(J^{-1}) \cdot J^{n_{\mathfrak{p}, j}}.
```

**Part 3.** Since $`\mathrm{no}_{\mathfrak{p}}^{\Pi_{17}} = \mathop{\mathrm{lcm}}(\mathrm{ph}_{\mathfrak{p}, 1}^{\Pi_{17}}, \mathrm{ph}_{\mathfrak{p}, 2}^{\Pi_{17}})`$, $`\mathrm{sp}_{\mathfrak{p}}^{\Pi_{17}} = \gcd(\mathrm{ph}_{\mathfrak{p}, 1}^{\Pi_{17}}, \mathrm{ph}_{\mathfrak{p}, 2}^{\Pi_{17}})`$, and $`\mathrm{ss}_{\mathfrak{p}}^{\Pi_{17}}`$ equals $`\mathrm{no}_{\mathfrak{p}}^{\Pi_{17}}`$ (inert $`p`$) or $`\mathrm{sp}_{\mathfrak{p}}^{\Pi_{17}}`$ (split $`p`$) by Bachmat–Goren ([BG]), the root sets of $`\mathrm{no}_{\mathfrak{p}}^{\Pi_{17}}`$, $`\mathrm{sp}_{\mathfrak{p}}^{\Pi_{17}}`$, and $`\mathrm{ss}_{\mathfrak{p}}^{\Pi_{17}}`$ are $`S_{\mathfrak{p}, 1} \cup S_{\mathfrak{p}, 2}`$ and $`S_{\mathfrak{p}, 1} \cap S_{\mathfrak{p}, 2}`$, both of which are finite, disjoint from $`\{0, 1\}`$, and invariant under $`r \mapsto r^{-1}`$. By the exact same orbit-product argument, all three polynomials are self-reciprocal with sign $`+1`$, and supersingular points occur in reciprocal pairs $`\{J_0, J_0^{-1}\}`$. $`\square`$

---

## 4. Complete Proof of Theorem 2 ($`p = 31327`$)

We first give an elementary five-line proof that the Cartier–Manin entries satisfy the reduced Picard–Fuchs differential equations modulo every prime $`\mathfrak{p} \mid p`$ ($`p \ge 5, p \neq 17`$).

### Lemma 6 (Picard–Fuchs Differential Equations Modulo $`\mathfrak{p}`$)
For every rational prime $`p \ge 5`$, $`p \neq 17`$, and every prime ideal $`\mathfrak{p} \mid p`$ of $`\mathcal{O}_{17}`$,

```math
L_1\bigl(h_{\mathfrak{p}, 1}(t)\bigr) \equiv 0 \pmod{\mathfrak{p}} \qquad \text{and} \qquad L_2\bigl(h_{\mathfrak{p}, 2}(t)\bigr) \equiv 0 \pmod{\mathfrak{p}}.
```

*Proof.* By Lemma 3(1), all coefficients of $`L_1, L_2, Q_1, Q_2`$ lie in $`\mathcal{O}_{17}[2^{-1}][t, X]`$, so identity (7) reduces cleanly modulo $`\mathfrak{p}`$ for every odd prime $`p`$. Since $`p \ge 5`$, multiply (7) by $`f(X, t)^{\frac{p-5}{2}}`$ in $`(\mathcal{O}_{17}/\mathfrak{p})[t, X]`$. Because $`\frac{p-1}{2} \equiv -\frac{1}{2}`$, $`\frac{p-3}{2} \equiv -\frac{3}{2}`$, and $`\frac{p-1}{2}\frac{p-3}{2} \equiv \frac{3}{4} \pmod p`$, we have modulo $`\mathfrak{p}`$:

```math
\begin{aligned}
\partial_t\!\left(f^{\frac{p-1}{2}}\right) &\equiv -\tfrac{1}{2} f_t f \cdot f^{\frac{p-5}{2}}, \qquad
\partial_t^2\!\left(f^{\frac{p-1}{2}}\right) \equiv \bigl(\tfrac{3}{4} f_t^2 - \tfrac{1}{2} f f_{tt}\bigr) f^{\frac{p-5}{2}},
\\ \left(\frac{\partial Q_j}{\partial X} f - \frac{3}{2} Q_j f_X\right) f^{\frac{p-5}{2}} &\equiv \frac{\partial}{\partial X}\!\left(Q_j(X, t) \cdot f(X, t)^{\frac{p-3}{2}}\right).
\end{aligned}
```

Hence (7) multiplied by $`f^{\frac{p-5}{2}}`$ becomes the exact identity in $`(\mathcal{O}_{17}/\mathfrak{p})[t, X]`$:

```math
L_j\!\left(X^{j-1}\, f(X, t)^{\frac{p-1}{2}}\right) \equiv \frac{\partial}{\partial X}\!\left(Q_j(X, t) \cdot f(X, t)^{\frac{p-3}{2}}\right) \pmod{\mathfrak{p}} \qquad (j = 1, 2).
```

In characteristic $`p`$, the $`X`$-derivative of any polynomial has zero coefficient at every exponent $`X^{mp - 1}`$ ($`m \ge 1`$). Extracting the coefficient of $`X^{mp - 1}`$ for $`m \in \{1, 2\}`$ yields

```math
L_1(c_{p-1}) \equiv L_1(c_{2p-1}) \equiv 0 \pmod{\mathfrak{p}}, \qquad L_2(c_{p-2}) \equiv L_2(c_{2p-2}) \equiv 0 \pmod{\mathfrak{p}},
```

which gives $`L_j(h_{\mathfrak{p}, j}) \equiv 0 \pmod{\mathfrak{p}}`$ in both the split and inert cases. $`\square`$

*(For $`p = 3`$, one checks directly that $`h_{(3), 1} = 1`$ and $`h_{(3), 2} = 1 + (2+\alpha)(t+t^2+t^3) + t^4`$ also satisfy $`L_1(h_{(3), 1}) \equiv 0`$ and $`L_2(h_{(3), 2}) \equiv 0 \pmod 3`$.)*

### Proof of Theorem 2
Take $`p = 31327`$. Since $`p`$ is prime and $`29522^2 \equiv 17 \pmod{31327}`$, $`p`$ splits in $`\mathcal{O}_{17}`$ as $`(p) = \mathfrak{p}_1 \mathfrak{p}_2`$, with $`\alpha \equiv \frac{1 + 29522}{2} \equiv 30425 \pmod{\mathfrak{p}_1}`$ and $`\alpha \equiv \frac{1 - 29522}{2} \equiv 903 \pmod{\mathfrak{p}_2}`$.

For either $`\mathfrak{p} \in \{\mathfrak{p}_1, \mathfrak{p}_2\}`$, Theorem 1(1) shows that $`h_{\mathfrak{p}, 2}(t) = c_{2p-2}(t) \in \mathbb{F}_p[t]`$ has exact degree $`d_{p, 2} = \frac{p-1}{2} = 15663 < p`$ and is non-vanishing at all four finite cusps $`\{0, 1, \bar{t}_1, \bar{t}_1^{-1}\}`$. By Lemma 6, $`h_{\mathfrak{p}, 2}(t)`$ satisfies the second-order ODE

```math
S(t) P_{\mathrm{app}}(t)\, h''_{\mathfrak{p}, 2}(t) + A_{2, 1}(t)\, h'_{\mathfrak{p}, 2}(t) + A_{2, 0}(t)\, h_{\mathfrak{p}, 2}(t) \equiv 0 \pmod{\mathfrak{p}}.
```

At any point $`t_0 \in \overline{\mathbb{F}}_p`$ where $`S(t_0) P_{\mathrm{app}}(t_0) \neq 0`$, if $`h_{\mathfrak{p}, 2}(t_0) = h'_{\mathfrak{p}, 2}(t_0) = 0`$, then repeated differentiation of the ODE yields $`h_{\mathfrak{p}, 2}^{(k)}(t_0) = 0`$ for every $`k = 0, 1, \dots, p - 1`$ (since $`S(t_0) P_{\mathrm{app}}(t_0) \neq 0`$ and $`k! \not\equiv 0 \pmod p`$), forcing $`(t - t_0)^p \mid h_{\mathfrak{p}, 2}(t)`$ — impossible because $`h_{\mathfrak{p}, 2} \neq 0`$ and $`\deg h_{\mathfrak{p}, 2} = 15663 < 31327`$. Since $`h_{\mathfrak{p}, 2}`$ does not vanish at any root of $`S(t) = 0`$, **every repeated root of $`h_{\mathfrak{p}, 2}(t)`$ in $`\overline{\mathbb{F}}_p`$ must be a root of* $`P_{\mathrm{app}}(t) = 0`$*.

We now evaluate $`P_{\mathrm{app}}(t) = t^2 + \frac{116 - 95\alpha}{64} t + 1`$ and $`h_{\mathfrak{p}, 2}(t)`$ at both primes above $`31327`$ (independently certified by direct binary polynomial exponentiation of $`f(X, t)^{15663}`$ in `verify.py`):

1. **At $`\mathfrak{p}_1`$ ($`\alpha \equiv 30425 \pmod{31327}`$):**
   We have $`\mu \equiv 23857 \pmod{31327}`$, $`\mathop{\mathrm{disc}}(P_{\mathrm{app}}) \equiv 7509 \equiv 4208^2 \pmod{31327}`$, and
   

```math
P_{\mathrm{app}}(t) \equiv (t - 5839)(t - 1631) \pmod{\mathfrak{p}_1}, \qquad 5839 \cdot 1631 \equiv 1 \pmod{31327}.
```

   Direct evaluation of $`f(X, t)^{15663}`$ and its first two $`t`$-derivatives modulo $`31327`$ gives:
   - at $`t = 5839`$: $`h_{\mathfrak{p}_1, 2}(5839) = 0`$, $`h'_{\mathfrak{p}_1, 2}(5839) = 0`$, $`\frac{1}{2} h''_{\mathfrak{p}_1, 2}(5839) = 12487 \neq 0`$;
   - at $`t = 1631`$: $`h_{\mathfrak{p}_1, 2}(1631) = 0`$, $`h'_{\mathfrak{p}_1, 2}(1631) = 0`$, $`\frac{1}{2} h''_{\mathfrak{p}_1, 2}(1631) = 16922 \neq 0`$.
   (At both points $`h_{\mathfrak{p}_1, 1}(t) = 0`$ with $`h'_{\mathfrak{p}_1, 1}(5839) = 23154 \neq 0`$ and $`h'_{\mathfrak{p}_1, 1}(1631) = 7484 \neq 0`$, so both fibers are superspecial.)
   Thus $`h_{\mathfrak{p}_1, 2}(t)`$ has exact multiplicity $`2`$ at both $`5839`$ and $`1631`$, and multiplicity $`1`$ at all other roots. By Theorem 1(2),
   

```math
\deg_J\!\bigl(\mathrm{ph}_{\mathfrak{p}_1, 2}^{\Pi_{17}}(J)\bigr) = \deg(h_{\mathfrak{p}_1, 2}) - 2 = 15663 - 2 = 15661.
```

2. **At $`\mathfrak{p}_2`$ ($`\alpha \equiv 903 \pmod{31327}`$):**
   We have $`\mu \equiv 27541 \pmod{31327}`$ and $`\mathop{\mathrm{disc}}(P_{\mathrm{app}}) \equiv 17353`$, which is a quadratic non-residue modulo $`31327`$ ($`17353^{15663} \equiv -1 \pmod{31327}`$), so $`P_{\mathrm{app}}(t)`$ is irreducible over $`\mathbb{F}_{31327}`$. Working directly in $`\mathbb{F}_{31327^2} = \mathbb{F}_{31327}[u]/(u^2 + 27541 u + 1)`$, direct binary exponentiation of $`f(X, u)^{15663}`$ gives
   

```math
h_{\mathfrak{p}_2, 2}(u) = 27968 + 4319 u \neq 0 \quad \text{in } \mathbb{F}_{31327^2}.
```

   By Frobenius conjugacy, $`h_{\mathfrak{p}_2, 2}`$ vanishes at neither root of $`P_{\mathrm{app}}`$ in $`\mathbb{F}_{31327^2}`$. Thus $`h_{\mathfrak{p}_2, 2}`$ is squarefree, and
   

```math
\deg_J\!\bigl(\mathrm{ph}_{\mathfrak{p}_2, 2}^{\Pi_{17}}(J)\bigr) = \deg(h_{\mathfrak{p}_2, 2}) = 15663. \qquad \square
```

---

## 5. Independent Exact Computational Verification

The companion script `verify.py` (using only Python's standard library exact integer/rational arithmetic) independently verifies from the raw curve equation (1):
1. All exact polynomial identities in Lemma 1 (discriminant factorization, cusp norms, cusp nodal factorizations) and Lemma 2(1) ($`f(tX, t) = t^5 f(X, t^{-1})`$).
2. Both symbolic Picard–Fuchs exact-form identities (7) in $`\mathcal{O}_{17}[2^{-1}][t, X]`$ (Lemma 3), the $`4 \times 4`$ determinant at $`t = -1`$, all properties of $`P_{\mathrm{app}}`$ (Lemma 4), and exact agreement of $`\Phi_1(J), \Phi_2(J)`$ and Atkin polynomials $`A_{j, 1..3}(J)`$ with Section 5.3 of arXiv:2601.16944.
3. The full $`2 \times 2`$ Cartier–Manin matrix $`M(t)`$ directly from $`f(X, t)^{\frac{p-1}{2}}`$ for all $`15`$ primes $`p \in [3, 59] \setminus \{17\}`$ ($`21`$ prime ideals $`\mathfrak{p} \mid p`$), confirming diagonal/anti-diagonal structure, exact cusp determinants (5), exact degrees $`d_{p,j}`$, self-reciprocity, Lemma 6 ($`L_j(h_{\mathfrak{p}, j}) \equiv 0 \pmod{\mathfrak{p}}`$ for $`p \le 43`$), and exact agreement with the explicit polynomials given in arXiv:2601.16944 for $`p = 3`$ and $`p = 5`$.
4. Direct binary polynomial exponentiation of $`f(X, t)^{15663}`$ at $`p = 31327`$ for both $`\mathfrak{p}_1`$ ($`t = 5839, 1631`$, including first and second $`t`$-derivatives) and $`\mathfrak{p}_2`$ (in $`\mathbb{F}_{31327^2}`$), certifying Theorem 2.
