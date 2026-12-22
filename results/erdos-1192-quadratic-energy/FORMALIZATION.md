# Lean formalization of the polynomial graph theorem

The target is the Theorem in [PROOF.md](PROOF.md), both parts, with the cubic refinement, its consequence for bounded unions of colors and the digit-encoding remark of Section 5. The signed-translates theorem in [SIGNED.md](SIGNED.md) is not formalized, so the coverage of this result directory is partial. All declarations are in namespace `Erdos1192QuadraticEnergy`. The main file [Erdos1192QuadraticEnergy.lean](../../lean/Conjectures/Erdos1192QuadraticEnergy.lean) imports the supporting files in [Erdos1192QuadraticEnergy/](../../lean/Conjectures/Erdos1192QuadraticEnergy/). Every listed theorem depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`. No `sorry` and no `native_decide` appear.

## Definitions

- `energy r B` is the number of ordered pairs $`(u,v)\in B^r\times B^r`$ with $`u_1+\dots+u_r=v_1+\dots+v_r`$, for a finite set $`B`$ in any additive commutative monoid. This is $`E_r(B)`$ counted with repetitions.
- `sumset r T` is the $`r`$-fold sumset $`rT`$.
- `kk r d` is $`k=\min(d,r-1)`$, and `delta r d` is $`\delta=k(r-1)-k(k+1)/2`$ in natural-number arithmetic. The division is exact.
- `graphSet Q0 f` is the finite set $`\{(x,Q_0(x),f(x)) : x\in\mathbb F_p^d\}`$ in $`\mathbb F_p^d\times\mathbb F_p^{b}\times\mathbb F_p^h`$. The coordinates are Mathlib `MvPolynomial`s evaluated with `MvPolynomial.eval`, and degrees are `MvPolynomial.totalDegree`. The field is `ZMod p` for a prime `p`.

## Theorems

**Part 1, lower bound** (`energy_lower_bound`). For every $`r\ge 3`$, every $`d`$ and every $`c\gt 0`$ there is $`C\gt 0`$ such that the following holds for every prime $`p\gt r`$, every ambient dimension $`m`$ and every $`h`$. Let $`Q`$ be $`m`$ polynomials in $`d`$ variables over $`\mathbb F_p`$ of total degree at most two. Let $`T,B\subseteq\mathbb F_p^m`$ with $`|rT|\le p^h`$, and suppose $`B`$ contains at least $`cp^d`$ points of the form $`Q(x)+e`$ with $`e\in T`$. Then

```math
E_r(B)\ge C\,p^{rd}\bigl(1+p^{\delta-h}\bigr).
```

The exponent $`\delta-h`$ is an integer power. The constant is $`C=\min(c^r,c^{2r}/2^d)/2`$. The statement allows any $`m`$ and any $`h`$, so it contains the case $`G=\mathbb F_p^{rd}`$ and $`0\le h\le (r-1)d`$ of the written theorem.

**Lower bound for graphs** (`graph_energy_lower`). For every graph $`\{(x,Q_0(x),f(x))\}`$ with $`Q_0`$ of total degree at most two and an arbitrary map $`f:\mathbb F_p^d\to\mathbb F_p^h`$, the same bound holds with $`C`$ depending only on $`r`$ and $`d`$. The proof embeds the graph in $`\mathbb F_p^{d+b+h}`$ by an injective additive map. It then applies part 1 with $`c=1`$ and with the coordinate subspace $`0\times 0\times\mathbb F_p^h`$ as error set.

**Part 2, matching graphs of degree at most r** (`graph_energy_upper`). For every $`r\ge 3`$ and $`d`$ there is $`K\gt 0`$ such that for every prime $`p\gt r`$ and every $`h\le (r-1)d`$ there are polynomials $`Q_0`$ ($`(r-1)d-h`$ of them, total degree at most two) and $`f`$ ($`h`$ of them, total degree at most $`r`$) with

```math
E_r\bigl(\{(x,Q_0(x),f(x))\}\bigr)\le K\,p^{rd}\bigl(1+p^{\delta-h}\bigr).
```

The constant is $`K=1+r^r+(d+1)4^d`$.

**Cubic refinement** (`graph_energy_upper_cubic`). If also $`2r\le d+4`$, that is $`d\ge 2r-4`$, the $`h`$ coordinates of $`f`$ can be taken of total degree at most three. The constant is $`K=1+16^r(2r)!+(d+1)4^d`$.

**Sharp threshold** (`graph_threshold_sharp`, `graph_threshold_sharp_cubic`). These combine both bounds. There are $`C,K\gt 0`$ depending only on $`r`$ and $`d`$ such that for every prime $`p\gt r`$ and every $`h\le (r-1)d`$ some graph of exactly $`p^d`$ points, with coordinates of degree at most $`r`$ (resp. three when $`d\ge 2r-4`$), satisfies

```math
C\,p^{rd}\bigl(1+p^{\delta-h}\bigr)\le E_r(B)\le K\,p^{rd}\bigl(1+p^{\delta-h}\bigr).
```

**Lean excerpt**

```lean
theorem graph_threshold_sharp_cubic (r d : ℕ) (hr : 3 ≤ r) (hd : 2 * r ≤ d + 4) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ (p : ℕ) [Fact p.Prime], r < p → ∀ h ≤ (r - 1) * d,
      ∃ (Q0 : Fin ((r - 1) * d - h) → MvPolynomial (Fin d) (ZMod p))
        (f : Fin h → MvPolynomial (Fin d) (ZMod p)),
        (∀ j, (Q0 j).totalDegree ≤ 2) ∧ (∀ j, (f j).totalDegree ≤ 3) ∧
        #(graphSet Q0 f) = p ^ d ∧
        C * (p : ℝ) ^ (r * d) * (1 + (p : ℝ) ^ ((delta r d : ℤ) - h)) ≤ energy r (graphSet Q0 f) ∧
        (energy r (graphSet Q0 f) : ℝ) ≤
          K * (p : ℝ) ^ (r * d) * (1 + (p : ℝ) ^ ((delta r d : ℤ) - h))
```

**Exact threshold** (`delta_le_of_bounded_energy`, `energy_threshold_iff`, `energy_threshold_iff_cubic`). Fix $`r\ge 3`$, $`d`$ and $`h\le (r-1)d`$. Graphs with $`(r-1)d-h`$ coordinates of degree at most two and $`h`$ coordinates of degree at most $`r`$ can satisfy $`E_r\le Kp^{rd}`$ for all primes $`p\gt r`$, with one constant $`K`$, if and only if $`h\ge\delta`$. The cubic version has degree at most three and assumes $`d\ge 2r-4`$. The necessity statement `delta_le_of_bounded_energy` is stronger. It allows any number of quadratic coordinates and $`h`$ arbitrary functions, and it only needs the energy bound for arbitrarily large primes.

**Bounded unions** (`energy_lower_bound_union`). Part 1 holds when each of the $`cp^d`$ points of $`B`$ has the form $`Q_i(x)+e`$ with $`e\in T_i`$ for one of $`s`$ colors $`i`$. Each $`Q_i`$ has degree at most two and each $`|rT_i|\le p^h`$. The constant depends only on $`r`$, $`d`$, $`s`$ and $`c`$.

**Digit encoding** (`energy_le_digit_energy`, `digit_energy_lower_bound`, `digit_energy_lower_bound_int`, `digit_energy_lower_bound_zmod`). `digitEncode v` is the integer $`\sum_j v_jp^j`$ with digits $`v_j\in[0,p-1]`$. Encoding a set $`B\subseteq\mathbb F_p^m`$ in the integers or modulo $`p^m`$ gives energy at least $`r^{-m}E_r(B)`$. Consequently every finite set of integers, or of residues modulo $`p^m`$, that contains the encoded points satisfies the lower bound for bounded unions. The constant then depends on $`m`$ as well. The written remark is the case $`m=rd`$.

## How the proof is organized

- [Basic.lean](../../lean/Conjectures/Erdos1192QuadraticEnergy/Basic.lean): the definitions and the Cauchy–Schwarz bound $`|S|^2\le |\phi(S)|\cdot\#\{\text{collisions}\}`$.
- [LowerBound.lean](../../lean/Conjectures/Erdos1192QuadraticEnergy/LowerBound.lean): first and second moments, the centred second moment spanned by at most $`r-1`$ columns, the count of its possible values and part 1.
- [Newton.lean](../../lean/Conjectures/Erdos1192QuadraticEnergy/Newton.lean): Newton's identities over `MvPolynomial`. Pairs of $`r`$-tuples agreeing on all moments of degree at most $`r`$ are rearrangements, so there are at most $`r^r p^{rd}`$ of them. The written proof gives $`r!`$; the Lean bound $`r^r`$ is weaker but still a constant.
- [Iso.lean](../../lean/Conjectures/Erdos1192QuadraticEnergy/Iso.lean) and [VBound.lean](../../lean/Conjectures/Erdos1192QuadraticEnergy/VBound.lean): totally isotropic tuples for the form $`\varphi\oplus-\varphi`$ and the count $`V_2\le (d+1)4^d p^{rd+\delta}`$ of pairs with equal first and second moments.
- [Construction.lean](../../lean/Conjectures/Erdos1192QuadraticEnergy/Construction.lean) and [Upper.lean](../../lean/Conjectures/Erdos1192QuadraticEnergy/Upper.lean): the averaging argument of Section 4 over uniform quadratic coefficients and uniform coefficients on all monomials of degree at most $`s`$. Some choice of coefficients meets the average.
- [Cubic.lean](../../lean/Conjectures/Erdos1192QuadraticEnergy/Cubic.lean): the frame count (2) for $`s=3`$, `card_momentsAgree_three_le`. When $`d\ge 2r-4`$, at most $`16^r(2r)!\,|F|^{rd}`$ pairs agree on all monomials of degree at most three. The second frame is recovered by an elementary argument with dual coordinate functionals in place of the common eigenlines of the written proof. Two independent families with equal signed cubic moments, the same span and first coordinate 1 are rearrangements (`perm_of_cubic`).

- [Encoding.lean](../../lean/Conjectures/Erdos1192QuadraticEnergy/Encoding.lean): monotonicity of energy (`energy_mono`), the reduction of a union to a largest color, and Cauchy–Schwarz inside each vector fiber for the digit encoding.

## Modelling choices

- The graphs of part 2 live in $`\mathbb F_p^d\times\mathbb F_p^{(r-1)d-h}\times\mathbb F_p^h`$, a group isomorphic to $`\mathbb F_p^{rd}`$. Energy is invariant under injective additive maps (`energy_image_hom`).
- The random quadratic coordinates are linear forms in all entries of $`xx^{\mathsf T}`$ rather than its upper triangle. The resulting family of quadratic polynomials is the same.
- Sums of $`r`$-fold collisions are counted as ordered pairs of $`r`$-tuples with repetitions, as in the written theorem.

## Not covered

- The theorem on signed translates in [SIGNED.md](SIGNED.md) is not formalized.
- The encoded sets in the digit-encoding theorems must contain the unshifted encoded points. Further translates may be added freely, but a set containing only a shifted copy is not treated separately.
- The remark in Section 4 on positive-proportion coverage at $`h=\delta`$ is not stated in Lean.

[Lean source](../../lean/Conjectures/Erdos1192QuadraticEnergy.lean)
