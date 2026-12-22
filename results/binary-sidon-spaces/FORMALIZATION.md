# Lean formalization of the binary Sidon space theorem and its cyclic codes

Two modules cover this result. [`BinarySidonSpaces.lean`](../../lean/Conjectures/BinarySidonSpaces.lean) proves that $`\mathbb F_{2^{2k}}`$ has no binary Sidon space of dimension $`k`$ for $`k\ge4`$. [`BinarySidonCyclicCodes.lean`](../../lean/Conjectures/BinarySidonCyclicCodes.lean) imports it and proves the statements about cyclic codes and small dimensions in Section 5 of [the written proof](PROOF.md).

## The nonexistence theorem

The final statement is `BinarySidonSpaces.no_binary_sidon_space`. For every $`k\ge4`$ and every $`\mathbb F_2`$-subspace $`V`$ of dimension $`k`$ in `GaloisField 2 (2 * k)`, a model of $`\mathbb F_{2^{2k}}`$, it gives an element $`t\notin\{0,1\}`$ with $`\dim_{\mathbb F_2}(V\cap tV)\ge2`$. So $`V`$ is not a Sidon space. Here $`tV`$ is Mathlib's pointwise action `t • V` on `Submodule (ZMod 2) _`, and the dimension is `Module.finrank (ZMod 2)` of the infimum `V ⊓ t • V`.

**Lean excerpt**

```lean
theorem no_binary_sidon_space (k : ℕ) (hk : 4 ≤ k)
    (V : Submodule (ZMod 2) (GaloisField 2 (2 * k))) (hV : Module.finrank (ZMod 2) V = k) :
    ∃ t : GaloisField 2 (2 * k), t ≠ 0 ∧ t ≠ 1 ∧
      2 ≤ Module.finrank (ZMod 2) ↥(V ⊓ t • V)
```

The general form `BinarySidonSpaces.exists_large_intersection` proves the same conclusion for any finite field `E` of characteristic two with $`2^{2k}`$ elements and an `Algebra (ZMod 2) E` structure. The Galois field theorem only supplies the cardinality through `GaloisField.card`.

The module follows Sections 1 to 4 of the written proof for every $`k\ge4`$, with no hypothesis standing in for a step.

- `sidonRatio_of_finrank` turns the negated conclusion into the ratio property `SidonRatio V`: distinct ordered pairs of distinct nonzero vectors have distinct quotients.
- `card_Ms` counts the missing ratios: $`\lvert M\rvert=3q-4`$, where $`q=2^k`$.
- `P_eq_zero_of_wt` and `sum_pow_subspace_eq_zero` give the power-sum vanishing. The binary digits of an exponent are handled as finite sets (`bits`, `bs`), and Lucas's theorem modulo two appears as `coeff_X_add_one_pow_bs`.
- `Setup.key` proves $`c=p_{q-1}\ne0`$ and the polynomial identity $`J\cdot S_1=c\,(X^N-1)(X^q+1)`$, where $`N=\lvert E\rvert-1`$ and $`S_1=\sum_{0\le j\lt N-q+2} p_{q-1+j}X^j`$ is the truncated power-sum polynomial (so $`S_1/c`$ is a truncation of the written proof's normalized series $`U`$, and the identity holds exactly, not only modulo a power of $`X`$). `Setup.J_eq` and `Setup.G_eq` give the reciprocal splitting of $`J=(X+1)^2F`$ and the explicit form of $`G=X^2J`$.
- `Setup.b_mid`, `Setup.trans_q`, `Setup.d_eq`, `Setup.d_ne_zero` and `Setup.b_frob` prove the coefficient relations from translation. These are $`b_i=0`$ for $`2\le i\le k-2`$, $`b_0=b^2`$, $`d=b_1=1+b+b^2\ne0`$ and $`b^q=b`$.
- `Setup.eval_Gp` and `Tf_frob` show that every square root $`x`$ of an element of $`M\cup\{1\}`$ satisfies $`T(x,x^q)=T(x^q,x)=0`$.
- `Nm` is the $`10\times10`$ resultant matrix with its first two columns divided by $`X^2`$. `det_Nm_props` and `eval_det_Nm` prove that its determinant has degree at most 44, that the coefficient of $`X^{44}`$ is $`d^6`$, and that the determinant vanishes at each such $`x`$.
- `Setup.false` concludes the proof. The $`3q-3\ge45`$ distinct roots exceed the degree bound.

The determinants of the polynomial matrices are wrapped in the opaque definitions `DN` and `DA` (`irreducible_def`). This stops the kernel from unfolding a determinant of order ten over a polynomial ring when it compares instance paths. It changes no statement.

## Cyclic codes

The second module uses the namespace `BinarySidonCyclicCodes`. Its main theorems concern a field `E` with an `Algebra (ZMod 2) E` structure and assume `Nat.card E = 2 ^ (2 * k)`. This makes `E` finite and excludes $`k=0`$. In the excerpts `finrank` is `Module.finrank`.

The definitions are as follows. The lemmas named with them hold for every finite `E`.

- `subspaceDist U W` is $`\dim(U+W)-\dim(U\cap W)`$. `subspaceDist_eq` proves that it equals $`2k-2\dim(U\cap W)`$ when $`U`$ and $`W`$ have dimension $`k`$.
- `IsCyclicCode k C` says that $`C`$ is a nonempty set of $`k`$-dimensional subspaces of $`E`$ and that $`aV\in C`$ for every $`V\in C`$ and every nonzero $`a\in E`$. `isCyclicCode_iff_generator` proves that it is enough to require this for one generator $`a`$ of the group $`E^\times`$.
- `MulAction.orbit Eˣ V` is Mathlib's orbit of $`V`$ under $`E^\times`$. By `mem_orbit_iff` its members are the scalar copies $`aV`$ with $`a\ne0`$.
- `minDist C` is the least distance between two distinct members of $`C`$, with the value $`0`$ if there are no two distinct members. When there are, `le_minDist_iff` proves that $`d`$ is at most `minDist C` exactly when any two distinct members have distance at least $`d`$.
- `subfieldSpace K` is a subfield $`K`$ of $`E`$ regarded as an $`\mathbb F_2`$-subspace.
- `IsSidonSpace V` says that $`ab=cd`$ with nonzero $`a,b,c,d\in V`$ implies $`\{a,b\}=\{c,d\}`$. `isSidonSpace_iff` proves that this is equivalent to $`\dim(V\cap tV)\le1`$ for every $`t\notin\{0,1\}`$.

### Cyclic codes with distance at least 2k − 2

Let $`k\ge4`$ and let $`K`$ be the subfield of $`E`$ with $`2^k`$ elements. A set $`C`$ of subspaces is a cyclic code of $`k`$-dimensional subspaces whose distinct members have distance at least $`2k-2`$ if and only if it is the subfield spread, the set of all scalar copies of $`K`$.

**Lean excerpt**

```lean
theorem cyclicCode_iff_spread {k : ℕ} (hk : 4 ≤ k) (hE : Nat.card E = 2 ^ (2 * k))
    {K : Subfield E} (hK : Nat.card K = 2 ^ k) (C : Set (Submodule (ZMod 2) E)) :
    (IsCyclicCode k C ∧ C.Pairwise fun U W => 2 * k - 2 ≤ subspaceDist U W) ↔
      C = MulAction.orbit Eˣ (subfieldSpace K)
```

`existsUnique_subfield` proves that $`E`$ has exactly one subfield with $`2^k`$ elements, and `ncard_spread` that this subfield has exactly $`2^k+1`$ scalar copies. So there is exactly one such code (`existsUnique_cyclicCode`), and the largest size is exactly $`2^k+1`$ (`isGreatest_ncard_cyclicCode`). Two distinct copies have distance $`2k`$ (`subspaceDist_spread`), and every nonzero element of $`E`$ lies in exactly one copy (`existsUnique_mem_spread`).

### Orbits of full length

Let $`k\ge4`$. Among the $`k`$-dimensional subspaces of $`E`$ whose orbit has $`2^{2k}-1`$ members, the largest minimum distance of the orbit is exactly $`2k-4`$.

**Lean excerpt**

```lean
theorem isGreatest_minDist_orbit {k : ℕ} (hk : 4 ≤ k) (hE : Nat.card E = 2 ^ (2 * k)) :
    IsGreatest {d | ∃ V : Submodule (ZMod 2) E, finrank (ZMod 2) V = k ∧
      (MulAction.orbit Eˣ V).ncard = 2 ^ (2 * k) - 1 ∧ minDist (MulAction.orbit Eˣ V) = d}
      (2 * k - 4)
```

`minDist_orbit_le` proves the upper bound for every such subspace. With $`K`$ as above and any $`g\in E\setminus K`$, the subspace $`\{u+gu^2:u\in K\}`$ attains it. This is `quadSpace K g`, and the proof is in `orbit_quadSpace` and `minDist_orbit_quadSpace`.

### Small dimensions

A $`k`$-dimensional subspace $`V`$ of $`E`$ with $`\dim(V\cap tV)\le1`$ for every $`t\notin\{0,1\}`$ exists if and only if $`k\le3`$.

**Lean excerpt**

```lean
theorem exists_finrank_inf_le_one_iff {k : ℕ} (hE : Nat.card E = 2 ^ (2 * k)) :
    (∃ V : Submodule (ZMod 2) E, finrank (ZMod 2) V = k ∧
      ∀ t : E, t ≠ 0 → t ≠ 1 → finrank (ZMod 2) ↥(V ⊓ t • V) ≤ 1) ↔ k ≤ 3
```

`exists_isSidonSpace_iff` is the same statement with `IsSidonSpace V`, and `not_isSidonSpace` is its part for $`k\ge4`$. The examples are those of the written proof. For $`k=2`$ the example is the span of $`1,\alpha`$ with $`\alpha^4=\alpha+1`$ (`sidonSpace_two`). For $`k=3`$ it is the span of $`1,\alpha,\alpha^4`$ with $`\alpha^6=\alpha+1`$ (`sidonSpace_three`). `exists_orbit_of_le_three` proves that for $`k=2`$ and $`k=3`$ some orbit of a $`k`$-dimensional subspace has $`2^{2k}-1`$ members, any two of them at distance at least $`2k-2`$. So neither `cyclicCode_iff_spread` nor `isGreatest_minDist_orbit` extends to $`k=2`$ or $`k=3`$.

### The Galois field

`galoisField_cyclicCode`, `galoisField_isGreatest_ncard_cyclicCode` and `galoisField_isGreatest_minDist_orbit` state the results for $`k\ge4`$ in `GaloisField 2 (2 * k)`. `galoisField_exists_isSidonSpace_iff` and `galoisField_exists_finrank_inf_le_one_iff` do the same for the small dimensions and assume $`k\ne0`$.

### Differences from the written proof

For the uniqueness of the code, Section 5 uses the field of scalars that preserve a member and counts disjoint scalar copies. The Lean proof takes a member $`W`$ that contains $`1`$, which exists because every member can be divided by one of its nonzero elements. The nonexistence theorem gives $`t\notin\{0,1\}`$ with $`\dim(W\cap tW)\ge2`$. The distance condition then forces $`tW=W`$, so $`t\in W`$. For every nonzero $`x\in W`$ the distinct nonzero elements $`x`$ and $`tx`$ lie in $`W\cap xW`$, so $`xW=W`$ as well. Hence $`W`$ is closed under multiplication (`mul_mem_of_mem_code`) and is the subfield with $`2^k`$ elements.

For the small examples, Section 5 counts the differences of the exponents. The Lean proof shows that $`\alpha`$ has multiplicative order $`15`$ or $`63`$ (`orderOf_eq_fifteen`, `orderOf_eq_sixtythree`) and that every nonzero element of the two spans is a power of $`\alpha`$ with an exponent listed in Section 5 (`exists_exponent_two`, `exists_exponent_three`). It checks by `decide` that the sum of two listed exponents modulo $`15`$ or $`63`$ determines the unordered pair, and `isSidonSpace_of_exponents` turns this into the Sidon property.

## Coverage and checks

The two modules cover the nonexistence theorem, both rows of the table on the [landing page](README.md) and the statements of Section 5. No hypothesis stands in for a step of a proof. The remark on Erdős 44 and the comparison with the literature are not formalized.

`lake build Conjectures.BinarySidonCyclicCodes`, which also builds the first module, succeeds under the pinned toolchain. Both files compile with `-DwarningAsError=true`. They contain no `sorry`, `admit`, `native_decide` or custom axiom. `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` for every theorem named on this page. A replay of both modules through the kernel with `scripts/replay_lean.py --root Conjectures.BinarySidonCyclicCodes` also passes.
