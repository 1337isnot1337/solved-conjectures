# Lean formalization

**The main theorem is formalized unconditionally.** The [written result](proof.md) states that a perfect difference set exists with $`a_n\ll n^{2.9999}`$. The Lean theorem `erdos1194_exponent_2_9999` proves this statement with the exponent $`2.9999`$, with uniqueness of the representation and the bound on the larger endpoint explicit, and with no hypotheses. It uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. The random choices of the written proof are replaced by finite counting, and the random fields, isomorphisms and row lists of [codes.md](codes.md) by fixed polynomial projections (see below). The density consequence of [density.md](density.md) is not formalized.

**Lean excerpt**

```lean
theorem erdos1194_exponent_2_9999 :
    ∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧
      (∀ n : ℕ, 0 < n → ∃! ab : ℕ × ℕ, ab.1 ∈ A ∧ ab.2 ∈ A ∧ (ab.1 : ℤ) - ab.2 = n) ∧
      ∃ C : ℝ, ∀ n : ℕ, 0 < n → ∀ a ∈ A, ∀ b ∈ A, (a : ℤ) - b = n →
        (a : ℝ) ≤ C * (n : ℝ) ^ (2.9999 : ℝ)
```

In words: there is a set $`A`$ of positive integers such that every $`n\ge1`$ has exactly one representation $`n=a-b`$ with $`a,b\in A`$, and a real constant $`C`$ such that $`a\le Cn^{2.9999}`$ whenever $`a,b\in A`$ and $`a-b=n\ge1`$. The proof is in [Construct.lean](../../lean/Conjectures/Erdos1194PerfectDifferences/Construct.lean). It picks a prime $`q\ge2^{10^9}`$, sets $`p=9q`$ and $`M=20000`$, and applies `exists_perfect_of_primary` (below) to the family `primaryOf hq : Primary (9 * q) 20000 k0s`.

Lean sources (namespace `Erdos1194PerfectDifferences`):

- [Erdos1194PerfectDifferences.lean](../../lean/Conjectures/Erdos1194PerfectDifferences.lean), the root file, which imports all parts;
- [Construct.lean](../../lean/Conjectures/Erdos1194PerfectDifferences/Construct.lean): the kept labels, the `Primary` family `primaryOf` and the main theorem;
- [Good.lean](../../lean/Conjectures/Erdos1194PerfectDifferences/Good.lean), [Short.lean](../../lean/Conjectures/Erdos1194PerfectDifferences/Short.lean), [FarFwd.lean](../../lean/Conjectures/Erdos1194PerfectDifferences/FarFwd.lean): the choice of the free digits level by level and the counts it needs;
- [Reduction.lean](../../lean/Conjectures/Erdos1194PerfectDifferences/Reduction.lean): the stage conventions, the separation lemma and the selection of proof.md §§2 and 5, the greedy replacement step and the counting inequality of proof.md §4;
- [Assembly.lean](../../lean/Conjectures/Erdos1194PerfectDifferences/Assembly.lean): the replacement recursion, the assembly of all stages, the coverage of every label and the reduction `exists_perfect_of_primary`;
- [Count.lean](../../lean/Conjectures/Erdos1194PerfectDifferences/Count.lean), [Digits.lean](../../lean/Conjectures/Erdos1194PerfectDifferences/Digits.lean), [Schedule.lean](../../lean/Conjectures/Erdos1194PerfectDifferences/Schedule.lean) and the files listed under the components below;
- [CloseLevels.lean](../../lean/Conjectures/Erdos1194PerfectDifferences/CloseLevels.lean): the codes of proof.md §2, digit separation and the balanced-digit low parts (`sidonCode_add_eq_add`, `four_endpoint_digits_eq`, `two_mul_lowPart`, `lowPart_one_sub_lowPart_neg_one`, `signed_digits_of_lowPart_eq` and their helpers), which the main proof uses, and the abstract tests and close-level algebra of codes.md with random fields (`close_levels_core`, `close_levels_no_repeated_difference`, `high_part_injective`), which it does not use.

## The reduction to the primary construction lemma

`exists_perfect_of_primary` assumes that $`p`$ is odd with $`p\ge 2^{400000}`$, that $`M\ge 20000`$, that the largest stage code satisfies $`8v_{2M}\lt p`$ (`sidonCode`, proof.md §2), and that `P : Primary p M k₀`. It concludes that there is a set $`A`$ of positive integers such that every $`n\ge1`$ has exactly one representation $`n=a-b`$ with $`a,b\in A`$, and a real constant $`C`$ with $`a\le Cn^{2.9999}`$ for every such representation. The parameters $`p`$ and $`M`$ are explicit; no randomness and no external theorem is used.

**Lean excerpt**

```lean
theorem exists_perfect_of_primary {p M k0 : ℕ} (hp : 2 ^ 400000 ≤ p) (hodd : Odd p)
    (hM : 20000 ≤ M) (hcode : 8 * sidonCode (2 * M) (2 * M) < p) (P : Primary p M k0) :
    ∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧
      (∀ n : ℕ, 0 < n → ∃! ab : ℕ × ℕ, ab.1 ∈ A ∧ ab.2 ∈ A ∧ (ab.1 : ℤ) - ab.2 = n) ∧
      ∃ C : ℝ, ∀ n : ℕ, 0 < n → ∀ a ∈ A, ∀ b ∈ A, (a : ℤ) - b = n →
        (a : ℝ) ≤ C * (n : ℝ) ^ (2.9999 : ℝ)
```

The hypothesis `Primary p M k₀` is a structure with these fields, where $`H(k)=\lfloor 29999k/10000\rfloor`$ and a row is a pair $`(n,x)`$ with endpoints $`x`$ and $`x+n`$:

- `rows k` is a finite set of rows for each level $`k`$, empty below $`k_0`$; each label satisfies $`p^{k-1}\lt 2n\lt p^k`$;
- `ok k`: the rows of level $`k`$ form a valid stage $`2k`$ (`StageOK`): endpoints have the digit shape of proof.md §2 with the reserved code digits of their stage, endpoints are positive, labels are distinct, and the cross differences of distinct rows exceed $`p^{k+10M}`$ and are distinct within the level;
- `cross_inj`: cross differences of different levels are different;
- `omit_le`: at most $`p^{k-\lfloor k/4000\rfloor}`$ labels of level $`k\ge k_0`$ have no row (proof.md §3 gives at most $`p^{0.99975k}`$);
- `short`: for $`l\ge k_0`$, at most $`p^{2l+\lfloor l/20000\rfloor+1}`$ cross differences of all levels lie below $`p^{H(l)+3}`$ (proof.md §3 gives $`p^{2.00005l}`$).

The proof follows proof.md. The levels below a suitable $`k_1\ge k_0`$ are dropped (`Primary.raise`). The replacement stage of level $`l`$ (stage $`2l+1`$) has the omitted labels of level $`l`$, and at $`l=3k_1`$ also all labels of levels below $`k_1`$. Its rows are chosen by a finite greedy count (`exists_stage_rows`, `Primary.exists_good`) from the endpoint supply `supply p M l`, of size $`p^l\lfloor p/16\rfloor^{f}`$ with $`f\ge H(l)-l-\lfloor l/M\rfloor-1`$ free digits (`card_supply`, `freeCount_ge`). The count uses `count_ineq`, which compares the number of forbidden choices with the size of the supply. The choices of all levels are made by recursion on $`l`$ (`Primary.hist`, `Primary.rep_good`), so that every replacement cross difference avoids the earlier ones and the short primary ones. `Primary.toStages` combines all stages into a `Stages` family; `Stages.perfect` is the selection of proof.md §5 (one endpoint pair per label, Sidon, every label a difference, endpoints below $`p^{H(s/2)}`$); `Primary.cover` shows that every positive integer is a label; and `pow_Hc_le` gives $`p^{H(k)}\le 8p^3n^{2.9999}`$ for a label of level $`k`$.

The replacement step is the deterministic greedy count of proof.md §4; the random choices of the written proof occur only in the primary construction (codes.md and counts.md), where the Lean proof replaces them by finite counting. The density consequence of [density.md](density.md) is not formalized.

## The close-level theorem

`close_levels_no_repeated_difference` starts from an equality $`x_1-x_2=x_3-x_4`$ of integers. Here $`x_i`$ is the endpoint of sign $`\sigma_i`$ of the row labelled $`n_i`$. The labels $`n_1,n_2`$ have level $`k`$ and $`n_3,n_4`$ have level $`l\le k`$. The conclusion is that the equality is trivial: either $`(n_1,\sigma_1)=(n_2,\sigma_2)`$, or $`(n_1,\sigma_1)=(n_3,\sigma_3)`$ and $`(n_2,\sigma_2)=(n_4,\sigma_4)`$. The two levels may be equal or different. It is in [CloseLevels.lean](../../lean/Conjectures/Erdos1194PerfectDifferences/CloseLevels.lean). The prime $`p`$ is a section variable of that file, with the instance `[Fact p.Prime]`.

**Lean excerpt**

```lean
theorem close_levels_no_repeated_difference (hp : 8 < p) {q : ℕ} (hq : Odd q)
    {FA FB FC : Type*} [Field FA] [Algebra (ZMod p) FA] [Field FB] [Algebra (ZMod p) FB]
    [Field FC] [Algebra (ZMod p) FC]
    (X : PrimaryRows p q) (U V : ℕ → ℕ → ZMod p)
    (TA : TestData p FA) (TB : TestData p FB) (TC : TestData p FC)
    (φA : TagIso p TA.r TA.h FA) (φB : TagIso p TB.r TB.h FB) (φC ψC : TagIso p TC.r TC.h FC)
    (sA : TA.Stored X fun n => fieldInput φA U (X.lev n) (X.t n) ^ 2)
    (sB : TB.Stored X fun n => fieldInput φB V (X.lev n) (X.t n) ^ 2)
    (sC : TC.Stored X fun n =>
      fieldInput φC U (X.lev n) (X.t n) * fieldInput ψC V (X.lev n) (X.t n))
    (hrA : TC.r ≤ TA.r) (hrB : TC.r ≤ TB.r) {k l : ℕ} (hlk : l ≤ k)
    (kA : k ∈ TA.life) (kB : k ∈ TB.life) (kC : k ∈ TC.life)
    (hshared : (l ∈ TA.life ∧ l ∈ TB.life) ∨ (l ∈ TA.life ∧ l ∈ TC.life) ∨
      (l ∈ TB.life ∧ l ∈ TC.life))
    (hgood : JointlyInjective U V TC.r k) (hbk : k + 2 ≤ X.b k) (hbl : k + 2 ≤ X.b l)
    {n₁ n₂ n₃ n₄ : ℕ} (m₁ : n₁ ∈ X.S) (m₂ : n₂ ∈ X.S) (m₃ : n₃ ∈ X.S) (m₄ : n₄ ∈ X.S)
    (l₁ : X.lev n₁ = k) (l₂ : X.lev n₂ = k) (l₃ : X.lev n₃ = l) (l₄ : X.lev n₄ = l)
    {σ₁ σ₂ σ₃ σ₄ : ℤ} (h₁ : σ₁ = 1 ∨ σ₁ = -1) (h₂ : σ₂ = 1 ∨ σ₂ = -1)
    (h₃ : σ₃ = 1 ∨ σ₃ = -1) (h₄ : σ₄ = 1 ∨ σ₄ = -1)
    (h : X.point n₁ σ₁ - X.point n₂ σ₂ = X.point n₃ σ₃ - X.point n₄ σ₄) :
    (n₁ = n₂ ∧ σ₁ = σ₂) ∨ ((n₁ = n₃ ∧ σ₁ = σ₃) ∧ (n₂ = n₄ ∧ σ₂ = σ₄))
```

The definitions model codes.md §§1–3 as follows. Digit positions start at zero in Lean and at one in the written proof.

- `PrimaryRows` holds a set of labels with their levels, balanced base-$`p`$ digits and high digits. High digits are below $`p/8`$ and vanish outside the positions $`b(k)\le i\lt H(k)`$. Every label has a digit that is nonzero modulo $`q`$. An endpoint (`PrimaryRows.point`) is the low part $`L_n^\pm`$ plus the common high part.
- `fieldInput` is the tagged input. It applies the first $`r`$ rows of a global list to the digits, appends the tag $`\tau(k)`$ (a 1 followed by the base-$`p`$ digits of $`k`$), and applies an $`\mathbb F_p`$-linear isomorphism to the field. The three tests may have different fields, row counts and tag lengths.
- `TestData` gives one test with a lifetime (a set of levels), a field basis and a `Layout` of digit positions. `Layout.Holds` says that the high digits store the quotients by 16 of the field coordinates, the packed radix-64 groups of remainders and parity bits, and the Sidon code of the identifier in radix $`\lfloor p/16\rfloor`$. `TestData.Stored` says this for every label in the lifetime. It also says that the identifier index determines the level and the digits modulo $`q`$.
- `JointlyInjective U V r k` is the part of the definition of a good level that this argument uses. The first $`r`$ rows of both lists are jointly injective on vectors of $`k`$ digits.

These data are hypotheses. The file does not construct an example that satisfies all of them.

## Steps proved

| Lean theorem | Statement | Source step |
| --- | --- | --- |
| `sidonCode_add_eq_add` | Set $`v_i=(4J^2+1)i+i^2`$. For indices $`0\le a,b,c,d\le J`$, $`v_a+v_b=v_c+v_d`$ forces $`\{a,b\}=\{c,d\}`$ as unordered pairs. | [proof.md §2](proof.md) |
| `four_endpoint_digits_eq` | Suppose $`p\gt 8`$ and each of four integers is a low part of absolute value below $`2p^k`$ plus base-$`p`$ digits in $`[0,p/8)`$. Then $`a+d=b+c`$ forces $`a_i+d_i=b_i+c_i`$ at every position $`i\ge k+2`$. | separation principle, [proof.md §2](proof.md) |
| `two_mul_lowPart`, `lowPart_one_sub_lowPart_neg_one` | With parity bits $`e_i`$ of the digits, $`L^\sigma=\sum_i((\sigma t_i+e_i)/2)p^i`$ satisfies $`2L^\sigma=\sigma n+e(n)`$ and $`L^+-L^-=n`$. | [codes.md §1](codes.md) |
| `PrimaryRows.separate` | An equality of endpoint differences gives equal differences of the high digits at every position, and equal differences of the low parts. | [codes.md §4](codes.md) |
| `packed_components_zero`, `Layout.Holds.coord_agree`, `Layout.Holds.parity_agree`, `Layout.Holds.ident_match` | Equal differences of the high digits give equal differences of the stored field coordinates and parity bits. The identifiers match as unordered pairs. | [codes.md §3–4](codes.md) |
| `signed_digits_of_lowPart_eq` | Let $`p`$ be odd and the digits balanced. If the low-part differences and the parity-vector differences agree, then $`\sigma_1t_1-\sigma_2t_2=\sigma_3t_3-\sigma_4t_4`$ digit by digit. | [codes.md §4](codes.md) |
| `sign_pattern_iff_of_residue_class` | Let $`q`$ be odd. Suppose the labels of each pair share a nonzero digit residue vector modulo $`q`$ and the signed digit relation holds. Then the first pair has equal signs exactly when the second pair does. | [codes.md §4](codes.md) |
| `tag_independent` | The tags of two distinct levels below $`p^h`$ are linearly independent. | [codes.md §2](codes.md) |
| `square_test_eq`, `product_test_eq` | Suppose $`w_1-w_2=w_3-w_4=D`$ and $`W=(w_1+w_2)-(w_3+w_4)`$. Equal differences of $`U^2`$ give $`U(D)U(W)=0`$. Equal differences of $`UV`$ give $`U(D)V(W)+V(D)U(W)=0`$. | [codes.md §4](codes.md) |
| `three_tests_same_level` | Abstract form for arbitrary additive maps with $`\ker U_A\subseteq\ker U_C`$, $`\ker V_B\subseteq\ker V_C`$ and $`\ker U_C\cap\ker V_C=0`$. If $`D\ne0`$ and all three tests agree, then $`W=0`$. | same level, [codes.md §4](codes.md) |
| `tests_AB_force_trivial`, `tests_AC_force_trivial`, `tests_BC_force_trivial` | Abstract form for two common tests. If their projections of $`W`$ are nonzero, the two test equations force $`D=0`$. | different levels, [codes.md §4](codes.md) |
| `close_levels_core` | The signed digit relation, matching residue classes within each pair and agreement of the common tagged tests force a trivial relation. | [codes.md §4](codes.md) |
| `high_part_injective` | At a good level, two labels with identical high parts are equal. | end of [codes.md §3](codes.md) |

In `close_levels_core` the inputs include the level tags. Three facts are proved there and are not hypotheses. The signed tag differences agree, because the two pairs have the same sign pattern and the same orientation. Opposite signs cannot occur at different levels. The common projections of $`W`$ are nonzero at different levels, because the tags are independent. The case where identifiers match crosswise at one level is handled in `close_levels_no_repeated_difference` through $`x_1-x_3=x_2-x_4`$.

## Components of the primary construction

These files prove the pieces of a deterministic proof of the primary construction lemma. The random rows and isomorphisms of codes.md are replaced by fixed polynomial projections, and the remaining randomness of a level is a finite point `ω : Om q k` (shifts and free digits), chosen by counting in `Good.lean`.

| Lean theorem | Statement |
| --- | --- |
| `card_and_le`, `card_forall_le` | For functions $`\omega:\iota\to\{0,\dots,R-1\}`$, let $`P_s`$ be events and $`g_s`$ coordinate sets such that $`P_t`$ ignores the coordinates in $`g_s`$ whenever $`s\ne t`$, and such that, for any fixed values outside $`g_s`$, at most $`c_s`$ fillings of $`g_s`$ satisfy $`P_s`$. Then $`\#\{\omega:\forall s,\,P_s(\omega)\wedge Q(\omega)\}\prod_s R^{\lvert g_s\rvert}\le\prod_s c_s\cdot\#\{Q\}`$ for any event $`Q`$ that ignores the coordinates in every $`g_s`$. `card_and_le` is the case of one set. |
| `card_gt_mul_le`, `exists_good_of_sum_lt` | Markov's inequality for a counting function, and the union bound. The main theorem does not use `exists_good_of_sum_lt`; `exists_good` carries out its union bound directly. |
| `digitValue_tdig`, `poly_injective`, `degree_poly_lt` | Balanced base-$`q`$ digits and the digit polynomial in $`\mathbb F_q[X]`$ determine the integer; the polynomial of a label of level $`k`$ has degree below $`\kappa(k)`$. |
| `act_window`, `act_disjoint`, `kap_le_two_tR_C` | The three tests active at a level $`k\ge B_2`$ fit in its window, occupy disjoint slot ranges, and any two of them have $`r+r'\ge\kappa(k)`$. |
| `pt_isEnd`, `pt_pos`, `pt_one_sub` | The endpoint `pt q ω n σ` (base $`p=9q`$) has the digit shape `IsEnd` of stage $`2k`$, is positive, and $`\mathop{\mathrm{pt}}(1)=\mathop{\mathrm{pt}}(-1)+n`$. |
| `lab_eq_of_crd`, `cross_big_pt` | Two labels of one level with equal stored squares in the tests of letters 0 and 1 are equal; endpoints of different rows of one level differ by more than $`p^{k+10M}`$. |
| `same_level_inj`, `stageOK_rows` | Exact separation at one level for every `ω`; hence the rows of any set of labels of level $`k`$ satisfy `StageOK (9q) 20000 (2k)`. |
| `card_not_Lab_le` | At most $`(9q)^{k-\lfloor k/4000\rfloor}/2`$ labels of level $`k`$ fail the identifier condition. |
| `two_shared`, `tag2_ne_zero`, `close_cross_ne` | Levels $`l\lt k`$ with $`100(k-l+1)\le l`$ share two tests; their tags do not cancel; no cross difference of level $`k`$ equals a difference of two level-$`l`$ endpoints, for all free digits of both levels. |
| `pattern_count` | For labels $`n_1\ne n_2`$ of level $`k`$, let $`F`$ be a set of free slots, $`N`$ a set of letters whose projections separate $`n_1,n_2`$, and $`J_L`$ a set of coordinates of the test of $`L\in N`$. At most $`\lvert\Omega\rvert\,q^{-\lvert F\rvert-\sum_{L\in N}(\lvert J_L\rvert-(m_L-r_L))}`$ points `ω` give prescribed differences of the free digits on $`F`$ and of the stored squares on every $`J_L`$. Here $`m_L`$ is the number of coordinates of the test, $`r_L`$ that of its projection, and $`m_L-r_L`$ the tag length. |
| `Sk_ge`, `far_single_none`, `far_single_exc`, `exc_unique` | The saving of a level satisfies $`19850k\le10^4S_k+10^5`$. For labels $`n_1\ne n_2`$ of level $`k`$, signs and any integer $`X`$, at most $`\lvert\Omega\rvert q^{-S_k}`$ points give $`\mathop{\mathrm{pt}}(n_1,\sigma_1)-\mathop{\mathrm{pt}}(n_2,\sigma_2)=X`$ when all three letters separate $`n_1,n_2`$, and at most $`\lvert\Omega\rvert q^{r_L-S_k}`$ when the letter $`L`$ does not; at most one letter fails. |
| `far_expect` | For levels $`l`$, $`k`$ and a fixed `ωl`, the sum over `ωk` of the number of coincidences $`\mathop{\mathrm{pt}}_k(e_1)-\mathop{\mathrm{pt}}_k(e_2)=\mathop{\mathrm{pt}}_l(e_3)-\mathop{\mathrm{pt}}_l(e_4)`$ (distinct labels in each pair), times $`q^{S_k}`$, is at most $`\lvert\Omega_k\rvert`$ times the number of satisfiable quadruples, each weighted by $`q^{r_L}`$ when the letter $`L`$ fails. |
| `card_LP_fiber`, `card_partners`, `card_PE`, `fiber_n4`, `card_Sat_le` | A low part determines a label up to $`2^{\kappa(k)}`$ choices; at most $`q^{\kappa(k)-r_i}`$ labels share the projection of test $`i`$; the number of satisfiable quadruples is at most $`2^{\kappa(k)}\lvert E_k\rvert\cdot2\lvert E_l\rvert^2`$ ($`E_k`$ the endpoint names of level $`k`$), and the fourth label is determined up to $`2^{\kappa(l)}`$ choices by the other three. |

The setting of the last nine rows: $`q`$ is a prime with $`q\ge2^{10^9}`$ and $`p=9q`$. A label of level $`k`$ is an $`n`$ with $`p^{k-1}\lt2n\lt p^k`$ and $`q^{e(k)}\nmid n`$ (`Lab`). Test $`i`$ uses the field $`\mathop{\mathrm{GF}}(q^{m_i})`$ with a fixed basis, and the projection $`P\bmod(X-c_i)^{r_i}`$ with $`c_i=0,1,-1`$ by the letter of the test, so that the three moduli are pairwise coprime. The input of a label is the vector of the projection coefficients plus the level shift, then the tag: a $`1`$ and the base-$`q`$ digits of $`k-B_i`$. The stored value is its square. Each test region also stores the packed parity vector and the Sidon code of the identifier $`(k-B_i)q^{E_i}+(n\bmod q^{E_i})`$. All other window slots hold free digits (`Endpoints.lean`).

**Lean excerpt**

```lean
theorem stageOK_rows {k : ℕ} (hk : k0s ≤ k) (ω : Om q k) {R : Finset ℕ} (hR : R ⊆ Lab q k) :
    StageOK (9 * q) 20000 (2 * k) (rowsOf q ω R)

theorem close_cross_ne {k l : ℕ} (hl : k0s ≤ l) (hlt : l < k) (hc : 100 * (k - l + 1) ≤ l)
    (ωk : Om q k) (ωl : Om q l) {n₁ n₂ n₃ n₄ : ℕ}
    (hn₁ : n₁ ∈ Lab q k) (hn₂ : n₂ ∈ Lab q k) (hn₃ : n₃ ∈ Lab q l) (hn₄ : n₄ ∈ Lab q l)
    {σ₁ σ₂ σ₃ σ₄ : ℤ} (h₁ : σ₁ = 1 ∨ σ₁ = -1) (h₂ : σ₂ = 1 ∨ σ₂ = -1)
    (h₃ : σ₃ = 1 ∨ σ₃ = -1) (h₄ : σ₄ = 1 ∨ σ₄ = -1) (h₁₂ : n₁ ≠ n₂)
    (h : pt q ωk n₁ σ₁ - pt q ωk n₂ σ₂ = pt q ωl n₃ σ₃ - pt q ωl n₄ σ₄) : False
```

Both carry the section hypotheses `[Fact q.Prime]` and `hq : 2 ^ Gq ≤ q` with $`G_q=10^9`$. Sources: [Endpoints.lean](../../lean/Conjectures/Erdos1194PerfectDifferences/Endpoints.lean), [Separation.lean](../../lean/Conjectures/Erdos1194PerfectDifferences/Separation.lean), [SameLevel.lean](../../lean/Conjectures/Erdos1194PerfectDifferences/SameLevel.lean), [SameLevelEnd.lean](../../lean/Conjectures/Erdos1194PerfectDifferences/SameLevelEnd.lean), [Omit.lean](../../lean/Conjectures/Erdos1194PerfectDifferences/Omit.lean), [CloseCross.lean](../../lean/Conjectures/Erdos1194PerfectDifferences/CloseCross.lean), [CloseCrossEnd.lean](../../lean/Conjectures/Erdos1194PerfectDifferences/CloseCrossEnd.lean), [Pattern.lean](../../lean/Conjectures/Erdos1194PerfectDifferences/Pattern.lean), [FarBasic.lean](../../lean/Conjectures/Erdos1194PerfectDifferences/FarBasic.lean), [FarCount.lean](../../lean/Conjectures/Erdos1194PerfectDifferences/FarCount.lean) and [FarSat.lean](../../lean/Conjectures/Erdos1194PerfectDifferences/FarSat.lean).

## The primary construction

| Lean theorem | Statement |
| --- | --- |
| `fwd_expect`, `far_W_le` | For far levels $`l\lt k`$ ($`k_0\le l`$, $`l\lt100(k-l+1)`$), the weighted number of satisfiable quadruples is at most $`q^{S_k+k-\lfloor k/500\rfloor+1}`$, provided the lower point satisfies the forward condition `FwdOK` when $`98k\lt100l`$. `fwd_expect` bounds the average of the forward count over the lower point. |
| `short_expect`, `short_bound` | For $`k_0\le l\lt k`$ with $`k+200000\lt H(l)+3`$, the number of pairs of endpoints of distinct labels of level $`k`$ at distance below $`p^{H(l)+3}`$, summed over all points and times $`q^{\lfloor k/10^7\rfloor+1}`$, is at most $`\lvert\Omega_k\rvert q^{2l+\lfloor l/21000\rfloor}`$. |
| `exists_good`, `omSeq`, `omSeq_far`, `omSeq_short`, `omSeq_fwd` | For every level and every choice of the lower points there is a point of level $`k`$ satisfying the far count, the short counts and the forward conditions (Markov's inequality and the union bound over at most $`7k+7`$ events); `omSeq` chooses such points for all levels by strong recursion. |
| `cross_lt`, `prows_cross_inj` | The kept rows of two different levels share no cross difference: close levels by `close_cross_ne`, far levels because the first label of every bad quadruple is discarded. |
| `card_Disc_le`, `prows_omit` | At most $`(9q)^{k-\lfloor k/4000\rfloor}/2`$ labels of level $`k`$ are discarded, so at most $`(9q)^{k-\lfloor k/4000\rfloor}`$ labels have no row. |
| `prows_short` | For $`l\ge k_0`$, at most $`(9q)^{2l+\lfloor l/20000\rfloor+1}`$ cross differences of all levels lie below $`p^{H(l)+3}`$. |
| `primaryOf` | These rows form a value of `Primary (9 * q) 20000 k0s`. |

A label of level $`k\ge k_0`$ is kept (`Keep`) when it lies in `Lab q k` and is not the first label of a quadruple in `BadQ` with a far lower level $`l`$, that is, a coincidence $`x_1-x_2=x_3-x_4`$ of differences of endpoints of distinct labels of levels $`k`$ and $`l`$ for the chosen points. The rows of level $`k`$ are the primary rows `rowsOf q (omSeq hq k) (Keep hq k)`.

## What is not covered

- The density consequences in [density.md](density.md).
- The preliminary proposition of [nearby.md](nearby.md), which is not needed for the proof.
- The abstract close-level theorem of `CloseLevels.lean` concerns the random-field version of codes.md; the main theorem uses the deterministic endpoints instead.

All theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
