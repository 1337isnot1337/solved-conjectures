# Lean formalization of the seven-summand reduction

[Result page](README.md) · [Lean source](../../lean/Conjectures/Erdos866PairwiseSums.lean)

This page covers the module `Conjectures.Erdos866PairwiseSums` and its six component files. It formalizes the reduction theorem of the result page, not its whole headline result. Specifically, it formalizes the general lower bound, the general comparison for $s\ge4$ and the upper bound $T_7(N)\le F_5(\lceil N/2\rceil)+O(\log 2N)$ from the [result page](README.md), under both summand conventions. The upper bound for seven summands uses one published result that is not formalized: the lower bound $T_7(N)\gg N^{2/3}$ of Koch (Theorem 3) and mnn31. It enters as the explicit hypothesis `hlower`. The rigidity theorem in [rigidity.md](rigidity.md), which gives $g_7(N)=F_5(\lceil N/2\rceil)+O(1)$ and fixes the residue class of the even elements, is **not formalized**.

## Definitions

All declarations are in the namespace `Erdos866PairwiseSums`, defined in [Basic.lean](../../lean/Conjectures/Erdos866PairwiseSums/Basic.lean).

* `InD pos x`: when `pos = false`, $D$ is all of $\mathbb Z$, giving van Doorn's $g_k$. When `pos = true`, $D$ is the positive integers, giving $h_k$.
* `Witness pos k A X`: `X` is a `Finset ℤ` of exactly $k$ members of $D$, and $x+y\in A$ for all distinct $x,y\in X$. `Avoids pos k A` says that no witness exists.
* `maxAvoid pos k N` is the largest size of an avoiding subset of $[1,2N]$, and `T pos k N := maxAvoid pos k N - N + 1` is an integer. For $`k\ge2`$, the theorem `T_spec` proves that `T pos k N` is the least integer $t$ for which every $A\subseteq[1,2N]$ with $|A|\ge N+t$ contains all pairwise sums of some $k$ distinct members of $D$. This is the definition of $T_k(N)$ in the source.
* `dil B` is $2\cdot B$. `F pos s n` is the largest $|B|$ with $B\subseteq[1,n]$ and `Avoids pos s (dil B)`. This means no $s$ distinct members of $D$ have all their pairwise sums in $2\cdot B$, which is $F_s(n)$.
* The number $\lceil N/2\rceil$ is written `(N + 1) / 2` in natural-number division.

## Main theorems

**Lean excerpt**

```lean
theorem F_add_one_le_T (pos : Bool) {s : ℕ} (hs : 2 ≤ s) (N : ℕ) :
    (F pos s ((N + 1) / 2) : ℤ) + 1 ≤ T pos (s + 2) N

theorem general_comparison (s : ℕ) (hs : 4 ≤ s) : ∃ C : ℝ, ∀ (pos : Bool) (N : ℕ),
    (F pos s ((N + 1) / 2) : ℝ) + 1 ≤ T pos (s + 2) N ∧
    (T pos (s + 2) N : ℝ) ≤ F pos s N + C

theorem seven_dichotomy : ∃ C : ℝ, 0 ≤ C ∧ ∀ (pos : Bool) (N : ℕ) (A : Finset ℤ), 1 ≤ N →
    A ⊆ Icc 1 (2 * N) → Avoids pos 7 A →
    (A.card : ℝ) ≤ N + max (C * √(N : ℝ) * Real.log (2 * N))
      (F pos 5 ((N + 1) / 2) + C * Real.log (2 * N))

theorem erdos866_seven_reduction (pos : Bool)
    (hlower : ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      c * (N : ℝ) ^ ((2 : ℝ) / 3) ≤ T pos 7 N) :
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      (F pos 5 ((N + 1) / 2) : ℝ) + 1 ≤ T pos 7 N ∧
      (T pos 7 N : ℝ) ≤ F pos 5 ((N + 1) / 2) + C * Real.log (2 * N)
```

In words:

1. `F_add_one_le_T` gives $F_s(\lceil N/2\rceil)+1\le T_{s+2}(N)$ for every $N$, every $s\ge2$ and both conventions. It is unconditional. The source states it for $s\ge4$.
2. `general_comparison` gives $F_s(\lceil N/2\rceil)+1\le T_{s+2}(N)\le F_s(N)+O_s(1)$ for $s\ge4$. The constant depends only on $s$. It is unconditional.
3. `seven_dichotomy` is unconditional. It applies to every $N\ge1$ and every $A\subseteq[1,2N]$ that avoids seven summands, and gives $`|A|\le N+\max\big(C\sqrt N\log 2N,\;F_5(\lceil N/2\rceil)+C\log 2N\big)`$ with an absolute constant $C$.
4. `erdos866_seven_reduction` gives the two-sided reduction for seven summands, the "Reduction" display of the result page:

```math
F_5(\lceil N/2\rceil)+1\le T_7(N)\le F_5(\lceil N/2\rceil)+C\log(2N)\qquad(N\ge1).
```

It holds for both conventions, under the hypothesis `hlower`. The hypothesis states $T_7(N)\ge cN^{2/3}$ for $N\ge N_0$, for the same convention. The lower inequality does not use the hypothesis. The upper inequality alone is `T7_le_F5_add_log_of_lower`.

`#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` for each theorem above and for `T_spec`.

## How the proof follows the written argument

* **Construction** (Section 1, [Basic.lean](../../lean/Conjectures/Erdos866PairwiseSums/Basic.lean)). `lowerSet` is the union of the odd numbers and $`\{4b-2:b\in B\}`$. Its avoidance, `lowerSet_avoids`, is proved by the mod-four pigeonhole on even summands and the substitution $y\mapsto(y+1)/2$.
* **Extension by two summands** (Section 1, [Extension.lean](../../lean/Conjectures/Erdos866PairwiseSums/Extension.lean)). `Eset`, `Mset`, `Lpar` and `Ecore` are $E$, $M$, $L=8s(m+1)$ and $E^\circ$. `ecore_avoids` adjoins $d\pm u$ with $d=(b_2+b_{s-1})/2$. It finds $u$ by counting at most $2sm$ excluded values among the $4s(m+1)$ values of the right parity. `card_A_add_m` is the identity $|A|+m=N+|E|$, and `eset_cubeFree` shows that $E$ contains no $(s+1)$-cube.
* **Cubes and the incidence bound (1)** (Section 2, [Incidence.lean](../../lean/Conjectures/Erdos866PairwiseSums/Incidence.lean)). `incidence_bound` is (1) for every $j$ and every forbidden set $P$, by induction on $j$. It uses Cauchy–Schwarz, the regrouping by differences (`key_identity`), the extension of a cube in $S_h$ by its translate (`cube_extend`) and the Cauchy–Schwarz bound on $\sum_h\sqrt{\lvert S_h\rvert\lvert X_h\rvert}$. `interval_bound` is the interval estimate. It is derived from (1) with $X=[0,H)$ rather than by a second induction. The two arguments give the same exponent $1-2^{1-j}$.
* **Dyadic intervals** (Section 3, [Partition.lean](../../lean/Conjectures/Erdos866PairwiseSums/Partition.lean)). `family N` consists of $[1,1]$ and the two halves $[2h,3h-1]$, $[3h,4h-1]$ of each dyadic block with $h=2^{i-1}$, together with their reflections $x\mapsto N+1-x$. Only intervals whose enlargement $`J^*`$ lies in $[1,N]$ are kept. The intervals cover $[1,N]$ (`family_cover`), there are at most $4(\lfloor\log_2N\rfloor+2)$ of them (`card_family`), and each integer lies in at most 24 enlargements (`family_overlap`). The intervals may overlap, which the counting allows.
* **Quartet and triples** (Section 3, [Seven.lean](../../lean/Conjectures/Erdos866PairwiseSums/Seven.lean)). `exists_quartet` finds three pairs with the same sum by pigeonhole and forms $b_1=e_1+e_2+e_3-P_0$, $b_{i+1}=2e_i-b_1$. `tri_subset` shows that every ordered triple of distinct elements of the other class gives a cross sum in $M$. `cnt_bound` is (1) with $j=6$ and $P$ empty, summed over $w$.
* **Dichotomy and compression** (Sections 3 and 4, [Dichotomy.lean](../../lean/Conjectures/Erdos866PairwiseSums/Dichotomy.lean)). `tri_final` turns $`r^3-3r^2\ll r\sqrt{rm_K}\,r^{63/64}`$ into $r\le m_K/192+O(1)$. `ocl_bound` sums this over the intervals, using the overlap 24, and gives (2) in the form $\lvert E_{1-a}\rvert\le m/2+O(\log 2N)$. `compress` is the map $e\mapsto(e+a)/2$ into a set counted by $F_5(\lceil N/2\rceil)$. `sublinear_absorb` absorbs $O((m+1)^{31/32})$ into $m/2$.
* **Large $N$** ([Erdos866PairwiseSums.lean](../../lean/Conjectures/Erdos866PairwiseSums.lean)). The hypothesis $T_7(N)\ge cN^{2/3}$ rules out the first alternative for an extremal set once $C\sqrt N\log(2N)+1\lt cN^{2/3}$ (`eventually_dominated`). Smaller $N$ are absorbed into the constant.

## Differences from the written proof and scope

* In the first alternative of (2) the formal statement is $|E|\ll\sqrt N\log(2N)$, not $|E|\ll\sqrt N$. The formal quartet step uses the crude bound $\lvert J\rvert\le N$ for each interval instead of $\sum_J\sqrt{\lvert J\rvert}\ll\sqrt N$. The final theorem is unaffected, since $N^{2/3}$ still dominates $\sqrt N\log(2N)$.
* The published lower bound $T_7(N)\gg N^{2/3}$ is a hypothesis of `T7_le_F5_add_log_of_lower` and `erdos866_seven_reduction`. It is not proved in Lean. Without it, `seven_dichotomy` is the strongest formal statement.
* **Not formalized:** the rigidity theorem of [rigidity.md](rigidity.md), that is $g_7(N)=F_5(\lceil N/2\rceil)+O(1)$, the single residue class modulo four for extremal and near-extremal sets, and the bounded number of missing odd numbers. The consequence that an extremal set misses only $O(\log 2N)$ odd numbers is also not formalized.
* The [logarithmic upper bound](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-866-pairwise-sums/spectral.md) for seven or more summands has a written proof only.
* The constants are existential and are not computed.

## Checking

From the `lean` directory, with the pinned toolchain:

```sh
lake build Conjectures.Erdos866PairwiseSums
```

The build compiles the six component modules and the main file. The axiom report above comes from `#print axioms` on the six theorems `T_spec`, `F_add_one_le_T`, `general_comparison`, `seven_dichotomy`, `T7_le_F5_add_log_of_lower` and `erdos866_seven_reduction`. Following the repository convention, these checks belong in the project axiom audit rather than in the module source.
