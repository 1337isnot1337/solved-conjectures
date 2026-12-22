# Lean formalization of the disproof

The target is [Chae and Lee, Conjecture 5.1, arXiv:2610.08629v2, p. 20](https://arxiv.org/pdf/2610.08629v2#page=20). The Lean statement of the disproof is `ChaeLeeThreefoldSumsets.chaeLee_conjecture_5_1_false`. Its kernel check uses only `propext`, `Classical.choice` and `Quot.sound`.

## Definitions

* `LargeSetsAreSumsets k Γ f` says that every `S : Finset Γ` with `Fintype.card Γ - f ≤ S.card` equals `k • A` for some `A : Finset Γ`. Here `k • A` is Mathlib's pointwise iterated sumset, which is the sum of exactly $`k`$ elements of $`A`$ with repetition.
* `fk k Γ` is `Nat.findGreatest (LargeSetsAreSumsets k Γ) (Fintype.card Γ)`. This is the source's $`f_k(\Gamma)`$, the largest $`f`$ such that every subset of size at least $`|\Gamma|-f`$ is a $`k`$-fold sumset. Values $`f\ge|\Gamma|`$ all describe the same property, so the search stops at $`|\Gamma|`$.
* `ChaeLeeConjecture51` states $`f_k(\Gamma)=\widetilde\Theta(n^{1/k})`$. For every $`k\ge2`$ it asks for one constant $`C>0`$ and one threshold $`N`$ such that every finite abelian group $`\Gamma`$ of order $`n\ge N`$ with no nonzero element killed by $`k`$ satisfies

```math
\frac{n^{1/k}}{C(\log n)^{C}}\le f_k(\Gamma)\le C\,n^{1/k}(\log n)^{C}.
```

The groups range over all types with `AddCommGroup`, `Fintype` and `DecidableEq` instances. The hypothesis `∀ x, k • x = 0 → x = 0` says that no nonzero element has order dividing $`k`$.

## Main theorems

**Lean excerpt**

```lean
theorem chaeLee_conjecture_5_1_false : ¬ ChaeLeeConjecture51

theorem fk_upper_bound_fails (k : ℕ) (hk : 3 ≤ k) (hodd : Odd k) (C : ℝ) (N : ℕ) :
    ∃ s : ℕ, N ≤ Fintype.card (Bin s) ∧
      C * (Fintype.card (Bin s) : ℝ) ^ ((1:ℝ) / k) * Real.log (Fintype.card (Bin s)) ^ C
        < fk k (Bin s)

theorem fk_lower_exponent_two (k : ℕ) (hk : 3 ≤ k) (hodd : Odd k) :
    ∃ C : ℕ, 0 < C ∧ ∃ N : ℕ, ∀ (Γ : Type*) [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ],
      (∀ x : Γ, x + x = 0) → N ≤ Fintype.card Γ →
        (Fintype.card Γ : ℝ) ^ ((2:ℝ) / (k + 1)) ≤ C * Real.log (Fintype.card Γ) ^ C * fk k Γ

theorem sumset_of_few_holes_exponent_two (k : ℕ) (hk : 3 ≤ k) (hodd : Odd k) :
    ∃ c E N : ℕ, ∀ s ≥ N, ∀ (Γ : Type*) [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ],
      (∀ x : Γ, x + x = 0) → Fintype.card Γ = 2 ^ s → ∀ S : Finset Γ,
        (Sᶜ.card : ℝ) * ((s + c : ℕ) : ℝ) ^ E ≤ (2:ℝ) ^ (2 * (s:ℝ) / (k + 1)) →
        ∃ A : Finset Γ, k • A = S
```

Here `Bin s` is `Fin s → ZMod 2`. In words:

1. `sumset_of_few_holes_exponent_two`: fix odd $`k\ge3`$. If $`\Gamma`$ has exponent two and order $`n=2^s`$ with $`s`$ large, then every subset missing at most $`n^{2/(k+1)}/(s+c)^E`$ points is a $`k`$-fold sumset. The constants depend only on $`k`$.
2. `fk_lower_exponent_two`: for the same groups, $`f_k(\Gamma)\ge n^{2/(k+1)}/(C(\log n)^C)`$. This is the README's binary bound $`n^{2/(k+1)}/(\log n)^{O_k(1)}`$, uniform in the dimension.
3. `fk_upper_bound_fails`: since $`2/(k+1)\gt1/k`$, no bound $`C\,n^{1/k}(\log n)^C`$ holds on binary vector spaces for any fixed odd $`k\ge3`$.
4. `chaeLee_conjecture_5_1_false`: the instance $`k=3`$ contradicts the conjecture.

## What the proof formalizes

* **Construction lemma** ([CONSTRUCTION.md](CONSTRUCTION.md)). `ChaeLeeThreefoldSumsets.construction` is stated for an arbitrary finite abelian group. It assumes the scalar-kernel hypothesis, injectivity of multiplication by $`k`$, the size and local-load conditions on $`D`$, and a set $`P_0`$ for the single set $`Y`$ of popular sums of $`D`$. The palette $`P_0`$ may depend on $`D`$ and $`Y`$. The lemma `popular_large` shows that $`Y\subseteq rD`$ and $`|D|\le U|Y|`$. Its conclusion is a set $`A`$ whose $`k`$-fold sums are exactly the complement of the holes. The random translates, the random shift of the holes and the random sample are replaced by averaging and weighted counting over all choices. No probability theory is assumed.
* **Sampling lemma** ([SAMPLING.md](SAMPLING.md)). `ChaeLeeThreefoldSumsets.sampling` and `sampling_num` prove the retention estimate. They use the elementary absence bound behind Janson's inequality (`absence`), a packing argument for disjoint present edges, a core-removal sunflower lemma (`sunflower`), and the two-pivot count on petals (`petals_weight`). The weight of a sample is $`\theta^{|B|}(1-\theta)^{|B^c|}`$, so every probability is a finite sum. Lean samples $`B`$ from the whole group and uses only $`B\cap D`$, which is equivalent to the written sampling inside $`D`$.
* **Binary geometry** ([GEOMETRY.md](GEOMETRY.md), Section 3). `exists_subspace` builds a subspace of the prescribed dimension greedily, using the potential $`\sum_x 2^{a_V(x)}`$. Every coset then contains at most $`s+1`$ holes. `exists_complement` supplies the complementary subspace used as $`P_0`$.

## Differences from the written parameters

The Lean lemmas are quantitative variants of the written ones, not literal transcriptions. Put $`r=k-1`$ and $`H=n^{1/(k+1)}`$, so that $`h=H^r`$ and $`q=H^2`$.

* In place of "sufficiently large $`n`$" and $`10\log n\le U=n^{o(1)}`$, `construction` assumes $`U\ge u_0(r)`$, $`n\le e^U`$ and $`U^{23r+14}\le H`$. Here $`u_0(r)`$ is the explicit constant `uZero r`. `sampling_num` assumes the same first two conditions and $`U^{23r+8}\le H`$.
* The hole condition is $`|T|\,U^{e_k}\le H^2`$ with $`e_k=(23r+14)(r+1)+50`$, in place of the exponent $`100k^2`$.
* A popular sum is one with at least $`|D|^{r-1}/U^3`$ representations as a sum of an $`r`$-element subset of $`D`$. The written lemma asks for $`|D|^{r-1}/(2U^2)`$ ordered representations, with repetition allowed.
* The palette condition is $`|P_0+Y|\ge n/U^2`$ for this $`Y`$, in place of $`n/(2U)`$ for the written one.
* `sampling_num` uses $`U^{23r+7}`$ lists, sampling probability $`H^{1-r}U^{-20}`$ and the bound $`|F|\,U^{40}\le H^2`$ on the union $`F`$ of the exceptional sets. The written values are $`U^{14r}`$, $`|D|^{-(r-1)/r}U^{-10}`$ and $`|F_i|\le|D|^{2/r}U^{-50k^2}`$.

The binary theorem takes $`U=s+u_0(r)`$, so all these changes affect only the power of $`\log n`$ in the final bound.

## Scope

* Covered: the complete disproof of Conjecture 5.1 for every odd $`k\ge3`$, through the family of all elementary abelian $`2`$-groups, with the lower exponent $`2/(k+1)`$ up to a polylogarithmic factor.
* Not covered: even $`k`$, cyclic groups and other bounded-generator groups, and elementary abelian groups of odd characteristic. These need the random progressions and random subspaces of [GEOMETRY.md](GEOMETRY.md), Sections 1 and 2, which are not formalized. The construction and sampling lemmas themselves are proved for every finite abelian group satisfying their hypotheses. Only the binary case has a formal proof that suitable $`D`$ and $`P_0`$ exist.
* Not covered: the [upper bound](UPPER.md) $`f_k(G)\le n^{1/2+o(1)}`$ and the resulting sharp exponent for $`k=3`$.

[Lean source](../../lean/Conjectures/ChaeLeeThreefoldSumsets.lean), with supporting modules in [ChaeLeeThreefoldSumsets/](../../lean/Conjectures/ChaeLeeThreefoldSumsets/).
