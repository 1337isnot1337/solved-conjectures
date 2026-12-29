# Lean formalization of the finite core of Hegarty's essential-subset estimate

[Farzan Ahmed Hossain](https://github.com/1337isnot1337/solved-conjectures/pull/3855) contributed the Lean formalization with Claude Opus 5.6.

The target is [Hegarty's Conjecture 1.3](https://arxiv.org/pdf/0807.0463v1#page=3), proved in the [written proof](proof.md) as the [prime-sum estimate](README.md#stronger-estimates) $`E(h,k)=V_k(h)+O_k(V_k(h)^{1-\delta_k})`$. The Lean module proves the combinatorial and number-theoretic part of [proof.md](proof.md) under the stated hypotheses. It also proves the reduction of $`E(h,k)`$ to a prime budget problem: with $`S(h,k)`$ the largest number of distinct primes $`q>k`$ whose minimum diameters satisfy $`\sum D_k(q)\le h-1`$, it shows

```math
S(h,k)\le E(h,k)\le S(h,k)+k+K_k\,h^{(2k-1)/(2k+1)}
```

for each fixed $`k\ge2`$ with some constant $`K_k\gt0`$ valid for every $`h\ge1`$. The asymptotic evaluation of $`S(h,k)`$ is not formalized. It needs the [diameter estimate](diameter.md), which uses simplex coverings and effective Hecke equidistribution, and the prime number theorem with Cipolla's inversion ([expansion.md](expansion.md)). So Hegarty's asymptotic formula itself, and the expansion of $`E(h,k)`$, are not proved in Lean. No cited published theorem is assumed as a hypothesis anywhere: the module stops before those inputs are needed.

- [Main module](../../lean/Conjectures/HegartyEssentialSubsets.lean)
- [Definitions and the Erdős–Graham criterion](../../lean/Conjectures/HegartyEssentialSubsets/Defs.lean)
- [Prime witnesses and representations](../../lean/Conjectures/HegartyEssentialSubsets/Witness.lean)
- [The disjoint part](../../lean/Conjectures/HegartyEssentialSubsets/Upper.lean), [counting and overlaps](../../lean/Conjectures/HegartyEssentialSubsets/Count.lean) and [the crowded part](../../lean/Conjectures/HegartyEssentialSubsets/Crowded.lean)
- [Chinese remainder lifts](../../lean/Conjectures/HegartyEssentialSubsets/Lower.lean), [the exact order of the construction](../../lean/Conjectures/HegartyEssentialSubsets/LowerOrder.lean) and [the lower bound](../../lean/Conjectures/HegartyEssentialSubsets/LowerMain.lean)
- [The prime budget sandwich](../../lean/Conjectures/HegartyEssentialSubsets/Sandwich.lean)
- [Algebraic steps of the gap theorem](../../lean/Conjectures/HegartyEssentialSubsets/Gaps.lean) and [of the interval theorem](../../lean/Conjectures/HegartyEssentialSubsets/Intervals.lean)

All names below are in the namespace `HegartyEssentialSubsets`.

## Definitions

**Lean excerpt**

```lean
def IsSumOf (A : Set ℕ) (d n : ℕ) : Prop :=
  ∃ s : Multiset ℕ, card s = d ∧ (∀ x ∈ s, x ∈ A) ∧ s.sum = n

def OrderAtMost (A : Set ℕ) (h : ℕ) : Prop := ∃ N, ∀ n ≥ N, IsSumOf A h n

def IsBasis (A : Set ℕ) : Prop := ∃ h, OrderAtMost A h

def HasExactOrder (A : Set ℕ) (h : ℕ) : Prop :=
  OrderAtMost A h ∧ ∀ h' < h, ¬ OrderAtMost A h'

def IsEssential (A : Set ℕ) (Y : Finset ℕ) : Prop :=
  (↑Y : Set ℕ) ⊆ A ∧ ¬ IsBasis (A \ ↑Y) ∧ ∀ Z ⊂ Y, IsBasis (A \ ↑Z)

def CoversWithin {N : ℕ} (S : Finset (ZMod N)) (t : ℕ) : Prop :=
  ∀ x : ZMod N, ∃ s : Multiset (ZMod N), card s ≤ t ∧ (∀ a ∈ s, a ∈ S) ∧ s.sum = x

noncomputable def minDiam (k N : ℕ) : ℕ :=
  sInf {t | ∃ S : Finset (ZMod N), S.card = k ∧ (0 : ZMod N) ∉ S ∧ CoversWithin S t}
```

`OrderAtMost A h` says that every large integer is a sum of exactly $`h`$ members of $`A`$, with repetition. `HasExactOrder A h` adds that $`h`$ is least, so a set of positive integers with `HasExactOrder A h` is an integer basis of order $`h`$. `IsEssential A Y` is Hegarty's notion: $`Y`$ is a finite subset of $`A`$ whose removal leaves no basis of any order, and it is minimal with this property. `minDiam k N` is $`D_k(N)`$, the least $`t`$ such that some $`k`$ nonzero residues modulo $`N`$ represent every residue as a sum of at most $`t`$ of them.

**Lean excerpt**

```lean
def PrimeWitness (A : Set ℕ) (Y : Finset ℕ) (p r : ℕ) : Prop :=
  p.Prime ∧ (∀ a ∈ A \ ↑Y, a ≡ r [MOD p]) ∧ ∀ y ∈ Y, ¬ y ≡ r [MOD p]

noncomputable def primeBudget (h k : ℕ) : ℕ :=
  sSup {s | ∃ q : Fin s → ℕ, Function.Injective q ∧ (∀ i, (q i).Prime ∧ k < q i) ∧
    ∑ i, minDiam k (q i) ≤ h - 1}

def essentialSets (A : Set ℕ) (k : ℕ) : Set (Finset ℕ) := {Y | IsEssential A Y ∧ Y.card = k}

noncomputable def E (h k : ℕ) : ℕ :=
  sSup {n | ∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧ HasExactOrder A h ∧ (essentialSets A k).ncard = n}
```

`primeBudget h k` is $`S(h,k)`$. The written proof uses $`V_k(h)`$, defined through $`\rho_k\sum p_i^{1/k}\le h`$; the step from $`S(h,k)`$ to $`V_k(h)`$ is exactly the part that needs the diameter estimate and the prime number theorem. `E h k` is Hegarty's $`E(h,k)`$. Since `ncard` is $`0`$ on infinite sets, `E_bounds` below also proves that the relevant sets of essential subsets are finite, so the definition counts them correctly.

## Results

| Lean theorem | Statement | Source |
|---|---|---|
| `isBasis_diff_iff` | If $`hA`$ is cofinite and $`Y`$ is finite, $`A\setminus Y`$ is a basis if and only if it meets at least two residue classes modulo every prime. | Erdős–Graham criterion, used in [proof.md](proof.md#a-prime-for-each-essential-set) |
| `exists_primeWitness` | Every essential set $`Y`$ has a prime $`p`$ and a residue $`r`$ such that $`A\setminus Y`$ lies in the class $`r`$ and no member of $`Y`$ does. | [A prime for each essential set](proof.md#a-prime-for-each-essential-set) |
| `eq_of_primeWitness` | Two essential sets of an infinite set with the same witness prime are equal. | same section |
| `exists_rep_vector` | Simultaneous representation of residues by at most $`h-1`$ members of the union of essential sets, after a shift by a fixed $`a_0`$. | same section |
| `disjoint_cost` | For pairwise disjoint essential sets of size at most $`k`$ with distinct witness primes $`p_i>k`$, $`\sum D_k(p_i)\le h-1`$. | [The disjoint part](proof.md#the-disjoint-part) |
| `prod_le_choose` | When $`hA`$ is cofinite and the finite sets $`Y_i`$ have prime witnesses with distinct primes and union of size $`m`$, the product of the primes is at most $`\binom{h-1+m}{m}`$. | [How many sets can overlap?](proof.md#how-many-sets-can-overlap) |
| `overlap_bound` | If each of $`b`$ sets of size at most $`k`$ meets another one, their union has size $`m`$ with $`2m+b\le2kb`$. | same section |
| `essential_family_bound` | Any finite family $`F`$ of essential sets of size at most $`k`$ splits into a crowded part $`C`$ with the two bounds above, a pairwise disjoint part $`R`$ with $`\sum D_k(q)\le h-1`$, and at most $`k`$ others. | [proof.md](proof.md) |
| `crowded_power_bound` | From $`2m+b\le2kb`$ and $`b!\le\binom{n+m}{m}`$: $`b\le K(n+1)^{(2k-1)/(2k+1)}`$. | same section |
| `essential_family_bound_power` | $`\lvert F\rvert\le k+Kh^{(2k-1)/(2k+1)}+\lvert R\rvert`$ with $`R`$ as above. | same section |
| `construction` | The Chinese remainder construction with residue sets $`T_j`$ of exact covering radius $`e_j`$, $`\sum e_j=h-1`$, has exact order $`h`$, and its lifts are pairwise disjoint essential sets. | [Lower bound at every exact order](proof.md#lower-bound-at-every-exact-order) |
| `lower_construction` | Distinct primes $`q_1,\dots,q_s>k`$ with $`\sum D_k(q_i)\le h-1`$ give a set of positive integers of exact order $`h`$ with $`s`$ distinct essential sets of size exactly $`k`$. | same section |
| `essential_sandwich`, `E_bounds` | The displayed sandwich $`S(h,k)\le E(h,k)\le S(h,k)+k+Kh^{(2k-1)/(2k+1)}`$, with the upper bound for all orders at most $`h`$ and all sizes at most $`k`$. | [proof.md](proof.md) and the [stronger estimates](README.md#stronger-estimates) |
| `minDiam_le_pred`, `primeBudget_le`, `one_le_primeBudget`, `one_le_E` | For $`1\le k\lt q`$, $`D_k(q)\le q-1`$ and $`S(h,k)\le h-1`$. If $`k\ge2`$ and some prime $`q`$ satisfies $`k\lt q\le h`$, then $`E(h,k)\ge1`$. | Checks of the definitions |
| `gap_quadratic_identity`, `three_mul_le_sq` | For an L-shaped diagram, $`n^2-cn+c^2-3p=Q(l-2y-c,h-2y-c)`$ with $`Q(u,v)=u^2-uv+v^2`$, hence $`3p\le n^2`$ when $`0\le c\le n`$. | [gaps.md](gaps.md) |
| `dvd_of_dvd_loesch`, `even_padicValNat_loesch` | A prime $`q\equiv2\pmod3`$ dividing $`Q(u,v)`$ divides $`u`$ and $`v`$, so it divides every positive value of $`Q`$ to an even power. | [gaps.md](gaps.md) |
| `minimal_diagram`, `ceil_sqrt_three_p`, `shift_identity`, `shift_identity_at` | The minimal diagram for $`p=3a^2-b^2`$, the equality $`\lceil\sqrt{3p}\rceil=3a`$ when $`4b^2\le a`$, and the shift identities. | [gaps.md](gaps.md) |
| `eq_succ_of_sq_eq`, `two_step_identity`, `two_step_inequalities`, `mixed_radix_telescope` | $`n^2-4p`$ is a square only for $`n=p+1`$; the cell count, length and inequalities of the two-step diagram; the telescoping identity of the mixed-radix construction. | [intervals.md](intervals.md) |

The main statements are the following.

**Lean excerpt**

```lean
theorem isBasis_diff_iff {A : Set ℕ} {h : ℕ} (hA : OrderAtMost A h) (Y : Finset ℕ) :
    IsBasis (A \ ↑Y) ↔ ∀ p, p.Prime → ∀ r, ∃ b ∈ A \ ↑Y, ¬ b ≡ r [MOD p]

theorem exists_primeWitness {A : Set ℕ} {h : ℕ} (hA : OrderAtMost A h) {Y : Finset ℕ}
    (hY : IsEssential A Y) : ∃ p r, PrimeWitness A Y p r

theorem essential_family_bound_power {k : ℕ} (hk : 2 ≤ k) : ∃ K : ℝ, 0 < K ∧
    ∀ (A : Set ℕ) (h : ℕ), OrderAtMost A h → ∀ F : Finset (Finset ℕ),
      (∀ Y ∈ F, IsEssential A Y ∧ Y.card ≤ k) →
      ∃ (R : Finset (Finset ℕ)) (q : Finset ℕ → ℕ),
        (F.card : ℝ) ≤ k + K * (h : ℝ) ^ ((2 * k - 1 : ℝ) / (2 * k + 1)) + R.card ∧
        R ⊆ F ∧ (↑R : Set (Finset ℕ)).PairwiseDisjoint id ∧
        (∀ Y ∈ R, (q Y).Prime ∧ k < q Y) ∧ Set.InjOn q R ∧
        ∑ Y ∈ R, minDiam k (q Y) ≤ h - 1

theorem lower_construction {h k s : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h) (q : Fin s → ℕ)
    (hq : ∀ i, (q i).Prime ∧ k < q i) (hinj : Function.Injective q)
    (hsum : ∑ i, minDiam k (q i) ≤ h - 1) :
    ∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧ HasExactOrder A h ∧
      ∃ F : Finset (Finset ℕ), F.card = s ∧ ∀ Y ∈ F, IsEssential A Y ∧ Y.card = k

theorem essential_sandwich {k : ℕ} (hk : 2 ≤ k) : ∃ K : ℝ, 0 < K ∧ ∀ h : ℕ, 1 ≤ h →
    (∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧ HasExactOrder A h ∧
      ∃ F : Finset (Finset ℕ), F.card = primeBudget h k ∧
        ∀ Y ∈ F, IsEssential A Y ∧ Y.card = k) ∧
    ∀ A : Set ℕ, OrderAtMost A h → ∀ F : Finset (Finset ℕ),
      (∀ Y ∈ F, IsEssential A Y ∧ Y.card ≤ k) →
      (F.card : ℝ) ≤ primeBudget h k + k + K * (h : ℝ) ^ ((2 * k - 1 : ℝ) / (2 * k + 1))

theorem E_bounds {k : ℕ} (hk : 2 ≤ k) : ∃ K : ℝ, 0 < K ∧ ∀ h : ℕ, 1 ≤ h →
    (∀ A : Set ℕ, OrderAtMost A h → (essentialSets A k).Finite) ∧
    primeBudget h k ≤ E h k ∧
    (E h k : ℝ) ≤ primeBudget h k + k + K * (h : ℝ) ^ ((2 * k - 1 : ℝ) / (2 * k + 1))
```

The upper bound in [proof.md](proof.md) bounds the crowded part by $`h^{(2k-1)/(2k+1)}`$ up to a constant and then compares the disjoint part with $`V_k(h)`$ through the diameter estimate. The Lean statement keeps the disjoint part as the explicit sum $`\sum D_k(q)\le h-1`$, which is the form the diameter estimate is applied to. The lower bound uses, for each prime, an optimal set of $`k`$ residues for $`D_k(q_i)`$ and, when $`\sum D_k(q_i)\lt h-1`$, one more prime with an interval of residues $`\{1,\dots,r\}`$ whose covering radius is exactly the missing amount (`interval_covers`, `interval_far`, `exists_interval_radix`). Hence the exact order is $`h`$, as the written proof requires.

## What is not covered

- [diameter.md](diameter.md): the identification of $`\lim D_k(N)/N^{1/k}`$ with the simplex covering constant $`\rho_k`$ and the error term $`O_k(N^{1/k-\delta_k})`$. These rely on the simplex covering correspondence and effective Hecke equidistribution, which are not available in Mathlib and are not proved here.
- The comparison of $`S(h,k)`$ with $`V_k(h)`$ in [proof.md](proof.md), which uses the diameter estimate and the prime number theorem with an error term, and the inversion and asymptotic constant in [expansion.md](expansion.md). Hegarty's formula (1.9) and the main theorem of the [README](README.md) are therefore not formalized.
- [monoids.md](monoids.md) and [universal.md](universal.md): none of their statements are formalized.
- [intervals.md](intervals.md): only the algebraic steps in the table above. The theorem itself, its equidistribution inputs and the exact order of the mixed-radix sets are not formalized.
- [gaps.md](gaps.md) and [sector.md](sector.md): only the algebraic steps in the table above. The classification of diagrams of order $`h(p,2)+s`$, the sieve and the count of primes $`3a^2-b^2`$ in a narrow sector are not formalized.

## Checks

The command `lake build Conjectures.HegartyEssentialSubsets` succeeds under the pinned toolchain. Every submodule also compiles with `-DwarningAsError=true`. The module contains no `sorry`, no custom axiom and no `native_decide`. `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` for `isBasis_diff_iff`, `exists_primeWitness`, `eq_of_primeWitness`, `essential_family_bound`, `essential_family_bound_power`, `construction`, `lower_construction`, `E_bounds`, `even_padicValNat_loesch`, `ceil_sqrt_three_p`, `eq_succ_of_sq_eq`, `two_step_identity`, `mixed_radix_telescope` and `interval_far`. For `gap_quadratic_identity`, `minimal_diagram`, `shift_identity`, `shift_identity_at` and `exists_interval_radix` it reports only `propext` and `Quot.sound`. The same three axioms appear for `essential_sandwich`, `disjoint_cost`, `prod_le_choose`, `overlap_bound`, `crowded_power_bound`, `dvd_of_dvd_loesch`, `two_step_inequalities`, `three_mul_le_sq`, `exists_rep_vector` and `interval_covers`.
