# Lean formalization of the intersecting shadow thresholds

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3688) with Claude Opus 5.6.

The [Lean module](../../lean/Conjectures/IntersectingShadowThreshold.lean) proves Theorems 1 and 2 of the written proof, the statement for one constant at all widths, and the example of Section 7. No published theorem is assumed. Mathlib supplies the shifting operation and the Kruskal–Katona theorem. Katona's intersecting shadow theorem is proved in the development.

## Definitions

All names are in the namespace `IntersectingShadowThreshold`. The ground set $`[n]`$ is `range n`, that is $`\{0,\ldots,n-1\}`$. A family is a finite set of finite sets of naturals, and $`\partial^j`$ is Mathlib's iterated shadow.

* `TInt t 𝓕` says that any two members of the family, possibly equal, have at least $`t`$ common points.
* `widthRatio t j w` is the ratio of binomial coefficients in Problem 7.4:

```math
\gamma=\frac{\binom{t+2w}{t+w-j}}{\binom{t+2w}{t+w}}.
```

* `maxBad t j w k n` is $`M(n)`$: the largest size of a $`t`$-intersecting family of $`k`$-subsets of $`[n]`$ with $`|\partial^j\mathcal F|\lt\gamma|\mathcal F|`$, or zero if there is none.
* `Sufficient t j w k c` says that for all sufficiently large $`n`$, every $`t`$-intersecting family of $`k`$-subsets of $`[n]`$ with more than $`c\binom n{k-t-w-1}`$ members satisfies $`|\partial^j\mathcal F|\ge\gamma|\mathcal F|`$.
* `Pair`, `pairValue` and `candidates` encode formula (3): the pairs of families on $`m=t+2w+2`$ points, their values, and the finite set consisting of these values and $`C=\binom md`$, where $`d=t+w+1`$. `threshold t j w` is the maximum $`K`$ of this set.
* `Admissible t j w a` encodes the constraints of Section 6 on the integers $`a_X`$, including (14). `colexShadow u v a` is $`L_{u,v}(a)`$. `constantThreshold t j w` is $`K_0`$, the largest admissible total.

## Theorems

* `theorem_one`: let $`1\le j\lt t`$ and $`t+w+1\lt k`$. Then $`K`$ is the maximum of the numbers in (3) and $`C`$, the quotient $`M(n)/\binom n{k-t-w-1}`$ tends to $`K`$, and $`M(n)\le K\binom n{k-t-w-1}`$ for all sufficiently large $`n`$. Moreover $`C\le K\lt2C`$, and $`K=C=t+2`$ if $`w=0`$.
* `isLeast_threshold`: under the same assumptions, $`K`$ is the least nonnegative $`c`$ for which `Sufficient t j w k c` holds.
* `sufficient_threshold_iff`: under the same assumptions, a constant $`c\ge0`$ is sufficient exactly if $`c\ge K`$.
* `threshold_rational`: $`K`$ is rational. It does not depend on $`k`$, since `threshold` has no such argument.
* `theorem_two`: let $`1\le j\lt t`$ and $`k=t+w+1`$. Then $`K_0`$ is the maximum of the admissible totals, $`M(n)=K_0`$ for all sufficiently large $`n`$, and $`C\le K_0\lt2C`$. `isLeast_constantThreshold` states that $`K_0`$ is the least sufficient constant.
* `isLeast_all_widths`: let $`1\le j\lt t\lt k`$. The least nonnegative constant that is sufficient for every width $`0\le w\le k-t-1`$ is $`K_0`$ at the width $`k-t-1`$.
* `threshold_lt_constantThreshold`: for $`t+w+1\lt k`$, the constant $`K`$ at the width $`w`$ is strictly smaller than $`K_0`$ at the width $`k-t-1`$.
* `katona_no_size_condition`: if $`1\le j\le t`$ then $`M(n)=0`$ for every $`n`$ at the width $`k-t`$.
* `maxBad_self` and `isLeast_self`: if $`j=t\ge1`$ then $`M(n)=0`$ for every $`n`$ at every width, and the least sufficient constant is zero.
* `threshold_example` and `isLeast_example`: for $`t=2`$, $`j=1`$, $`w=5`$ the threshold is $`3007+1/35`$. For every $`k\ge9`$ this is the least nonnegative $`c`$ such that, for all sufficiently large $`n`$, every 2-intersecting family of $`k`$-subsets of $`[n]`$ with more than $`c\binom n{k-8}`$ members satisfies $`|\partial\mathcal F|\ge\frac76|\mathcal F|`$.

**Lean excerpt**

```lean
theorem isLeast_example {k : ℕ} (hk : 9 ≤ k) :
    IsLeast {c : ℝ | 0 ≤ c ∧ ∀ᶠ n : ℕ in atTop, ∀ 𝓕 ⊆ powersetCard k (range n), TInt 2 𝓕 →
      c * n.choose (k - 8) < #𝓕 → 7 / 6 * (#𝓕 : ℝ) ≤ #(∂ 𝓕)} (3007 + 1 / 35)
```

## Differences from the written argument

The [colex argument](https://github.com/1337isnot1337/solved-conjectures/blob/main/lean/Conjectures/IntersectingShadowThreshold/Colex.lean#L34) transfers shadows between finite sets of natural numbers and finite ground sets. It uses [the shadow and initial-segment lemmas](https://github.com/1337isnot1337/solved-conjectures/blob/7d4e9871c40829aad7f457a2b312de08907efb6b/lean/Conjectures/BellSkandera/Complex.lean#L203-L267) that Farzan Ahmed Hossain formalized with Claude Opus 5.6 for the Bell–Skandera conjecture.

The proof follows Sections 2 to 6. The width lemma and the local incidence bound come from one weighted count. In Section 7 the upper bound uses the same reduction to the complements of the missing eight-sets. The Lovász form of Kruskal–Katona and the case distinction are replaced by a double count, the bound from the binomial representation (`cascade_le`) and a finite check evaluated in the Lean kernel.

## Scope

Theorems 1 and 2 of the written proof, including the assertion about one constant for all widths, are covered in full, together with the cases $`j=t`$ and $`w=k-t`$ and the example of Section 7. The historical remarks on Problem 7.4 and on the misprint in the paper are not mathematical statements of the module. The formulas for $`K`$ and $`K_0`$ are proved as finite maxima. They are evaluated for $`w=0`$ in positive degree and in the example of Section 7.

The proof is split over the files in [the module folder](../../lean/Conjectures/IntersectingShadowThreshold).
