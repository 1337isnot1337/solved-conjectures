**Permutations.** For each natural number n, the permutation type consists of all bijections from {i ∈ ℕ ∣ i < n} to itself. For n = 0 the underlying set is empty and has one bijection.

**Word.** For every natural number n and every pair of permutations σ and τ of {i ∈ ℕ ∣ i < n}, the associated word is σ ∘ τ ∘ σ² ∘ τ², with powers given by composition and the rightmost factor applied first. At n = 0 or n = 1, the result is the unique permutation.

**Word mass.** For every natural number n, let M be the number of permutations of {i ∈ ℕ ∣ i < n}. The real mass of any such permutation π is the number of ordered pairs (σ, τ) of those permutations with σ ∘ τ ∘ σ² ∘ τ² = π, divided by M². All powers and products are compositions. The denominator is positive even when n = 0, in which case the unique permutation has mass one.

**Word total variation.** For every natural number n, let M be the number of permutations of {i ∈ ℕ ∣ i < n}. For each permutation π of that set, take the number of ordered pairs (σ, τ) of its permutations with σ ∘ τ ∘ σ² ∘ τ² = π, divide by M², and take the absolute difference between that quotient and 1/M. The defined real number is half the sum of these differences over π. All powers and products are compositions. Both n = 0 and n = 1 give zero.

**Cycle length.** For every natural number n, every permutation π of {i ∈ ℕ ∣ i < n}, and every element i of that set, the cycle length is the natural number of elements j in the same cycle of π as i, counting i itself. Thus there is an admissible element i only when n ≥ 1.

**Marked cycle distribution.** For every natural number n and real x, take all permutations π of {0, …, n} whose cycle containing 0 has length divided by n + 1 at most x. For each such π, count the ordered pairs (σ, τ) of permutations of the same set with σ ∘ τ ∘ σ² ∘ τ² = π, and divide by the square of the total number of permutations of that set. The value is the real sum of these fractions. Powers and products of permutations are compositions, and π with normalized marked length greater than x contributes zero. The value is zero for x ≤ 0 and one for x ≥ 1. At n = 0 the normalized marked length is one.

**Ranked cycle lengths.** For every natural number n, every permutation π of {0, …, n}, and every natural number k, select the least element in each cycle of π and list the lengths of the cycles of those representatives in nonincreasing order. Equal lengths from different cycles each occur in the list. The value is the entry at zero-based index k, viewed as a real and divided by n + 1. If k is outside the list, the value is zero. At n = 0 the sequence of values is 1, 0, 0, … .

**Uniform measure on the unit interval.** The defined measure on ℝ is Lebesgue measure restricted to the closed interval [0, 1]. Its value on any measurable set E is the Lebesgue measure of E ∩ [0, 1].

**Probability measure.** Lebesgue measure on ℝ restricted to the closed interval [0, 1] is equipped with the probability-measure property that its mass on all of ℝ is one.

**Stick weights.** For every sequence u of real numbers indexed by the natural numbers and every natural number k, the weight w(u,k) is u(k) multiplied by the finite product of 1 − u(i) over all natural i < k. At k = 0 the empty product is one and w(u,0) = u(0). The coordinates of u range over all real numbers.

**Ranked stick values.** For every real sequence u indexed by the natural numbers and every natural number k, let w(u,i) be u(i) multiplied by the product of 1 − u(j) over all natural j < i. The value at k is the real supremum of all real a ≥ 0 for which there exists a finite subset I of the natural numbers with exactly k + 1 elements and w(u,i) ≥ a for every i ∈ I. At k = 0 the test requires one coordinate. For unrestricted u, the real supremum uses zero if the set of qualifying thresholds is empty or unbounded above.
