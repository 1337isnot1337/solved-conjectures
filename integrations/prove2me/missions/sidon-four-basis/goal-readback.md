# Assertion of Prove2MeSidonFourBasis.exists_sidon_four_basis

Write ℕ for the nonnegative integers. A representation of n by exactly k terms from B means a choice of k elements of B indexed by the k positions, with repetitions allowed, whose sum is n. For S ⊆ ℕ and real a, b, write c(S,a,b) for the number of n ∈ S with a ≤ n ≤ b. Counts in real inequalities are viewed as real numbers, and powers with real exponents are real powers.

**There exists one infinite set A ⊆ ℕ containing 0 for which all of the following hold simultaneously.**

1. **Pair sums.** For every a, b, c, d ∈ A, if a + b = c + d then either a = c and b = d, or a = d and b = c. The four choices need not be distinct.

2. **Counting A.** For every real ε > 0 there exists a real X₀ ≥ 1 such that for every real X ≥ X₀,

       X^(1/3 − ε) ≤ c(A,0,X) ≤ X^(1/3 + ε).

3. **Least order of A.** There exists N ∈ ℕ such that every n ∈ ℕ with n ≥ N has a representation by exactly four terms from A. For each k ∈ {1, 2, 3} and each M ∈ ℕ there exists n ∈ ℕ with n ≥ M having no representation by exactly k terms from A.

4. **Finite deletions.** For every finite set F ⊆ A, put B_F = A ∖ F and let T_F consist of those n ∈ ℕ with n > 0 for which there are no x, y, z ∈ B_F satisfying x + y + z = n. Repeated summands are allowed in this condition. Both clauses below apply with this same choice of F.

   - If F is nonempty, there exists N ∈ ℕ such that every n ∈ ℕ with n ≥ N has a representation by exactly five terms from B_F. Under the same nonemptiness condition, for each k ∈ {1, 2, 3, 4} and each M ∈ ℕ there exists n ∈ ℕ with n ≥ M having no representation by exactly k terms from B_F.
   - For every such finite F, including F = ∅, and every real ε > 0 there exists a real X₀ ≥ 1 such that for every real X ≥ X₀,

         X^(1/2 − ε) ≤ c(T_F,0,X) ≤ X^(1/2 + ε).

   The thresholds in these clauses may depend on F, and the counting threshold may also depend on ε. A deletion may include 0.

5. **Counts of missing triple sums in intervals.** For every real γ with 0 < γ < 1 there exists a real δ > 0 such that for every finite set F ⊆ A, including F = ∅, there exist real numbers C > 0 and Y₀ ≥ 1 such that for all real Y, a, b satisfying

       Y₀ ≤ Y ≤ a ≤ b ≤ 2Y    and    Y^γ ≤ b − a,

   the set T_F defined above satisfies

       c(T_F,a,b) ≤ C (b − a) Y^(−δ).

   With A fixed, the same δ must work for every finite F at the chosen γ. The constants C and Y₀ may depend on γ, δ and F and must work for every permitted Y, a, b. The count includes both endpoints, and the length in the bound is b − a.
