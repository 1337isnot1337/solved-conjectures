**Sign.** The integer sign is 1 for the Boolean value true and −1 for false.

**Hadamard condition.** Let n be a natural number and H a Boolean square array with n rows and n columns, both indexed from zero. Replace true by 1 and false by −1. For every pair of distinct row indices, the integer sum over all columns of the products of the two signs is required to be zero. At n = 0 or n = 1 there are no distinct row pairs.

**Signed action.** For each natural number n, an action consists of two permutations of {i ∈ ℕ ∣ i < n}, one for rows and one for columns, and two functions from those labels to the Booleans, one specifying signs on rows and one on columns. At n = 0 all four functions are uniquely empty.

**Preservation.** Let n be a natural number and H a Boolean n by n array, with sign(true) = 1 and sign(false) = −1 in the integers. A signed action consists of two permutations σ and τ of the n labels, together with one Boolean sign choice for each row and one for each column. Write r(i) and c(j) for the corresponding integer signs. The action preserves H exactly when r(i)c(j) sign(H(σ(i),τ(j))) = sign(H(i,j)) at every pair of indices i,j. At n = 0 the test on pairs of indices is vacuous.
