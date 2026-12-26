# An eventual polylogarithmic bound on the number of distinct favourite sites

Let ℕ = {0, 1, 2, …} and let ω range over all functions from ℕ to {false, true}. Give each two-point space the discrete σ-algebra and the uniform probability measure. On the space of paths use their countable product, so the bits are independent and each has probability 1/2 of being true.

For each path ω and time n ∈ ℕ, the position Sₙ is the sum of the steps with indices 0 ≤ i < n. The step from time i to time i + 1 is +1 for a true bit ω(i) and −1 for a false bit. The empty sum gives S₀ = 0.

For each x ∈ ℤ, let Lₙ(x) count the times k ∈ ℕ with 0 ≤ k ≤ n and Sₖ = x. This local time includes both endpoints and is zero at unvisited sites. Let Vₙ = {Sₖ ∣ 0 ≤ k ≤ n}. The set Fₙ of **favourite sites** consists of every x ∈ Vₙ attaining the maximum of Lₙ over Vₙ, including all ties. The initial visit to 0 makes this maximum positive, so taking the maximum over ℤ gives the same favourites.

Write Dₙ(ω) for the number of distinct sites in F₀ ∪ F₁ ∪ ⋯ ∪ Fₙ. At each time k the favourites are determined from visits through k. A site that was ever a favourite through time n counts once, even if it lost and later regained the lead. At time 0, L₀(0) = 1, V₀ = F₀ = {0}, and D₀ = 1.

## Statement

There exists a real number c > 0 such that, for almost every path ω under the product probability measure, there exists an integer N ≥ 3 such that for every integer n ≥ N,

$`D_n(\omega) < (\ln n)^c.`$

The same exponent c works for almost every path. The threshold N may depend on the path and the chosen c. The inequality is strict, including at n = N. Here Dₙ(ω) and n are viewed as real numbers, ln is the natural logarithm, and the power is a real power with no additional multiplicative constant.
