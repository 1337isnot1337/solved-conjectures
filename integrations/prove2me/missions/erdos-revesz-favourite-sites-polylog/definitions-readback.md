# Favourite sites of a simple symmetric random walk

Let ℕ = {0, 1, 2, …}. A sample point ω is a function from ℕ to {false, true}. Equip this space with the product σ-algebra of the discrete two-point spaces and the product probability measure under which the bits are independent and each value has probability 1/2 at every index.

For every ω and every n ∈ ℕ, let Sₙ(ω) be the sum of the first n steps. The step from time i to time i + 1 is +1 if ω(i) is true and −1 if it is false. Thus Sₙ uses precisely the indices 0 ≤ i < n, and the empty sum gives S₀ = 0. Fix a path and suppress ω in the notation.

For every integer x, its **local time** Lₙ(x) is the number of integers k with 0 ≤ k ≤ n and Sₖ = x. Both endpoints count, so there are n + 1 visits in total, including the initial visit to 0. An unvisited site has local time zero.

Let Vₙ = {Sₖ ∣ 0 ≤ k ≤ n} be the set of distinct sites visited through time n. The **favourite sites** Fₙ are all x ∈ Vₙ for which Lₙ(x) equals the maximum of Lₙ(y) over y ∈ Vₙ. Every tie is included. Since Vₙ contains 0, the maximum is positive and is also the maximum over all integers.

The **distinct count** Dₙ is the cardinality of F₀ ∪ F₁ ∪ ⋯ ∪ Fₙ. Each Fₖ uses the visits through time k. A site enters the count the first time it is a favourite and stays in the count even if it loses the lead. Regaining the lead adds no further entry. At time 0, L₀(0) = 1, V₀ = F₀ = {0}, and D₀ = 1.
