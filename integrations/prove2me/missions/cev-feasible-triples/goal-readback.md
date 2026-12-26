# Which three degree thresholds can one triangle always exceed?

Let a, b and c be any real numbers with 0 ≤ c ≤ b ≤ a. The claim is that the following guarantee holds **if and only if** all three bounds hold together.

- a ≤ 1/2
- b ≤ √2 − 1
- c ≤ 1/3

**The guarantee.** For every nonnegative integer n and every simple undirected graph G on the n vertices labelled 0 through n − 1 with exactly ⌊n²/4⌋ + 1 edges, there is a triangle in G whose three degrees, listed from largest to smallest as d₁ ≥ d₂ ≥ d₃, satisfy

> d₁ > a · n, d₂ > b · n, d₃ > c · n.

A triangle consists of three distinct vertices joined in pairs. Each degree is the number of distinct neighbours of that vertex in the entire graph, including its two neighbours in the triangle. The degrees are nonnegative integers and ties are allowed. The same triangle must meet all three strict inequalities. Its vertices and degrees may depend on G and n.

The bounds on a, b and c include their endpoints. Even at an endpoint, a degree equal to its threshold falls short. Conversely, if any one bound fails under the stated ordering, the claim says there is some n and some graph with exactly the specified edge count in which every triangle misses at least one strict inequality.

The edge count uses n² divided by four and rounded down before adding one. Only graphs with exactly that count are covered. For n = 0, 1 or 2 the count exceeds the number of possible edges, so those sizes impose no condition. There is no restriction to large n.
