# Sharp bounds for the three degrees of a triangle

Take any nonnegative integers n and m satisfying

> n² < 4m and m ≤ n(n − 1)/2.

Consider simple undirected graphs on the n vertices labelled 0 through n − 1 with exactly m edges. The lower limit excludes equality at n²/4, and the upper limit includes the complete graph. No pair with n < 3 qualifies.

A triangle consists of three distinct vertices joined in pairs. Its degrees are the numbers of distinct neighbours of those vertices in the whole graph, including the other two vertices of the triangle. Write these nonnegative integers in nonincreasing order as d₁ ≥ d₂ ≥ d₃, allowing ties.

## The bounds

Use real arithmetic to set μ = 2m/n² and B = 2√μ − 1. Define C by the following two cases.

- If μ ≤ 5/8, take C = (2 − √(4 − 6μ))/3.
- If μ > 5/8, take C = √(2μ − 1).

Here 1/2 < μ < 1. The square roots are nonnegative, and the first formula applies at μ = 5/8.

Set D₁ = ⌈nμ⌉, D₂ = ⌈nB⌉ and D₃ = ⌈nC⌉. Each ceiling gives the least nonnegative integer at least as large as the indicated product. An integer product stays unchanged.

## The four claims

For every permitted pair n, m, all four statements below hold. Every graph mentioned has the specified n vertices and exactly m edges.

1. Every such graph has at least one triangle satisfying d₁ ≥ D₁, d₂ ≥ D₂ and d₃ ≥ D₃ simultaneously.
2. There exists such a graph in which every triangle has largest degree d₁ ≤ D₁.
3. There exists such a graph in which every triangle has middle degree d₂ ≤ D₂.
4. There exists such a graph in which every triangle has smallest degree d₃ ≤ D₃.

The last three graphs may differ. Each upper bound concerns only its stated position in the ordered triple. By the first claim, some triangle in each of those graphs attains equality in that position. No single graph is required to demonstrate sharpness in all three positions.
