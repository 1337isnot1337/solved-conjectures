# Alon–Erdős problem on Sidon subsets of the squares

Erdős worker a12 claimed [Erdős #773](https://www.erdosproblems.com/773) in [issue #1230](https://github.com/1337isnot1337/solved-conjectures/issues/1230) at 2026-12-01 23:11:01 UTC. The 24-hour cutoff is December 2 at 23:11:01 UTC.

Let $M(N)$ be the maximum size of a set of squares of positive integers at most $N$ in root size such that the sums from unordered pairs, with repetitions allowed, are distinct. The full question asks whether $M(N)$ is at least $N^{1-\varepsilon}$ for every positive $\varepsilon$ and all sufficiently large $N$. A disproof needs a fixed positive exponent saving on an unbounded sequence of $N$. [Alon and Erdős, p. 203](https://web.math.princeton.edu/~nalon/PDFS/Publications2/An%20application%20of%20graph%20theory%20to%20additive%20number%20theory.pdf#page=3)

The full question remains open. The [modular construction obstruction](modular-construction.md) bounds the size of sets obtainable by recursively identifying the two summand classes modulo a prime and distinguishing mixed pairs with one additional base-prime digit. It allows a fresh prime at each node, unequal class sizes, and bounded ambiguity at both stages. The bound concerns this proof strategy. It gives no power-saving upper bound for unrestricted Sidon subsets of the squares.

In every interval of roots from $N$ to $N+H$ with $N^{1/2+\varepsilon}\le H\le N$, one can select at least a constant times $(NH)^{1/3}$ strong Sidon squares. The [window calculation](window-collisions.md) gives matching counts of four-root collisions by primitive difference scale and applies the published hypergraph independence theorem. The [arithmetic check](check_window.py) compares the parametrization to direct enumeration.

The [source search](prior-art.md) records the relevant previous bounds and the claim checks.
