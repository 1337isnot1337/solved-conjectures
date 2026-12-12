# Diagonal dominance proof checks and scope

The [theorem](README.md) covers every nonnegative doubly stochastic matrix having a permutation of entries at least one half. Row and column permutations are allowed independently. It proves the two squared Gram inequalities and the equality case, with no upper bound below one on the second singular value. It does not cover arbitrary doubly stochastic matrices. This is a partial result for [issue 56](https://github.com/1337isnot1337/solved-conjectures/issues/56).

## Prior work and dependencies

- The target is [Cheon and Wanless, Conjecture 20 (18), p. 327](https://users.monash.edu.au/~iwanless/papers/permsurveyLAA.pdf#page=14). See [Lavi's listing](https://yair-lavi.com/mincs-list/conjecture-20/index.html). The implication from both squared Gram estimates is prior work.
- We use [McBee, version 1, Theorems 1.1 and 2.5](https://hexagonmath.org/pdf/2612.00116v1) in orders four and three, including the equality clauses. We read the stated results and have not replayed McBee's formal verification. The new argument starts at order five.
- [Goyal, November 1 revision](https://github.com/dvgyl/math-and-theory/blob/8f1442ce2683f482365437b1ab0910f1e9a2a0d9/papers/mathematics/gyires/paper.tex) covers, among other cases, mixtures of the identity and the first two powers of a common permutation. Taking $`A=(I+B)/2`$ here allows every doubly stochastic $`B`$. See also [Wang and Zhu](https://hexagonmath.org/pdf/2611.01267v1) on mixtures in order five, the [repository rank-two argument](../../gyires-entropy/README.md) and the [other spectral and diffuse comparisons](../AUDIT.md).
- The random order argument is due to [Radhakrishnan](https://repository.ias.ac.in/57644/). [Anari and Rezaei](https://arxiv.org/abs/1811.02933) use a sequential comparison for weighted permanents. For another upper bound see [Sra on Brégman–Minc](https://hexagonmath.org/2610.00731v1). We derive the particular three-entry bound from the entropy chain rule, using explicit trial weights. The proof uses the standard Maclaurin inequality for elementary symmetric polynomials on nonnegative arguments.
- On 12 December 2026 we supplemented the [Gyires search](../AUDIT.md) with targeted checks of both branches and searches on GitHub, the web, DataCite including Zenodo, Hexagon and Palomar for Gyires with diagonal dominance, a large diagonal, half the identity, row bounds, Brégman and the permanent of the identity plus a doubly stochastic matrix. No prior resolution on the full stated class surfaced. The search is bounded and inherits the indexing limitations in the linked audit.

## Reproducing the finite step

From this directory run the following commands separately.

```sh
python3 check.py
python3 replay.py
```

The first needs Python 3.9+ and a C++17 compiler named `c++`. It runs [the enumeration](coefficients.cpp) in a temporary directory. The second needs Python 3.9+ and NumPy. It reads only the table from [the first driver](check.py) for the expected answers. Neither implementation needs a solver or floating point arithmetic.

The [row proof](rows.md) gives the primary enumeration, the table and its use. Only orders five through nine of the new argument require that table, which involves orbit sizes three through nine. For larger orders all numerical bounds are short rational comparisons, also replayed in `check.py`. These include the entropy interpolation by testing the minimum of each quadratic, the column factors, the contributions from singletons and pairs, and the strict final bound against the factorial constant.

**Integer ranges.** In the first implementation each coefficient is at most $`3^9 2^9`$ in absolute value, since at most $`3^9`$ assignments are examined for one pair and each sign contribution is at most $`2^9`$. This fits signed 32-bit arithmetic. Each level sum is at most $`2^9(3^9 2^9)^2\lt2^{63}`$, with promotion before squaring. The code uses masks of at most nine bits. The certificate comparisons in Python use unbounded integers and fractions.

## Second enumeration by sign choices

The [second implementation](replay.py) labels one vertex zero, then scans discovered vertices in order. It assigns labels to previously unseen targets at their first appearance, looking first at $`P`$, then at $`Q`$. It branches on all choices of an old label or the next new label, respecting the permutation, disjointness and diagonal constraints. If the queue empties early it discards the pair. Every transitive pair appears after relabeling in this discovery order, because the forward orbit of a vertex is the whole set. Its counts for sizes three through nine were 1, 4, 23, 177, 1489, 13932 and 143542. The two enumerations need not have the same multiplicities.

On a corner $`x_i=\pm1`$ of the parameter cube the row is twice the sum of the identity row and the row for one chosen target. Denote the resulting map by $`f`$. The value of the permanent is $`2^{r+C(f)}`$ by the cycle selection identity in the [main proof](README.md). The code computes $`C(f)`$ by joining the labels of $`i`$ and $`f(i)`$ and counting components. Merging two current labels keeps one of their representative vertices, so counting fixed labels counts components.

The coefficient $`h_S`$ is the average of the corner values times $`\prod_{i\in S}x_i`$, by orthogonality of the sign characters. The factor $`2^r`$ in the corner value cancels the averaging denominator. Thus the unnormalized Walsh transform of $`2^{C(f)}`$ recovers the integer coefficients. The transform has at most nine stages and its intermediate entries are bounded in absolute value by $`2^{18}`$. All level sums fit signed 64-bit arithmetic. The small labels use signed bytes only up to eight.

**Results.** Both implementations returned the same maximum in every degree and order. All rational comparisons passed. The author also checked the isolation event for a connected pair, the two partial sums in the majorization argument, and the use of the entropy estimate on minors when a column is removed. These are author checks. There has been no separate mathematical review or Lean verification.
