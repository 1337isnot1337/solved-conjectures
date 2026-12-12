# Four colors on a random quartic graph

Let $`G_n`$ be uniform among the labeled simple 4-regular graphs on $`n`$ vertices. Write $`Z_n`$ for its number of proper colorings from four labeled colors in which each open neighborhood contains a color occurring exactly once. In a set of four positions, failure means that every multiplicity is even. Thus this is also the odd-coloring condition here.

**Theorem.** With probability tending to one, the proper conflict-free chromatic number of $`G_n`$ is exactly four. In fact

```math
 \frac{Z_n}{(5/3)^n}
 \quad\overset{\mathrm{law}}{\longrightarrow}\quad
 \prod_{j\ge3}\left(\mathop{\mathrm{tr}} W^j\right)^{P_j}.
```

Here $`P_j`$ are independent Poisson variables with means $`3^j/(2j)`$. The matrix $`W`$ on the 12 ordered pairs of distinct colors has transitions

```math
 W_{(a,b),(b,c)}=
 \begin{cases}
 3/10 & c=a,
 \\ 7/20 & c\ne a,\ c\ne b .
 \end{cases}
```

All other entries vanish. The product converges to a finite, strictly positive variable almost surely. The normalized first moment also converges to its expectation. There is no divisibility condition on $`n`$.

The problem in [issue 887](https://github.com/1337isnot1337/solved-conjectures/issues/887) is to obtain five colors for **every** graph of maximum degree four. This is a partial result for that question. The typical number is smaller than the five needed by some individual graphs. The threshold in the [large-degree theorem](../APPLICATIONS.md) does not include this case.

## Argument

In the configuration model, record each vertex's color and the ordered colors at its four half-edges. A matching has to join opposite directed color types. This expresses both moments using the same local experiment, with two copies of the color alphabet for the second moment. At a vertex with four colors available in total there are 60 legal words among the 81 words avoiding the central color. With three colors there are just eight among 16. The exponential rates of the first moments are $`5/3`$ and $`2/3`$ respectively.

The main issue in the second moment is to rule out competing contributions from correlated colorings. An entropy estimate for two simultaneous legal words, with a strict margin after imposing edge symmetry, gives a unique maximum. Short cycles then account for the entire limiting second-moment ratio.

1. [Entropy estimates](ENTROPY.md) establish the local inequalities. The scalar inequalities are proved there with an exact rational check also given in [check.py](check.py).
2. [The two moment calculations](MOMENTS.md) include the lattice volumes, the central Gaussian integral and the spectral calculation.
3. [Cycle conditioning](CYCLES.md) proves the distributional statement, transfers it to simple graphs and excludes three colors.

[Sources, scope, proof audit and reproducibility](AUDIT.md). Written proof with author checks. No independent mathematical review, external refereeing or Lean verification.
