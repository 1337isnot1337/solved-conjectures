# Review of the flag stream bounds

12 December 2026. Author's checks. There is no independent review or Lean verification of these arguments.

## What changed

The [upper bound on independence](flag-streams.md) uses a stream longer by a factor of $Y=\log\log q$ than in the [preceding proof](all-cliques.md). The target independent set size stays the same. In the middle integer bands the two complementary cores were previously charged to the occupation of a single rectangle by the stream. At the new length the expected occupancy is itself of order $\sigma Y$ for a typical such rectangle, where $\sigma=\log q$. The new proof uses small individual **label masses** instead. It requires no bound on the maximum occupancy, even in the initial conditioning.

* The partition acts on the two **marginals**, with each choice at a fixed pass history. The conditional core probabilities are under the original laws. Goodness of the given endpoint already controls heavy atoms on its fiber, before any retention or coloring. The bound $Ce^K/q$ tends to zero uniformly, including the first step. Since the supports have different labels, every incident pair between them has a definite chance of conflict under the original conditional product. Domination of the restricted marginals by the original ones transfers the resulting bound in the required direction.
* The list for targets with large hit probability uses the full retained marginal. Restricting this law could hide hits. The small-hit test only needs an upper bound, so the at most threefold increase is harmless there. In a class with no strictly intervening usable blocks the loss is covered by the unusable blocks plus the two endpoint blocks. If there is a target, the donor indices are distinct and strictly bracket it.
* The entropy surcharge for the rare-event conditioning is paid once in the lower bound for **each** tested subsequence, by counting that subsequence directly in the original stream. It never multiplies by the number of rounds. The surplus at expected length $k/2$ grows like $k\log\lambda$, while the surcharge is $k$. This supplies a tail at a fixed large constant by choosing the divergent auxiliary parameter along a contradicting subsequence. Blocking longer streams uses an expectation bound, which stays valid even with very many blocks.
* The [earlier audit](all-review.md) covers the rest of the argument. In particular the geometric estimates and the exposure calculation are unchanged. The more recent [masked-row argument](masked-rows.md) is unnecessary for this proof.

## Checking the obstruction

The [lower bound on independence](flag-obstruction.md) is separate and uses elementary projective geometry, sampling and the classical triangle-free graph bound. The following details matter for arbitrary repetitions.

* Shorten only after projection. A point on a heavy line has multiplicity at most $q\sigma Y$ unless the desired conclusion is already true. The exceptional points then account for a fraction $O(q^{-.006}\sigma Y)$, and the other positions on heavy lines for $`O(q^{-.002}\sqrt\sigma\,Y)`$. Both tend to zero. Duality works because the selection excludes both cross incidences between different centers.
* The variance calculation uses positions with multiplicity. For the triangle count we need only **distinct** group points, and keep the diagonal entries of the majorizing matrix. Bounding every eigenvalue by its operator norm alone would lose the required power. Separating a rank-two term leaves a trace bound of order at most $q^{3.55}$. The thinning uses up $.08$ of the $.15$ spare exponent.
* A line exceptional for a later selection step is discarded only from the current choices. Each future family still has its original current size when computing the expected survival. The sum $\sum_{i\lt h}r_h/r_i$ stays below one. The contribution of a single decision to fluctuations is at most $(q+1)q^{.01}$ by the global cap on point occurrences. This permits simultaneous thinning with room in the exponent.
* The group with the larger size is selected **later in chronological order**, earlier in the algorithm. An earlier point must avoid every selected later line. No reverse avoidance between steps is required. Pairs within a group have both cross incidences and are safe.

## Finite checks

Run `python3 -B check_flags.py` in this directory with assertions enabled. It imports the coordinate routines from [check_projection.py](check_projection.py). The [checker](check_flags.py) uses a fixed seed. The run tested weighted variance, triangle domination, repeated points, reversal with endpoint swap and the exact first moment for earlier groups over 2,508 thinning outcomes in planes of orders $2,3,5,7$. It also checked both directions of projected adjacency in 44,114 retained position pairs in dimensions three and four over the fields of orders two and three. Uniform conditional laws on subspaces of all middle ranks there tested the complementary-label implication, including 97,734 incidences across different labels. These tests cover examples and algebraic identities. They cannot establish an asymptotic bound.

## Scope and sources

For the lower bound on independence, the uniform-set proof of the classical triangle-free estimate follows Alon's method as given in [OpenAI, Lemma 7.2](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Sharp-Logarithmic-Exponents-for-Fixed-Off-Diagonal-Ramsey-Numbers-September-24-2026/paper.pdf). The contributions proposed here are the many-scale backwards selection with controlled survival, the handling of arbitrary multiplicities and order, and the matching upper estimate using the separated labels. See the [source comparison](sources.md) for earlier bounds and the much larger set of dependencies of the upper estimate.

The claim of optimality concerns Bradač's specified rule for streams with $N\ge q^d\sqrt{\log q}$. Smaller lengths relative to the field, different constructions and the general constant-factor question are outside this conclusion. A bounded search does not establish priority.
