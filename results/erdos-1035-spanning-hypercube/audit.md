# Mathematical audit and finite checks

**12 December 2026, author self-audit.** [Proof](proof.md) · [Source and attribution record](sources.md) · [Supplementary calculation](check.py) · [Issue 1151](https://github.com/1337isnot1337/solved-conjectures/issues/1151).

The theorem is the existential assertion of [Erdős 1035](https://www.erdosproblems.com/1035) for finite simple graphs, with a spanning subgraph and a strict degree inequality. The proof is written. There has been no independent mathematical review, external refereeing or Lean check of this argument. A [Lean proof by a different method](FORMALIZATION.md) covers the theorem. The finite calculations below test parts of the argument. They do not establish the asymptotic theorem.

## Dependencies and conditioning

I checked the proof against the following possible failures.

1. **A neighbor sees too few pairs.** Every even role uses the first prescribed number of active triples of its own key and level. Each of the three distances defining the odd collection has room for one step. The height bound is deterministic once the bad tests are specified. The extra level $`J+1`$ is a failure event whose probability is controlled on the whole cube.
2. **The height choice selects atypical labels.** In the count at a prescribed active triple, one keeps its pair probability in the estimate. The probability bound for the actual higher levels in (22) first sums over all possible triples, allowing entirely arbitrary dependence of the height on the pairs. In (18) the likelihood bound for the observations is taken while the height event still holds. Dropping the event afterwards is valid for an upper bound.
3. **The odd posterior was conditioned on too little data.** Equation (7) uses only the experiment at the specified level. At level zero the posterior identity bounds each expected column from above even if the bad cases are discarded. The loss in total mass is small. All other levels together have a small effect on every column by (6) and (7). This is why the posterior is used as a formula on the selected level, with no assertion that it remains the conditional distribution after selection.
4. **The correction might introduce a forbidden edge or use nonlocal inputs.** Transfers take place only between two columns already in a row's support. Each sending row entry is used only at level zero, where it has a lower bound. The correction itself can be nonlocal. The comparison laws in (14) use deterministic expected deficits calculated before the sample, so both sides of the comparison are local.
5. **A nearly uniform permutation estimate might fail under earlier prescriptions.** The cycle switch uses the full stochastic matrix for mixing. Visits to any previously prescribed rows are debited from the return probability. Both the permutation and reverse cycle identify the original cyclic move. A collision at two interior times a distance $`s`$ apart costs at most $`p_*`$ times the return probability at time $`l-s`$, including the cases where one of the times is an endpoint. The initial and terminal times together are not counted as a collision.
6. **A cap sufficient for one row might remove too much mass overall.** The worst-case bound (19) suffices to keep mass at least $`0.99`$ at every realized observation. The fixed point needs an average loss much smaller than $`\delta`$. The proof separately bounds expected information at the two lowest levels using the expectation in (4). For the selected level-zero list the subprobability calculation includes the likelihood of selection. In particular it does not assume an independent prior for a list already conditioned on having been selected.
7. **The inference rule might change during the transfer.** In (27) and (28), both experiments evaluate the same capped function constructed using $`\widehat p`$. Independent draws from the corrected rows give lower and upper comparisons separately. The small exponential error in (16) is used to compare the actual permutation with independent corrected draws on a sample. Accumulating the polynomial error of (14) on that whole sample would not give the required comparison.
8. **A large tilt might swamp the lower bound.** Equation (26) retains a multiple of $`\mu(b)`$ as well as a multiple of $`U(b)`$. This absorbs the error proportional to $`\mu(b)`$ in (29) after summation. The pair bound always has one uniform coordinate. In Hall's inequality this keeps the intersection term for a small set proportional to its size, including when some pairs are diagonal.
9. **Exceptional labels might have no assigned role.** For each fixed label, the proof uses the actual auxiliary tuple entries to control the sum of the neighbor logarithms in (13). Only 801 distinct keys are possible around any one even role, so the union bound costs at most 801 times the missing fraction. Disjoint samples then give (3) simultaneously. The exceptional cutoff in Hall's argument is eventually below that accessibility bound.

## Scale checks

All parameters are fixed before letting $`d`$ grow. In particular $`10^{-200}`$ is the across-part bound in the sufficiently-large-dimension theorem. The general graph constant is reduced once for partitioning and once to handle the finite initial interval.

| Quantity | Margin used in the proof |
| --- | --- |
| Bad odd list | $`10^{-12}k=100`$ in the exponent compared with $`C\sigma=10^{-27}`$. |
| Highest level | $`0.02 q_J\ge20d`$, which dominates the logarithm of the number of roles. |
| Odd correction | The co-occurrence bound costs at most a factor $`d^{0.0001}`$. The per-column excess is at most $`2d^{-40}`$. |
| Tuple concentration | The crude degree in (11) leaves an effective sample size of order $`d^{190}`$. Even tolerance $`d^{-50}`$ with range $`d^{0.0001}`$ has a tail exponent growing faster than $`d`$. |
| Pair concentration | With the tuples fixed, the exponent in (10) grows at least as fast as a constant times $`N e^{-(0.04+2\lambda)d}`$. In (29) the sample exponent is of order $`e^{(0.01-2\lambda)d}`$. |
| Permutation comparison | Both samples read at most $`e^{0.02d}`$ rows eventually. The relative error on this many prescriptions tends to zero. |
| Low observation mass | The negative log of the first term of (21) is at least $`0.001d\log d`$, eventually exceeding $`\log N`$ by a quantity tending to infinity. |
| Individual access | The exponent $`0.000002`$ for the sample size is between $`0.000001`$ for a single success and $`0.000004`$ for the cutoff. The last is below $`\lambda`$. |

## Reproduction

Run `python3 check.py` from the directory containing this note. The script requires only the Python standard library. The following checks passed on the homelab with Python 3.12.

* All 65,536 two-level failure patterns on the 3-cube give the claimed adjacent-height and selected-level properties.
* A four-by-four nonregular host gives 256 possible ordered lists of two pairs and 16 possible readouts of two neighbors. Exact rational arithmetic checks the posterior normalization, recovery of the first prior, common-neighborhood support and the integral of the inferred pair law with a selection rule involving both hidden and observed data. The relative entropy inequality uses floating point with tolerance $`10^{-12}`$.
* In a six-row weighted permutation example with one prescribed row, 576 positive cycle reversals satisfy the product-weight identity, the forced first reverse step and injectivity. The weights in this check are integers.

The script uses small examples to make the probability identities reproducible. It does not try to instantiate the asymptotic parameters at these small dimensions.
