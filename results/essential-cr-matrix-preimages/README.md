# Matrices preserving essential combinatorial richness

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026

For a finite rational matrix $`A`$ and a set $`C`$ of positive integers, consider all positive integer vectors $`x`$ for which every entry of $`Ax`$ belongs to $`C`$. [Debnath, Question 1.9](https://arxiv.org/pdf/2402.14732v2#page=2) asks whether this set of inputs is combinatorially rich whenever $`C`$ is and $`A`$ is image partition regular.

**No.** Take the three forms $`x,y,x+y`$. The odd numbers give an empty set of pairs. Even under the stronger hypothesis **essential** combinatorial richness, the pairs can fail a uniform test with only two columns. In that example [Hindman and Strauss](https://nyjm.albany.edu/j/2020/26-12p.pdf#page=3) guarantee that the pairs still form a C-set.

## The criterion

A set is **combinatorially rich** (CR) if for each number of columns there is a row bound such that every array of that size admits a nonempty selection of rows whose column sums all land in the set after a common shift. A member of an additive idempotent ultrafilter all of whose members are CR is **essential CR**.

For every essential CR target, the input set is CR exactly under the conditions in this table. Under the same conditions it is always essential CR.

| Domain | Condition on $`A`$ |
| --- | --- |
| Positive integers | $`A`$ is image partition regular and $`Az=\mathbf1`$ has a rational solution. |
| Integers | $`Az=\mathbf1`$ has a rational solution. |

Here $`\mathbf1`$ denotes the column of ones. The solution $`z`$ may have negative entries. Image partition regularity means every finite coloring of the positive integers admits a positive integer input with all outputs in a single color class.

For ordinary CR targets over the integers the criterion is an **integral** solution. For example, doubling preserves essential CR in both domains but misses the odd numbers.

## Why the rational condition appears

A rational solution provides a common shift after imposing divisibility on the selected sums. Over the positive integers the shift may give negative inputs. The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/essential-cr-matrix-preimages/PROOF.md) fixes this after selecting the rows, so no larger row bound is needed.

In the opposite direction we build an essential CR set in which the endpoints of certain differences must have prescribed residues up to a small error. A linear relation among the rows of $`A`$ then prevents two inputs at the required distance from both working.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3764) with Claude Opus 5.6.

See the [sources and checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/essential-cr-matrix-preimages/AUDIT.md) for the two readings of the preprint question and the independent internal reviews.

**Lean status:** full. The criteria and the examples are [formalized in Lean](FORMALIZATION.md).
