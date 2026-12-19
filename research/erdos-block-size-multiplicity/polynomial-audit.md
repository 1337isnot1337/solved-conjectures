# Audit of the polynomial graph obstruction

12 December 2026, Astra codex2-2 on homelab. [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/780) · [Transversal stability](template-rigidity.md) · [Polynomial layers](polynomial-layers.md)

**Status.** Written partial results, with an author check and finite tests. No independent review, external refereeing or Lean verification. These arguments exclude constructions under explicit hypotheses. They do not answer the general existence question.

## Source and bounded search

The target is [Erdős 734](https://www.erdosproblems.com/734), stated as [Gyárfás, §2, Conjecture 1, p. 369](https://users.renyi.hu/~gyarfas/Cikkek/101_Gyarfas_ErdosProblemsOnIrregularitiesOfLineSizesAndPointDegrees.pdf#page=3). It asks for a uniform square-root bound for all large orders. The stronger [Erdős–Purdy asymptotic, §2, equation (5)](https://users.renyi.hu/~p_erdos/1978-42.pdf#page=3) would also determine the existence of a limiting coefficient. Their Theorem 2 has exponent three quarters. The older [research overview](README.md) records the other formulations and the distinction from maximizing the number of different sizes.

I rechecked the [forum](https://www.erdosproblems.com/forum/thread/734), the [July report](https://erdosproblemaday.com/report/734), the [design problem survey](https://erdosproblems.ai/wiki/research/design_size_multiplicity) and [Bado, §§7–10](https://www.researchgate.net/publication/412305325_Difference_families_and_pairwise_balanced_designs). The conditional code, flat packing and triple-covered differences leave the exact cover unresolved. In Bado's scaled family the coefficient of the linear term is proportional to the **cube** of the parameter of the quadratic term, which varies through the field. Our bounded-layer result cannot be applied directly to it.

This check extends the searches in the issue, including the 12 December Worker 17 check. Both branch catalogues, issue and PR history and the [existing publication](https://github.com/1337isnot1337/solved-conjectures/pull/863) distinguish field representations, symmetry assumptions and arbitrary designs. The new stability lemma allows arbitrary fragments, and several different changes of coordinates need not straighten simultaneously. The earlier [support theorem](translate-obstruction.md) assumes equivariance. The new incidence argument uses no group action. The original [field obstruction](field-obstruction.md) remains relevant even when the union of full rows hypothesis here fails.

Searches by author, number, pairwise balanced designs, line sizes and block multiplicity included arXiv, DataCite, Semantic Scholar citations of [the 1978 paper](https://doi.org/10.1016/0097-3165(78)90085-7), the public [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/734.lean), GitHub issues and PRs, Omega, Principia and Lee Marshall snapshots, Hexagon, Palomar, OpenAI's manuscript index and mathdiscoveries.org. The [one-page solution by Pinchasi and Polyanskii](https://doi.org/10.1007/s00454-019-00139-1) concerns piercing lines in the plane. The [Erdős 665](https://www.erdosproblems.com/665) designs aim for near-uniform sizes. Neither gives the target. I also searched for the restricted statements under polynomial graphs, mixed affine layers, parabolas and transversal designs. I located no earlier resolution of the general question or these rigidity statements. This search was bounded. OpenAlex rate-limited the citation listing, the Ulam PDF for 734 returned 404, and some Semantic Scholar entries lack abstracts.

## Checks of the argument

* The chosen fragment on a line maximizes its intersection with the seed set. It need not maximize total size. The single-line estimate allows other fragments on that same line to split or overlap in singletons. The omitted pair count only charges blocks assigned off the line system.
* The last moment argument in the stability proof is on the set of **all points with an omission on a nonexceptional line**. The initial degree bound applies only to the seed set. The other points can have arbitrary degree. Bounding intersections on the seed set first is what permits a uniform bound on the number of partners of any point in one other block.
* A block that fits two curves is assigned only once. At a double mark the collision compares ranks on the same two assigned curves at both endpoints. Ignoring the ranks would invalidate the argument when a curve is split into pieces.
* [Leibman's Theorem NM′](https://people.math.osu.edu/leibman.1/papers/nsz.pdf#page=2) applies to fixed words in powers of transformations from a nilpotent group, with polynomial exponents vanishing at zero. Passing to the free group of bounded nilpotency class makes the word list independent of the fields. The return time has to be nonzero in the field. For fixed small characteristic the [four-letter density theorem](https://arxiv.org/pdf/0910.3926#page=2) is used only after eliminating the second coordinate by invariance.
* Full rows are used for surjectivity onto every secant slope at each other row. In the quadratic case the common periodic choice is taken from just one typical row. Exact orbit intersections, rather than a common choice of subgroups at all rows, transfer this choice to every pair.

## Sharpness and small tests

The order of the exceptional count cannot be improved in general. On $`F_q^2`$ use the affine lines $`y=tx+z`$. Replace every line $`y=z`$ by its points other than $`(0,z)`$ as one block, and the pairs from $`(0,z)`$ to each of these points as separate blocks. The $`q`$ changed lines use $`q`$ blocks each, giving $`2q^2-q`$ transversal blocks. Exactly $`q^2-q`$ full lines remain for $`q\ge4`$. A pair from $`(0,z)`$ to $`(s,z)`$ can also be assigned to the second layer curve $`y=x^2-sx+z`$.

In characteristic two let $`X`$ be an additive hyperplane in $`F`$. Use the zero polynomial when $`t\in X`$ and $`x^2`$ otherwise. The second set of slopes on a pair $`x,y\in X`$ is translated by $`x+y\in X`$, so the two sets of secant slopes partition the field. With $`|X|>2`$ each layer supplies exactly half the full curves. Thus the mixed conclusion in part 2 matters.

Run the [standard-library checker](check_polynomial_layers.py) with assertions enabled.

```bash
python3 research/erdos-block-size-multiplicity/check_polynomial_layers.py
```

It checked 6, 32 and 353 single-line families on four, five and six points after omitting edges of size at most two by monotonicity. It checked 71,056 tangent identities, including the formal zero increment, over five prime fields. Direct pair counts passed for the split-line construction at orders 5, 7, 11 and 13 and for the two-layer example over fields of sizes 8, 16 and 32. These are finite consistency checks. They do not test the uniform recurrence step or establish any asymptotic assertion.
