# Review of the cluster bound for Erdős 838

**12 December 2026.** The [proof](CLUSTERS.md) is a partial theorem on
[the existing total-count problem](https://github.com/1337isnot1337/solved-conjectures/issues/832).
The original question on [pp. 52–53 of Erdős, 1978](https://users.renyi.hu/~p_erdos/1978-44.pdf#page=2)
and its [current formulation](https://www.erdosproblems.com/838)
concern the minimum over **all** point sets. This work settles the
leading coefficient under a hierarchy hypothesis and gives a necessary
condition on arbitrary sequences attaining the global lower limit.
[Later work](README.md) proves convergence. The exact value of the limit remains open.
Written with OpenAI Codex in Cinna Davis's project. The review and
finite checks here are by the author. No independent or formal proof
verification or external acceptance is claimed.

## What is covered

* [Savova, *Point sets with few convex subsets*, September 2026, \6](https://github.com/NikolSavova/erdos-838-convex-subsets/blob/521592279838/paper/main.pdf)
  already proves the upper coefficient one half, as well as the sharp
  lower coefficient for mirror-decomposable sets. Her proof there
  uses the product of the two chain counts. We rely on her upper bound.
  The new lower argument handles interleaving, unbalanced splits,
  independently directed clusters and growing arity. For her class
  her error estimate is better.
* [The earlier varying-template argument](FLAT-SUBSTITUTION.md)
  explains the barrier to repeating a common input across one level,
  using one internal chain per type. It leaves open the possibility
  of different templates at different nodes of the same level.
  Theorem 1 rules out an improvement from this variation under its
  secant and arity conditions. In particular the input chains of the
  two types can now come from the **same** group even when the groups
  have different order types.
* [Rafik Zeraoulia, July 2026](https://doi.org/10.13140/RG.2.2.16543.52640),
  especially \\5–7, treats weighted convex transversals and
  Horton-separated trees. Definition 7.1 permits interleaved children.
  The mass and window hypotheses for the transversal estimates involve
  stable families, such as a convex quotient or a cup or cap of
  centres. Lemma 3 does not require such a family. It first samples
  representatives and then exposes all but one group. It only needs
  the stated control on the signs at pairs **within** a group.
  Theorem 1 applies to a recursively Horton-separated tree reaching
  singletons, with no hypotheses on stable windows or layer masses.
* [Wu, 2 December 2026](https://doi.org/10.5281/zenodo.24741749)
  treats two-colourings reducing maximum convex size in a recursively
  separated class. The claim here concerns the total count. The
  [small-instance minima](https://github.com/rohanarun/erdos-838-convex-polygon-minima)
  also address a different question.
* Equation (4) uses the [earlier extraction](LOWER.md), which adapted
  the geometric selection argument of
  [Hu, Shao and Shen](https://arxiv.org/abs/2611.29344). Using the
  comparison of unrestricted minima alone would be insufficient for
  a lower bound on a subclass.

## Points checked in the argument

1. General position is only needed for incident edge ties in the
   sweeps. If the joining slope lies between the marks, a strict
   inequality already holds in a final first-path coordinate. Grouping
   by first-word length is important. For abscissas $`0,\ldots,5`$ and
   heights $`0,2,5,5,2,0`$, mark the first three by $`-4`$ and the last
   three by $`4`$. The total length is two at all six points. Thus
   dropping the factor $`H+1`$ in Lemma 2 without other changes would
   give a false inequality.
2. Group deletion is simultaneous. The averaging fixes a subfamily
   before fixing the target group and exposes the exterior samples
   before choosing the two extreme representatives. The surviving
   groups need not be identical for the two choices. Their exterior
   representatives are taken from the same fixed sample.
3. The four lengths are fixed **after truncation**, so the two left
   arms of one choice and two right arms of another give the exact
   total. They are disjoint outside the inserted set. Only the
   selected extremes have to bracket the insertion. A turn at an
   exterior vertex could fail if we used the same arbitrary
   representative on both sides. The monotonicities in Lemma 3
   explain why the two extreme choices work. Singleton insertion
   uses an extra point of the original group, which need not qualify.
4. The output probability bound is taken in the original independent
   experiment, with no conditioning on survival, the set of qualifying
   points or the success event. One sample contributes distinct
   chain pairs by restriction to the target group. The two inserted
   chains need not have shared endpoints.
5. The extraction for (5) is applied to the union of the chosen
   groups. This ensures that trimming after extraction preserves
   their two exponents even for a sparse family. For the stronger
   assertion about the number of groups with few exceptions, removing
   other groups can only reduce the number of exceptions.
6. The height argument allows interleaving. It uses abscissas along a
   path and both monotonicities, since an exterior point can lie
   between two members of a child. The loss in the size of the
   stopped parts is logarithmic in the arity and height. The iteration
   keeps all error bounds in terms of the original $`L`$.

## Reproduction and scope of the searches

Run the [finite checker](check_clusters.py) from the repository root.

```sh
python3 results/erdos-hammer-838/check_clusters.py
```

It uses rational slopes. For every permutation of the six heights
$`7^i`$, $`0\le i\lt6`$, it compares the two path sweeps with direct
chain enumeration in every incident gap. It checks 388,800 pairs of
points with marks for the prefix and endpoint alternatives. It also
verifies the six-point obstruction above. For 96 configurations in
each of two layouts it tests every admissible pair of arms at the
two insertion extremes and every internal chain between them.
The run checked 68,832 separated and 26,760 interleaved substitutions.
In the separated layout a line through two exterior points on either
side actually crosses the inner set in the sense of having points
on both sides. These tests exercise local assertions. They do not
prove the asymptotic estimates.

On 12 December I repeated the [lower-bound search](LOWER-REVIEW.md)
with queries for decomposable sets, Savova, cluster substitutions,
convex-subset counts, cup and cap bounds, allowable sequences and
sorting networks. I checked the primary reference, forum, working
report, both project branches, open and closed issue and PR searches,
the formal source, personal repositories and the
[venue list](../../docs/prior-art-venues.md), including DataCite,
Palomar, Hexagon, the Omega and Principia repositories, manuscript
collections, AI trackers, GitHub and arXiv. The project matches are
the existing problem, its original publication and its current
lower-bound handoff. The repository issue numbered 838 concerns an
unrelated graph polynomial. The Semantic Scholar citation queries
returned 81 entries for Suk and zero for Hu, Shao and Shen in the
successful refresh. The latter paper is recent. Some API calls were
rate-limited, some recursive trees were truncated and the Ulam PDF
URL returned 404. The citation and social-media searches are
incomplete. I found no earlier proof of the two theorems in the
material checked.
