# Verification of the sharp triangle degree sum

**12 December 2026.** This is the author's mathematical self-audit of the [full estimate](PROOF.md). The proof includes finite computer-assisted exclusions. There has been no independent mathematical review, external refereeing or Lean verification. The [temporary owner instruction](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) permits publication with this disclosure. See [the source review](sources.md) for scope, credit and limitations.

## Reproduce the checks

In this result directory, use Python 3.12 with SymPy 1.14.0 and NumPy 2.2.6, and a C++17 compiler with signed overflow checks. Leave assertions enabled. No solver, search service or external proof data is needed.

```sh
set -eu
for file in check.py check_two_blocks.py check_top_edge.py check_witnesses.py check_price_balance.py check_identities.py check_equal.py
do
    python3 -I -B "$file"
done
work=$(mktemp -d)
g++ -std=c++17 -O3 -Wall -Wextra -Wpedantic -fsanitize=undefined -fno-sanitize-recover=all check_unequal.cpp -o "$work/check"
"$work/check"
rm "$work/check"
rmdir "$work"
```

| Step | Scope of the check |
| --- | --- |
| [Optimizer](check.py) | Rational root isolation, sign and feasibility checks, boundary calculations, local derivatives |
| [Partition](check_two_blocks.py) | All 3,321 unordered pairs of tensor coefficients, with exact degree-four interpolation and subdivision |
| [Top edge](check_top_edge.py) | Two positive cubic expansions on the triangle of parameters |
| [Witnesses](check_witnesses.py) and [price balance](check_price_balance.py) | Symbolic reductions and identities in the two measures |
| [Additional identities](check_identities.py) | Threshold choice, partition polynomial, Hessian, vanishing discriminant and the two interval expansions for the price test |
| [Equal endpoints](check_equal.py) | Integer replay of [the full tree](equal.tree), 121 fine, 42 coarse and 15 scalar leaves |
| [Unequal endpoints](check_unequal.cpp) | Exhaustive outward-rounded subdivision, 12,167,759 terminal boxes |

## Points checked in the argument

* **Extremization.** A putative finite counterexample gives a compact optimization in that same dimension. Padding after deleting zero masses or merging the minimum class preserves maximality. Scaling down the positive entries gives strict descent on tight constraints, including triples containing repeated indices. After merging, a newly opened edge incident to the minimum cannot create an inadmissible triangle. Every edge with the largest possible sum already has that unique minimum as its common neighbor.
* **Counting.** The argument distinguishes positive support from fractional adjacency. In particular, the top-pair identities outside the minimum integrate $`1-W_{i\cdot}-W_{j\cdot}`$. The signed count charges negative contributions in the two parts to disjoint missing cross pairs. On moving vertices the witness sets remain in their original parts, and two moved vertices cannot themselves make an exceptional edge.
* **Sharp scalar step.** For the two critical Bernstein coefficients the polynomial vanishes inside the range. The analytic discriminant argument retains equality. Only the remaining ranges use the rational enlargement of the parameter. The exact binary subdivision has no sign tolerance.
* **Equal endpoints.** Sampling and marking are independent conditional on the indicated data. Bins may share endpoints in their closures. The check of strict feasibility precedes use of the closed vertices, and the twelfths grid follows from pinning the labels with at most three linked positions. Every weighted row sum is strictly positive on every permitted column in its leaf. Bounds on the signed integer arrays and dot products are in [the certificate description](equal.md#certificate-and-replay).
* **Unequal endpoints.** The selected top pair maximizes the loss among pairs sampled with the minimum. This supplies the averaging inequality and the bound on the loss of the whole paired submeasure. The quadratic estimate and the count of neighbors above the smaller endpoint use the same maximum vertex. The alternatives for the exceptional neighbor cover their common boundary. When $`v=1`$ the tests dividing by $`1-1/v^2`$ are omitted.
* **Rounding.** An exploratory version truncated the final division in an upper bound on $`\lambda`$. The submitted checker rounds up in that division. The entire corrected box was replayed using GCC 13.3 with undefined-behavior checks. A second run used Clang 17 with `-fsanitize=undefined -fsanitize-trap=undefined` and changed only the seven subdivision weights to `{151, 59, 4, 13, 3, 24, 11}`. It excluded 12,416,853 terminal boxes. Both runs left zero undecided boxes. They test the same mathematical inequalities.
* **Large orders.** Rounding at a fixed positive perturbation would only show an asymptotic upper coefficient. In [the construction](PROOF.md#upper-bound-at-every-sufficiently-large-order) the fixed additive surplus in the regular class pays for all row, column and part-size errors at once. A triangle internal to the regular class also meets the upper bound.

The scripts check the finite arithmetic and the identities stated here. The reductions from graphs to the tested inequalities require the written arguments.

## Preceding cut and local results

The cut argument first appeared in [87de58e8b](https://github.com/1337isnot1337/solved-conjectures/commit/87de58e8b4f87d476195e7d5830c75661deed23c). The local argument followed in [db7f6d151](https://github.com/1337isnot1337/solved-conjectures/commit/db7f6d1514711e7b7e96cc1278cafeaf49bf5e5f). Development and mathematical self-review by OpenAI Codex in Cinna Davis's research project. Credit for the prior examples and optimization belongs to the authors listed in the [source notes](sources.md).

### Points checked in the argument

1. **Ambient degrees.** Every degree and every mass has the same denominator, the order of the original graph. Internal edge integrals on a single class count both orientations. The threshold $`e(G)\gt n^2/4`$ corresponds to normalized mean degree strictly above $`1/2`$.
2. **Coverage.** The cut argument proves a statement about an exterior edge and the mean on an independent set. To infer a triangle of that sum, one needs a suitable common neighbor. We checked that the proof uses that hypothesis only in this implication. The local theorem does not invoke it.
3. **Charging.** For positive excess $`z`$ the amount sent per unit mass is at least $`z`$. On the receiving side the negative term in (1) of the [cut proof](cut.md) comes from a set of mass at least $`c+s`$, not just one edge. The essential supremum argument uses only almost-everywhere bounds. The cases $`s=0`$ and $`c\le0`$ have separate arguments.
4. **Scalar domain and equality.** The inequality $`D\ge1/2`$ supplies the upper side of the feasible polygon. The sign of the Hessian determinant dictates when a boundary check is needed. The optimized double root determines the four masses. Rational block approximations preserve a strict excess of edges only after perturbing the final weight.
5. **Arbitrary supports in the local theorem.** The forbidden pairs follow from strict degree gaps and common-neighbor counts. They are not assumed absent. The proof bounds the two triangle averages even if all the missing edges are concentrated in a small set. It replaces the possibly small internal edge integral on $`W`$ by a coefficient bounded away from zero, using convergence of the class mean.
6. **Exceptional vertices.** The estimate $`r\int_i |d-D_i|=o(r)`$ is uniform in the location of the exceptional edges. It does not require an upper bound on the ratio of the within-class error to $`r`$. The final cases use only the three pairs known to become complete. The term $`o(J+r)`$ is zero if both errors vanish. The equality calculation retains the variance terms, which must then vanish individually.
7. **[Regularity criterion](regularization.md).** The compact optimization permits positive diagonal entries. Repeated indices are counted with multiplicity both in the triangle constraint and its derivative. A formerly zero entry can be varied only when every new triangle it can create is strictly safe. The converse moves the mixing parameter before rounding, which gives slack even for triangles meeting a block twice. The maximum-value argument counts positions of a random triangle, so it remains valid for repeated indices.
