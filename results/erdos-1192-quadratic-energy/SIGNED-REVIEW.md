# Signed translates, scope and checks

**12 December 2026.** [Proof](SIGNED.md) · [Research version](https://github.com/1337isnot1337/solved-conjectures/blob/98d50f2adf8efea92fd6b48e3e868e08827f21cc/research/erdos-1192-square-mean-bases/SIGNED.md) · [Problem 1192](https://www.erdosproblems.com/1192) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/802) · [Initial proposal](https://github.com/1337isnot1337/solved-conjectures/issues/802#issuecomment-7639387220)

Written partial result by Cinna Davis and OpenAI Codex with author checks. No independent review, external refereeing or Lean verification. The [temporary owner exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) permits publication with that disclosure.

## What this changes

[Erdős (1980), printed p. 99, (10)](https://users.renyi.hu/~p_erdos/1980-03.pdf#page=11) asks for an asymptotic basis of each order with a linear sum of squared representation counts. The [finite reduction](https://github.com/1337isnot1337/solved-conjectures/tree/934fb38cef0a3cab0c2a052336ddeb40d317d3ed/research/erdos-1192-square-mean-bases) makes optimal higher Sidon sets a natural starting point. They have the right order of magnitude for size and energy. A bounded number of translates or reflections preserves those orders. If the resulting sumset missed a power-saving fraction of targets, boundedly many further translates would finish the finite construction.

The joint density theorem shows that for these sets a bounded number of copies leaves a positive proportion uncovered. It also determines the sharp order of growth of the number of copies needed for coverage. The energy lower bound applies to whole unions. The missed-density consequence also allows arbitrary subsets and a vanishing proportion of exceptions. The theorem allows one underlying set per group, so it leaves open combinations of different curves or arbitrary dilations. In particular it gives no superlinear lower bound for arbitrary integer bases.

## Sources and overlap

* [O’Bryant, *Constructing Thick* $`B_h`$ *-sets*, Theorem 3](https://arxiv.org/pdf/2308.12406#page=2) describes the Bose–Chowla and projective Singer sets and their higher Sidon property. [Nathanson](https://arxiv.org/abs/2104.12711) treats finite-field constructions for linear forms. [Forey, Fresán and Kowalski](https://arxiv.org/abs/2301.12878) give the generalized Jacobian context for Sidon sets. The base sets and their unique unordered sums are classical.
* [Carmon and Rudnick](https://arxiv.org/abs/1205.1599) and [Carmon in characteristic two](https://arxiv.org/abs/1409.3694) study shifted polynomial correlations. Here two unknown forms are coupled by rational interpolation. In particular the mixed-sign quadratics in Section 6 can have the very same branch equation. In odd characteristic we use the tangent hyperplane to recover the parameters of a general branch point. In characteristic two with distinct nodes we use the cofactor support and a restriction to a coordinate face. The absolute point estimate is [Cafure–Matera](https://arxiv.org/abs/math/0405302), as recorded in [Slavov, Theorem 3](https://arxiv.org/pdf/1703.05062#page=2).
* [Ruzsa](https://doi.org/10.1007/BF01302934) settles order two. For that order one positive and one negative summand have no nontrivial splitting condition. [MacKenzie](https://doi.org/10.5281/zenodo.24896112), [Henriksson](https://doi.org/10.5281/zenodo.24988780) and the [December weak-tail bound](https://github.com/conjectures-io/conjectures-contribution/pull/183) address general bases, including bounds stronger than the cost proved here for this restricted construction. The logarithm squared is an obstruction in this class.
* The [graph theorem](PROOF.md) gives an energy threshold based on degrees. It does not distinguish signed translates by coverage. The exact-factorization obstruction on cyclic prime powers instead assumes unique mixed representations. Neither supplies these asymptotic densities.

### Bounded search

I rechecked the [problem and forum](https://www.erdosproblems.com/forum/thread/1192), the [working report](https://www.erdosproblemaday.com/report/1192), [Wilder’s necessary bounds](https://github.com/jaredwilder/erdos1192-representation-energy), the problem wiki, [formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1192.lean), [order-two proof record](https://github.com/google-deepmind/formal-conjectures/pull/8477), December contributions and project records on 11–12 December. The research index in Open Math Agents contained subproblems and the Rényi and Ruzsa variants. The related Mathlib and public formal-library search produced no full higher-order result. The order-two theorem and the logarithmic results do not give a linear moment at higher orders.

I extended the [earlier search](REVIEW.md) with signed, translated, reflected and higher Sidon sets, finite additive bases, Bose–Chowla, Singer, moment curves, generalized Jacobians, covering, rational interpolation, monodromy and simultaneous splitting. This included web and arXiv searches, DataCite, Hexagon, Palomar and GitHub results and repositories, with a separate refresh by author, number and square-mean formulation. Some compound queries were rejected or rate-limited, so I reran the GitHub searches and used shorter terms as well. The earlier citation check included 43 records for Ruzsa, with incomplete forward coverage of the 1980 source. On this evidence I found no prior resolution of the exact basis question or of these signed covering bounds. This is a bounded comparison.

I compared main at 68cd93d75, research through a4d169a31, and open and closed issue and PR results. [The extension problem](https://github.com/1337isnot1337/solved-conjectures/issues/1122) concerns retaining a specified prefix, and [the linear-form problem](https://github.com/1337isnot1337/solved-conjectures/issues/798) concerns bounded multiplicities. The existing publication path for this question is [#1529](https://github.com/1337isnot1337/solved-conjectures/pull/1529). The additional theorem belongs in that same partial entry.

## Audit of the proof

1. Work in projective unit classes. Proportional representatives give the same test because a constant can be absorbed in one of the interpolated forms. Congruences are imposed modulo the entire polynomial, including multiplicities. In the dimension count for a common factor, allowing the other roots of the common factor to vary contributes no extra target dimensions. Once the reduced pair and divisor of the modulus are fixed, the ratio modulo the reduced modulus is fixed.
2. The tangent calculation is in the quotient by the scalar line. The logarithmic derivatives of the curve have independent evaluation vectors at any $`r-1`$ distinct parameters off the nodes. The recovery argument first uses nonzero individual weights in the field, then compares integer differences of weights. In particular weight difference three in characteristic three cannot be discarded using only differentiation.
3. In characteristic two we always use the reduced discriminant. Restriction to an evaluation hyperplane has a distinguished linear factor except for the possible interchange of two such factors in degree three. Squaring a diagonal symmetry removes that interchange. The reciprocal boundary calculation uses the leading term in a cofactor variable, so the smaller interpolation problem loses one denominator degree.
4. For the shared quadratic divisor, testing nonsquareness after setting a coordinate to zero is legitimate at its smooth generic face section. One numerator becomes a square there. For the other, the ratio of its constant and leading coefficients is a coordinate of a projective line, with a simple zero. Thus adjoining the first root does not split the second polynomial locally.
5. The joint Galois argument needs a separate transposition in each factor. Merely having a full group for each individual polynomial would not suffice. The proof isolates these transpositions after completing at the divisors, and then conjugates them inside the joint group.
6. For the growing list of tests, a point estimate with an unspecified dependence on the number of equations would not suffice. The hypersurface in Section 7 has fixed ambient dimension and degree at most exponential in the number of tests. Removing content before bounding the exceptional locus avoids counting whole vertical fibers at the cost of an extra factor of $q$.
7. The offsets for the upper bound use the distinct unordered sums of $`r-1`$ elements of the chosen small subset. Randomness enters only after these offsets are fixed. For the energy lower bound we use only a small subfamily of distinct copies, so no control of overlaps in very large unions is needed.

## Reproduction

Run from the directory containing the proof.

```sh
python3 check_signed.py
g++ -std=c++17 -O3 -Wall -Wextra -pedantic signed_counts.cpp -o ./signed_counts
./signed_counts
```

[The Python checker](check_signed.py) forms signed product sets directly in nine quotient rings. It separately solves for the denominator using the high coefficients of the product with the target. The two methods agree on all 10,840 full-rank tests. The checker records 342 deficient-rank cases separately. The examples include irreducible, split and repeated factors and orders three through five. In the split binary fields of sizes 8, 16 and 32, the four nodes indexed by 0, 1, 2, 3 have complementary differences equal. The mixed-sign quadratics share a branch equation. Both tests still exhibit all four joint outcomes.

[The optional C++ check](signed_counts.cpp) uses only exponent triples and the four signed sumsets for these nodes. It takes about 134 MB of array storage at the largest size. The first three binary counts and the prime-field count at seven agree with Python. Examples from the run follow.

| Field size | Missed | Group size | Missed fraction |
| ---: | ---: | ---: | ---: |
| 32 | 8,768 | 29,791 | 0.294317 |
| 128 | 412,652 | 2,048,383 | 0.201453 |
| 256 | 3,113,140 | 16,581,375 | 0.187749 |
| 503 | 22,722,675 | 126,506,008 | 0.179617 |
| 512 | 24,087,344 | 133,432,831 | 0.180520 |

The limiting missed fraction $`25/144`$ for this example is from the proof. The finite counts do not establish the limit.
