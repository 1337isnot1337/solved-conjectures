import Conjectures.SymmetricPowersFixedDegree.Basic
import Conjectures.SymmetricPowersFixedDegree.Spectral
import Conjectures.SymmetricPowersFixedDegree.Search
import Conjectures.SymmetricPowersFixedDegree.MinPoly
import Conjectures.SymmetricPowersFixedDegree.Nilpotent
import Conjectures.SymmetricPowersFixedDegree.Hyperbolic
import Conjectures.SymmetricPowersFixedDegree.TraceForm
import Conjectures.SymmetricPowersFixedDegree.Algebra
import Conjectures.SymmetricPowersFixedDegree.LowDegree

/-!
# Powers of polynomials as characteristic polynomials of symmetric integer matrices

Partial formalization of `results/symmetric-powers-fixed-degree`.

The main theorem of the written proof, that every degree `d ≥ 1` has an exponent bound `B_d`, is
stated as `FixedDegreeTheorem` but **not proved**: its proof rests on the effective
equidistribution theorem of Einsiedler, Lindenstrauss, Mohammadi and Wieser for adelic periods of
spin groups, Hasse–Minkowski over number fields and the local transfer lemma, none of which is
available here.  No published theorem is assumed as a hypothesis.

Proved here:

* `Basic`: definitions; direct sums; order `m * deg f` of a realizing matrix; leading
  coefficient `±1`; invariance under negation; the single test exponent `B !`.
* `Spectral`: all roots of a realizable polynomial are real; every entry of a realizing matrix
  is bounded by any bound for the moduli of the roots.
* `Search`: a Cauchy-type root bound; for a fixed exponent the candidates form a finite set, and
  with an exponent bound realizability in degree `d` is equivalent to a search over an explicit
  finite set of matrices, so `FixedDegreeTheorem` would reduce each fixed degree to a finite
  search (`realizable_iff_search`, `exists_search_of_fixedDegreeTheorem`).
* `MinPoly`: a symmetric integer matrix is annihilated by every `g` such that its characteristic
  polynomial divides a power of `g`;
  for `f` irreducible over `ℚ`, realizability is equivalent to being the minimal polynomial of a
  symmetric integer matrix.
* `Nilpotent`: the nilpotent approximation of the local transfer lemma (LOCAL.md §1).
* `Hyperbolic`: `-1` is a sum of four squares in `ℤ_[p]`; a matrix `U` with `Uᵀ U = -I₄` whose
  graph `{(x, U x)}` is totally isotropic for the eight-copy unit form (its rank is not stated);
  the graphs of `U` and `-U` pair by `2 I₄` (PROOF.md §2).
* `TraceForm`: the `E`-valued form `b` defined by the trace identity (PROOF.md §2).
* `Algebra`: finitely many overorders, finitely many subgroups of bounded index in `ℤ^r`, the
  bracket of blocks in `𝔰𝔬` (PROOF.md §1, §4), and the two-by-two check of REVIEW.md.
* `LowDegree`: exponent bounds `1` in degree one and `4` in degree two; the minimal polynomial of
  a realizing matrix (PROOF.md §1).
-/
