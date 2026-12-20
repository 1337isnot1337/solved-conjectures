# Lean formalization of the walk and marking theorems

The module `GdnPrimitivityWalks` formalizes [Theorem 1 and Theorem 2 of the walk note](walks.md),
including the spectral gap-count step (5). Nothing is assumed: the only axioms used are
`propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` and no native computation.

[Lean source](../../lean/Conjectures/GdnPrimitivityWalks.lean)

## Objects and hypotheses

- Matrices are `A : Matrix ι ι ℝ` over any finite vertex type `ι`, and the order
  $`n`$ is `Fintype.card ι`. The support digraph has an arc $`i\to j`$ exactly when $`A_{ij}>0`$.
- `IsWalk A w d` says that `w : ℕ → ι` is a walk of length $`d`$ in the support digraph. Its
  visited set is `visited w d`, the image of $`\{0,\dots,d\}`$, so $`s`$ is its cardinality and
  the number of repeated visits is $`r=d+1-s`$.
- `Hyp A` bundles the standing assumptions of the note: entrywise nonnegativity, real
  nonnegative spectrum, $`n\ge2`$ and strong connectivity (for all $`i,j`$ some power has a
  positive $`(i,j)`$ entry). The spectrum condition is stated as `A.charpoly.Splits` together
  with nonnegativity of every root. `Hyp.of_complex` derives it from the eigenvalue form: every
  complex root of the characteristic polynomial has zero imaginary part and nonnegative real part.
  Zero and repeated eigenvalues are allowed and diagonalizability is not assumed.
- `OnCycle x g` means that $`x`$ lies on a simple directed cycle of length $`g`$.
  `initSet A` is the set of vertices on cycles of length one, two or three. `Markable A M` is
  the marking procedure as an inductive predicate: start from `initSet A`, then add a vertex
  lying on a simple directed cycle all of whose other vertices are already marked. The
  hypothesis of Theorem 2 is `Markable A Finset.univ`.
- `dist A u v` is the length of a shortest walk from $`u`$ to $`v`$ in the support digraph.

## Theorem 1

`theorem1_general`: under `Hyp A`, for a walk $`W`$ of length $`d`$ visiting $`s`$ vertices,
$`(A^m)_{W_0W_d}>0`$ for every $`m\ge d+2(n-s)`$. This is bound (1).

**Lean excerpt**

```lean
theorem theorem1_general {A : Matrix ι ι ℝ} (hyp : Hyp A) {W : ℕ → ι} {d : ℕ}
    (hW : IsWalk A W d) {m : ℕ}
    (hm : d + 2 * (Fintype.card ι - (visited W d).card) ≤ m) :
    0 < (A ^ m) (W 0) (W d)
```

- `theorem1_cycle`: if a visited vertex lies on a closed walk of length $`g\ge2`$ (in particular
  on a directed cycle of length $`g`$), positivity holds for every
  $`m\ge d+g\lfloor(n-s)/2\rfloor`$.
- `theorem1_loop`: if a visited vertex has a loop, positivity holds for every $`m\ge d`$.
- `theorem1_short_cycle`: if a visited vertex lies on a closed walk of length $`g\in\{1,2,3\}`$,
  positivity holds for every integer $`m\ge\lfloor(3(n-1)-(d-3r))/2\rfloor`$. This is bound (2).

The proof follows the note. With $`S`$ the visited set, `Rser A S` is the power series
$`R(x)=\det(I-xA_{S^c})/\det(I-xA)`$. The complementary determinant is computed from the
matrix with the rows and columns of $`S`$ set to zero. Its coefficients `bco A S j` satisfy a
Newton recurrence with input $`\mathrm{tr}(A^k)-\mathrm{tr}(A_{S^c}^k)\ge0`$, which comes from
Jacobi's formula (`derivative_charpolyRev`). Consequently they are nonnegative. The positive ones
form an additive monoid that contains every length of a closed walk meeting $`S`$, and each
positive coefficient $`b_j`$ gives a walk of length $`d+j`$ from $`W_0`$ to $`W_d`$
(`walk_of_bco_pos`). The charge bound (5) is proved as `alt_bound`: the coefficients of
$`x^{s-1}R(x)`$ admit no weak sign alternation of length greater than $`n`$. Its proof uses
the factorization of $`\det(I-xA)`$ over the positive eigenvalues, a discrete Rolle theorem for
sequences annihilated by $`\prod(E-\lambda_i)`$ with $`\lambda_i>0`$ (`rolle`,
`alt_length_le`) and the degree bound $`n-s`$ for the complementary determinant. In the note,
Rolle's theorem is applied to an exponential polynomial; here the same count is made directly on
the integer samples. `missing_lt` and `missing_cycle` give the two gap counts used in the proof
of Theorem 1.

## Theorem 2

`theorem2_entry`: under `Hyp A` and `Markable A Finset.univ`, for all vertices $`u,v`$ the entry
$`(A^m)_{uv}`$ is positive for every
```math
m\ge\left\lfloor\frac{3(n-1)-\mathrm{dist}(u,v)}{2}\right\rfloor .
```
`theorem2_index` gives positivity of every entry of $`A^m`$ for all
$`m\ge\lfloor3(n-1)/2\rfloor`$, so the primitivity index is at most $`\lfloor3(n-1)/2\rfloor`$.

**Lean excerpt**

```lean
theorem theorem2_index {A : Matrix ι ι ℝ} (hyp : Hyp A) (hmark : Markable A Finset.univ)
    {m : ℕ} (hm : 3 * (Fintype.card ι - 1) / 2 ≤ m) (u v : ι) : 0 < (A ^ m) u v
```

The witness invariant (7) is `Wit`, and `witness_of_markable` proves it by induction over the
marking order. Each pair of vertices in the current induced subgraph gets a walk inside it that
visits an initially marked vertex and satisfies $`d-3r\ge\mathrm{dist}`$. Distances in the
induced subgraphs are `distIn`. The cases with a new endpoint, two old endpoints that were
previously disconnected, and the pair $`(z,z)`$ through the marking cycle are handled as in the
note.

The corollary is `theorem2_index_of_covers` for nested cycle covers (an ordering of the
vertices in which every prefix has a permutation all of whose arcs are present) and
`theorem2_index_of_minors` for nonzero leading principal minors after a simultaneous
permutation of rows and columns.

## Not covered

- The arbitrary-order bound $`\mathrm{MIP}_n\le2n-2-\lceil(\sqrt{4n-7}-5)/4\rceil`$ of the
  [general note](general.md) is not formalized. The gap count it uses is available here as
  `alt_bound`, but the cycle-length bound, the distance-ball argument and the padding cases
  are not.
- The computer-assisted exact maxima for orders 10 through 15 in the [finite proof](finite.md),
  the [variation theorem](variation.md) and the [boundary family](boundary.md) are not
  formalized.
- Sharpness is not formalized. Newton's triangle chain is a literature lower bound, and the
  equality statements depend on it.
- The theorems concern the hypotheses of the note: nonnegative real spectrum, without
  diagonalizability. The original question restricts to diagonalizable matrices, so this is a
  more general class and the upper bounds apply to it.

## Modelling remarks

- `Markable.step` accepts any cycle length $`g\ge1`$. For $`g\le3`$ the new vertex already
  lies in `initSet A`, hence in the marked set, so such a step can never fire; the predicate
  is the same as the note's procedure.
- `Markable A Finset.univ` says that some marking order marks every vertex. The
  [walks note](walks.md) shows that the final marked set does not depend on the order.

## Integration status

The module is not yet imported by `lean/Conjectures.lean` and not yet listed in
`scripts/verify_lean.sh`, the axiom-audit requirements or `docs/lean-status.md`. Before
publication on `main` these must be registered, the result's row moved from
`docs/lean-status-written.md` to `docs/lean-status.md`, and the landing page's statement that
the proofs are not formalized replaced by a link to this page. The appropriate README status
is partial Lean verification (🟡), because the general bound and the finite certificates are
not covered.
