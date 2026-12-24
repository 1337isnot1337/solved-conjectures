# Lean formalization: six equal-norm rows

This covers the sharp six-row statement in `sharp.md` and `blocks.md`. It does not address the
general real GTZ question, which stays open.

## Modules

| Module | Contents |
| --- | --- |
| `lean/Conjectures/GTZSixRowsCore.lean` | Numerical bounds, the paired block system and the scalar inequality |
| `lean/Conjectures/GTZSixRows.lean` | The hollow involution, complementary triples, light and heavy triangles, sign normalisation |
| `lean/Conjectures/GTZSixRowsSharp.lean` | The zero-entry case, the main theorems and the attaining matrix |

## Statements

All three are in the namespace `GTZSixRows`. The matrix `U` is six by three with orthonormal
columns and every row has squared norm one half. A choice of three rows is an injective map
`f : Fin 3 → Fin 6`, and the squared least singular value is expressed through the inequality
`t * ∑ i, x i ^ 2 ≤ ∑ i, (U.submatrix f id *ᵥ x) i ^ 2` for every vector `x`.

- `exists_good_rows`: some three rows satisfy the inequality with `t = (1 - sin(π/5))/2`.
- `exists_better_rows`: if no two rows are orthogonal, some three rows satisfy it with a strictly
  larger `t`.
- `attained`: some admissible `U` has, for every three rows, a nonzero `x` satisfying the reverse
  inequality with `t = (1 - sin(π/5))/2`.

Together the first and third give the exact value of the minimum over `U` of the maximum over row
triples. The classification of all equality cases is not formalized.

## Prior work

[Evko's Lean project](https://github.com/GrigoryEvko/gtz/blob/1b22e99938286eae2be3ce3a22f36fe370e5c6af/Gtz/Quantitative/EqualShareSixThreeMargin.lean#L41-L87)
already proved the equal-norm GTZ inequality for six rows, with margin 9/25 for the unit-direction
Gram matrix (9/50 for the squared least singular value). The written proof's [source record](REVIEW.md)
discusses the comparison. That project also
[records the closed form](https://github.com/GrigoryEvko/gtz/blob/1b22e99938286eae2be3ce3a22f36fe370e5c6af/Gtz/Wave/TenthAverageFloor.lean#L126-L129)
of the sharp constant as a measurement, not as a theorem. The modules here prove the sharp constant;
they do not import code from that project.

## Checks

The three modules build with `-DwarningAsError=true` under the pinned toolchain. The three theorems
use only `propext`, `Classical.choice` and `Quot.sound`. An agent reviewed the statements
adversarially against the written theorem; this is not independent human review.
