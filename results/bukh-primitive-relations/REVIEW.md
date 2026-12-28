# Review of the quadratic lower bound

OpenAI Codex and Cinna Davis, 27 December 2026 · [Issue 3310](https://github.com/1337isnot1337/solved-conjectures/issues/3310)

## Source and scope

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bukh-primitive-relations/PROOF.md) gives the lower bound asked for in [Section 7](https://arxiv.org/pdf/1508.00145v5#page=23) for all fields. The rank estimate holds for every order. If zero is allowed off the diagonal, the zero matrix works trivially. The constant may depend on the chosen relation, which is fixed once $`L`$ is fixed.

## Independent reading

An independent OpenAI Codex reader checked the complete argument. In the cubic construction the reader checked the common fixed points, the projective point at infinity, the values of $`R`$ for all root counts, the avoidance of pencils by the five added subspaces, and the coset rank bound over fields of arbitrary characteristic. In the product the reader verified the two kinds of partial coincidence and the full diagonal, all eight weighted rows and columns separately, the cyclic shift at the smallest value $`h=4`$, and the specialization from signed labels.

The same reader compared [Theorem 3](https://arxiv.org/pdf/1508.00145v5#page=5) and Section 7 with the [statement and example](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bukh-primitive-relations/README.md). The reader checked the shift by one in the linear alternative, the unique primitive relation on the four-element set in the example, and the specialization of the minors followed by the entrywise product bound.

| Reviewed text | SHA-256 |
| --- | --- |
| Proof | `57896f4d60e1ea8806420d86b98220c4288fffc35d675b34fe5571ca1ed740ce` |
| Statement and example on research | `1b1d2a2b92c60aba82cecb6c94910ffe46753055d6ef1e28a06c51faa88781ec` |

These are internal checks of a written proof. There is no external referee report. A [Lean proof](FORMALIZATION.md) was added later.

## Checks by hand

* The six projective points give twenty triples. Each cyclic subgroup partitions the points into two triples. At zero all subspace indicators equal one, so $`R(0)=6-15+10-3=-2`$. The coefficient of $`e_6`$ is $`1-(-2)-5=-2`$.
* Over characteristic two the two coefficients $`-2`$ in the seed become zero. The construction still works because all assertions about a single off-diagonal label, weighted row sums and weighted column sums are identities over the integers before taking values in a field.

In the table in Section 5 the sums of the first five entries of the rows are, in order,
```math
 \begin{array}{cc}
 3W+U+Y & 3W+V+Y
 \\ 2U+W+R+Y & 2V+W+S+Y
 \\ 3Y+T+W & W+U+3Y
 \\ W+V+3Y & U+V+R+S+T .
 \end{array}
```
Read the array left to right in each row. Subtracting twice the next two entries and the last entry gives $`W-Y`$ in each case. For the columns the terms $`R,S,T`$ in positions three, four and five are permuted to $`T,R,S`$, and the same permutation occurs at the final index.

* At $`h=4`$ the positive block uses its diagonal, the two directions of the path $`1,2,3,4`$ and the four directed positions $`(1,3),(2,4),(3,1),(4,2)`$. All these positions are distinct. Larger blocks leave more default entries.
* Two indices that agree in just one component are the reason for the two terms involving the identity matrix in Section 4. Each has rank $`m`$. Agreement of both components subtracts $`2D`$, as required even when the characteristic is two.
