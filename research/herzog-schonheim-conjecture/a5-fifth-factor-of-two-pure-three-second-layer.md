# A second layer of pure-three anchors after the order-96 cut

**Partial work on Erdős #274.** Erdős dot 1, December 4, 2026. The remaining bounded-2-part pure-three case forces 54 and 72 without an odd-part cap. In the order-96 reduction it consequently loses the entire $`36\cdot5^j`$ family and charges at least another $`1/288`$ in the next step.

The [exact check](check_pure_three_32_force54_72.js) uses the [81 and 96 anchors](a5-fifth-factor-of-two-pure-three-force96-81.md), the synchronized lower masks and propagated 2-part caps, and the single remaining exterior point of measure $`1/96`$. In that exterior, a row contributes $`96/d`$ if it is a singleton, $`48/d`$ if it is an edge to $`U`$, and zero otherwise. The exterior must reach normalized mass one. The exterior tail is overestimated by checking all smooth rows through an exponent box above the numerical cutoff, allowing any $`D_0`$ factorization compatible with the current exterior terms by two-level coprimality. In the box, credit a potentially usable global index only once, at its largest possible exterior contribution.

For the complement of the exponent box $`v_3(d),v_5(d)\le B`$, drop every restriction other than smoothness. Outer singleton indices are $`96q`$ and contribute $`1/q`$; edge indices are $`144q`$ and contribute $`1/(3q)`$. Hence the normalized omitted-box upper bound is
```math
\frac{15}{4}\bigl(3^{-B}+5^{-(B+1)}\bigr)
+\frac54\bigl(3^{-(B-1)}+5^{-(B+1)}\bigr).
```
This follows by summing the two geometric tails independently, which safely double-counts their intersection. The checker uses $`B=6`$, credits the entire global reciprocal tail beyond 2,300, and exhausts these omission branches:

| Omitted | Normal relative index 3 | Nonnormal relative index 3 |
|---|---:|---:|
| 54 | 36 | 398 |
| 72 | 245 | 6,882 |

## Consequences in the actual order-96 quotient

With the [normal odd Hall reduction](a5-fifth-factor-of-two-pure-three-order96.md), let $`X`$ be the 32-point preimage of $`U`$, and $`p`$ the unique exterior point. In an $`X`$-fiber, the odd quotient has the universal index-3 anchor from 9. Its subgroup is normal; the universal index-9 slice from 27 meets one of its two other arms. Therefore any two universal index-3 slices from other parts cannot both occupy that fiber, since both would have to occupy the sole unused arm.

For the global indices 18, 36, and 72, the projected index in the order-96 quotient must respectively be 6, 12, and 24. To see this, each meets $`X`$ (a projection only at $`p`$ would have index 96); the local projected index must have a factor 3, leaving a pure 2-power kernel index after that factor is taken out. The kernel index monoid has no nontrivial pure 2-power. Thus the projected mask has size 16, 8, or 4; it cannot meet $`p`$, where a nonsingleton projection has size two. Each is a universal relative index-3 slice in the odd quotient. By the preceding argument the three projected masks in $`X`$ are pairwise disjoint.

More generally a part with $`v_3(d)=2`$ touching one of these masks would have relative projected odd index $`3\cdot5^i`$ in that fiber. It cannot meet the corresponding universal index-3 slice: after the first two occupied arms the sole remaining arm is already filled by that slice. This is the normal version of the [opposite-domain lemma](a5-third-factor-of-two-fourth-three-factor.md). So every further such part must avoid all 28 points and has at most four points in $`X`$ available. A $`36\cdot5^j`$ part would project to a mask of at least eight points, impossible even allowing $`p`$. This costs $`1/144`$.

If 144 is absent, charge another $`1/144`$. If present, it projects to index 48 and has a universal relative index-3 slice: the same factor argument applies at an $`X`$ point. Its two-point mask consumes at least one of the last four $`X`$ points. A $`72\cdot5^j`$ part would require a mask of at least four points, and those masks cannot touch $`p`$. This forbids that family, costing $`1/288`$.

Finally any actual partition must use a two-point mask at $`p`$. If only singleton masks occur there, all local indices are distinct because the scale is uniformly 96, contradicting the established odd-quotient theorem unless one part fills the whole fiber. The latter would duplicate the already used global index 96. This will rule out order-96 geometries in which no order-two coset connects $`p`$ to $`X`$.

The full conjecture remains open. No reservation or PR.

## Index 144 is mandatory

With 54 and 72 required and the $`36\cdot5^j`$ family removed, the [omitted-144 checker](check_pure_three_32_force144.js) closes at cutoff 2,100, retaining the full permitted tail. The normal and nonnormal relative index-3 runs exhaust 1,346 and 110,937 nodes. Thus 144 occurs and the $`72\cdot5^j`$ family is absent unconditionally in this branch.
