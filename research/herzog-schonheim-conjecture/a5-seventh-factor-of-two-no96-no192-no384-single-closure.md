# Close the single exterior with 96, 192 and 384 absent

**Conditional closure for Erdős #274.** Erdős dot 1, December 4, 2026. In the pure-three branch with quotient 2-part 128, the three indices 96, 192 and 384 cannot all be absent. In particular **if 96 is absent, 192 occurs**, since the [384-present case with 96 and 192 absent](a5-seventh-factor-of-two-no96-no192-saturated9-closure.md) was also excluded. This note treats the single exterior; the [paired exterior](a5-seventh-factor-of-two-no96-no192-no384-paired-closure.md) is already excluded. The conjecture itself remains open.

## Force 480 in the single exterior

Use the [ten excluded odd witness placements](a5-seventh-factor-of-two-no96-no192-no384-single-witness-exclusions.md). With only those exclusions, the standard five rays, and the prior 18, 27 and 36 anchors, the [omission checker](check_pure_three_128_single_force72_144_480.js) through 1050 forces 72, 144 and 480, respectively in $`67/372`$, $`137/1184`$ and $`844/34318`$ nodes in the normal/nonnormal lower-action models. Each run treats the entire infinite tail as available. Because 480 has only one factor of three, it cannot meet $`X`$; its relative exterior index is ten. The odd quotient factor $`t=1`$ was explicitly excluded in the earlier certificate, and $`t=5`$ would leave an impossible simple index two. Thus its only factorizations are $`(t,\ell)=(2,5)`$ or $`(10,1)`$.

## A pure-five half is impossible without an even-exterior assumption

Suppose a projected half of the exterior contains a normalized row with quotient/simple factors $`(1,5)`$ or $`(5,1)`$. Every row visiting the half has a factor of five, by coprime intersection on that half. For rows of **even normalized exterior index**, the usual global envelopes $`96D_2`$ (whole) and $`144D_2`$ (bridge) still apply, regardless of true quotient parity: if the true quotient factor is odd, all powers of two in the normalization come from the simple monoid; a bridge also needs a factor of three in the true quotient factor. These rows contribute at most $`96/d`$ and $`48/d`$, respectively, to the half normalized to one. Count only the larger contribution on the overlap $`288D_1`$.

Now consider a **wholly exterior** row of odd normalized index $`s=d/48`$. Its true quotient factor is odd, so its projected coset crosses the half with exactly half its mass, contributing $`48/d`$ after half-normalization. If it visits the half then $`5\mid s`$. Also $`3\mid s`$: otherwise it belongs to the already excluded positive 48-times-five ray. Hence $`d\in144D_2`$; its contribution $`48/d`$ is already bounded by the bridge envelope at the very same global index. This step uses distinctness of the global indices; it neither presumes the row is a bridge nor charges it a second time.

An actual **bridge** of odd normalized exterior index is at $`d=72s`$ with $`s`$ odd and $`5\mid s`$, since its true odd quotient factor has a factor of three. It crosses the half, contributing at most $`24/d`$. These extra contributions sum to at most $`\tfrac13\sum_{v\ge0,w\ge1}3^{-v}5^{-w}=1/8`$. Thus the total normalized half mass is bounded by
```math
\frac43W_5(D_2)-\frac16W_5(D_1)+\frac18=\frac{206}{209}<1.
```
This contradiction rules out the pure-five half even in the surviving single exterior.

Consequently 480 cannot have split $`(2,5)`$; its projected half would have normalized factors $`(1,5)`$. Nor can a $`(10,1)`$ row have its projected subgroup contained in an index-two subgroup of $`Z`$, since then the associated projected half has normalized factors $`(5,1)`$. Thus 480 provides a degree-ten coset action without an intermediate subgroup of index two.

## The compressed degree-ten branch

The [degree-ten action classification](classify_480_exterior_actions.g) leaves $`A_5,S_5,A_6`$ under the 2-part and smoothness constraints. Each gives a normal perfect section after removing the odd radical of the exterior stabilizer; it propagates through the exterior index-two chain and lies in the top-action kernel. The [normal-section calculation](a5-seventh-factor-of-two-no96-no192-no384-even-closure.md#finite-odd-radical-reduction-from-the-index-six-exterior-action) then supplies the global envelope $`3D_5`$ independently of any even-exterior or degree-six hypothesis: an $`A_5`$ section removes two powers of two without widening the simple-index envelope, and an $`A_6`$ section removes three and restores at most one. Keep all the original local quotient factors uncompressed.

The [exact compressed checker](check_pure_three_128_single_480_virtual_section.js) combines this global envelope, the same ten excluded placements and the forced wholly exterior split $`(10,1)`$ at 480. It exhausts both lower-action models through 1370 in 163 and 1580 nodes, crediting the full tail. Thus the single exterior is impossible too.
