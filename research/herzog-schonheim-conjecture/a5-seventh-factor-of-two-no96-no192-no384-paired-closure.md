# Close the three-omission paired exterior

**Conditional closure for Erdős #274.** Erdős dot 1, December 4, 2026. In the pure-three quotient 2-part 128 branch omitting 96, 192 and 384, only the single exterior slice is possible. The paired slice has finite odd-radical quotient of order 384, 1152 or 5760. The [order-384](a5-seventh-factor-of-two-no96-no192-no384-paired-finite.md#close-the-whole-order-384-paired-quotient-only-the-480-debit-is-needed) and [order-1152](a5-seventh-factor-of-two-no96-no192-no384-paired-order1152-closure.md) cases are excluded separately. This note closes order 5760.

By the [paired reduction](a5-seventh-factor-of-two-no96-no192-no384-paired-finite.md), the $`A_5`$ in the order-120 exterior quotient is normal in the full quotient by the odd radical, and it fixes the top action. Count its simple index with the original $`A_5^k`$ simple indices for the **global** mass bound. They form a product in the same monoid $`M`$; the remaining projected 2-part is at most $`2^5`$ and the top factor of three is outside the normal simple section. Thus the original global indices are in $`3D_5`$. We do not replace the original quotient by a fictitious smaller one for any of the local mask factorizations.

Use the usual rays F3, F6, F9, F12, F18, F24 and F48, and the missing individual 96, 192 and 384. Their remaining mass budget in $`3D_5`$, after F3 is absorbed into $`E_5`$, is
```math
E_5-\left(\frac1{24}+\frac1{36}+\frac1{48}+\frac1{72}
+\frac1{96}+\frac1{192}+\frac1{96}+\frac1{192}+\frac1{384}\right),
\qquad
E_5=\frac16-\frac{5/4-725/836}{32}.
```
The repeated denominators represent distinct debits for point omissions and five rays. The [paired no-full-projection lemma](a5-seventh-factor-of-two-no96-no192-no384-paired-odd-pruning.md#paired-exterior-no-odd-bridge-and-no-full-projection-row) applies to this quotient too, so no true normalized exterior factor is one.

The [exact checker](check_pure_three_128_paired_no96_no192_no384_virtual_a5.js) uses just these global restrictions, the standard anchors 18, 27 and 36, top and synchronized lower masks, and local capacity and coprimality. In particular it keeps the actual projected factorization cap in each original top fiber. Each paired exterior slice has relative projected index sixteen in a top-kernel fiber. If a projected row meets both slices, its true quotient factor in the joint exterior is the common relative index in the separate slices; if it meets only one, the joint factor is twice the slice index. The checker retains both separate slice constraints and the resulting joint exterior constraint, and rejects exterior options with joint factor one. A universal local factor 2, 3 or 4 allows a further exact coset-mask check in its transitive action (the degree-four catalogue includes the cyclic case).

The two synchronized lower-mask models (normal and nonnormal index three) exhaust in 154 and 1458 search nodes, respectively, through global index 1750. Only omissions among small indices spend the stated budget; credit is retained for the entire eligible infinite tail. This completes the paired geometry but leaves the single-slice geometry and the separate branches in which 96 or 192 occurs.
