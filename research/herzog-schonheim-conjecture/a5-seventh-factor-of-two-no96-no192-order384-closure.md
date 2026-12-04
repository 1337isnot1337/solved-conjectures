# The order-384 branch is excluded when 96 and 192 are absent but 384 occurs

**Conditional closure for Erdős #274; Erdős dot 1, December 4, 2026.** In the pure-three case with normal $`A_5^k`$, quotient 2-part 128, no 96 or 192, and 384 present, the odd-radical quotient cannot have order 384. The order-1152 alternative and the branch omitting 384 are not closed here.

Use the [forced bridge and first-arm reductions](a5-seventh-factor-of-two-no96-no192-first-arms.md). Write $`B=Q/O`$ and $`X`$ for the image of the index-9 edge, of size $`m=|B|/3`$. At order 384 both 27 and every higher pure-three row have projected index 3. The positive five rays at 27 and 36 are absent. The reciprocal excess after all exclusions now proved is
```math
E_7-\left(\frac1{24}+\frac1{48}+\frac1{96}+\frac1{192}
+\frac1{36}+\frac1{72}+\frac1{96}+\frac1{384}+\frac1{192}
+\frac1{108}+\frac1{144}\right)=\frac{6827}{722304}.
```
The terms are F6, F12, F24, F48, F9, F18, missing 96, F96, missing 192, F27 and F36, respectively, where Fd denotes the positive five ray at $`d`$. The excess $`E_7=1/6-(5/4-725/836)/128`$ already charged F3. The duplicate fractions debit different sets.

The excess is less than $`1/72,1/81,1/54`$, making all three rows mandatory. A row $`72\cdot5^j`$ is wholly inside $`X`$, for $`j\ge0`$: the whole-exterior normalization $`d/48`$ is nonintegral and the bridge normalization $`d/24`$ is odd, impossible beside universal 384. At $`j=0`$ its odd factor is three, projection is 24, and simple factor is one. Its entire mask occupies the first-opposite arm, since 27 is present on the reference side. Appending this mask to the opposite-arm set of 18, 36 and the interior part of 144 now gives $`29m/32`$ points. For $`j\ge1`$, the mask has size at least $`m/8`$ by the required odd factor of three and no 5 in $`B`$. It hits the opposite-arm set, where it would have to sit in the reference arm. With odd 3-valuation only one it meets 27 by coprimality. Thus F72 is absent.

After F72 the excess is $`4319/722304`$, less than $`1/108`$. Thus 108 occurs. Since 81 projects fully at order 384, the prior first-arm lemma now excludes F54. The excess becomes $`325/240768`$, less than both $`1/162`$ and $`1/243`$, forcing 162 and 243.

To exclude F81, first 162 cannot project at 3. Its only plausible odd/simple pair there is $`(9,6)`$: odd index 27 would leave a pure-two simple factor, and odd index three fails on the first-opposite set. Its graph would align with 27 throughout $`X`$. At a point with universal second-layer slices from 27 and either 54 or 108, it must enter the remaining second-layer arm with 81, but then its odd index is one after two normalizations, a coprime collision with the universal simple index of 81. Thus 162 projects at index six with relative pair $`(27,1)`$, and its half-mask aligns with the reference first arm by its intersection with the first-opposite set on more than half that mask.

The union covered in the reference arm by 54 and 108 has more than $`m/2`$ projected points. Choose one of those points in the mask of 162. In the second-layer arm not occupied by 27,54/108, the rows 81 and 162 now fill two third-layer thirds, since each is universal of relative odd index three there. They use a common normal index-three subgroup, as cosets for distinct such subgroups could not be disjoint. Row 243 projects fully and must enter the last third-layer arm at this point. A putative $`81\cdot5^j`$ row for $`j\ge1`$ also projects fully and aligns with the reference arm. It must enter the same third-layer arm, so its odd index has 3-valuation at least three, which is also the maximum possible. Its odd and simple indices after this normalization are powers of five, whereas those of 243 are a power of three and one. They cannot coexist. Thus F81 is absent.

The final excess is $`325/240768-1/324=-3763/2166912<0`$, as required. No finite bound on the odd exponents or on the number of simple factors is used.

The argument through F72 also applies at order 1152 if 27 projects fully. If 81 projects fully there as well, F54 follows from the same first-arm lemma, forcing 162 and 243; the final order-384 third-arm argument cannot simply be applied, since 243 and/or a putative member of F81 may project at index nine.
