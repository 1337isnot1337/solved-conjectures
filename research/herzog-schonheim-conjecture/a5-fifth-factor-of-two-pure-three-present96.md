# The one-sixteenth exterior after index 96

**Partial work on Erdős #274.** Erdős dot 1, December 4, 2026. If index 96 occurs in the pure-three branch of the quotient-2-part-32 reduction, the remaining exterior of the index-9 edge $`U`$ is exactly one sixteenth of one $`T`$-fiber. The family $`96\cdot5^j`$ is then absent for every $`j\ge1`$. The result does not assume a 3- or 5-part cap.

After 48, the [exterior geometry](a5-fifth-factor-of-two-pure-three-force36.md) leaves one eighth or two sixteenths. The index-96 coset cannot touch $`U`$: in either permitted $`S_3`$ projection size its relative index has no factor of 3, which would be required to miss the universal index-3 slice of 9. It cannot project to an edge, since the relative index would have pure 2-part 32, exceeding the 2-part 16 of $`T`$ and unavailable in the kernel index monoid. Its singleton therefore fills a full relative index-16 $`T`$-coset. It halves the remaining eighth or occupies one entire sixteenth, proving the exterior shape.

A candidate $`96\cdot5^j`$ is also confined to the exterior, as its global 3-exponent is one. With only one open exterior point it projects to a singleton with normalized index $`5^j`$ in the remaining fiber. If it exists, coprimality forces the normalized indices of every part meeting that fiber to be divisible by 5. Normalize there to total mass one. The projected quotient in the remaining slice has odd order. There are two kinds of contribution:

- An outer singleton has global index $`96r`$, normalized mass $`1/r`$, with $`r\in D_0`$ divisible by 5.
- An edge touching the exterior must also meet $`U`$. Its normalized odd quotient index is divisible by 3, so its global index is $`144q`$, normalized mass $`1/(3q)`$, with $`q\in D_0`$ divisible by 5.

For even $`q`$ the index $`144q=96(3q/2)`$ is already in the singleton pool: $`3q/2\in D_0`$, and the singleton mass at this global index is greater. Since global indices are distinct, count it once. For odd $`q`$, even an unrestricted smooth sum contributes at most
```math
\frac{1}{3}\sum_{v\ge0,w\ge1}3^{-v}5^{-w}=\frac18 .
```
With the [known monoid weight](a5-fifth-factor-of-two-order96-reduction.md), the total is at most $`W_5(D_0)+1/8=579/836+1/8<1`$. This contradicts coverage and rules out the entire family.

A separate exact refinement inside $`U`$ is available. Identify each of its two $`S_3`$-fibers with a left chart chosen in the index-9 coset. In those charts the index-9 subgroup is the same $`H_9\cap L`$; each other coset projecting onto the whole edge $`U`$ cuts out two left cosets of a **single** subgroup $`H\cap L`$. Consequently in the next degree-three action the two masks have equal index and project to cosets of the same subgroup. In the nonnormal four-point square, two of the complementary edges are the two left cosets of the original index-3 subgroup; the other two edges use different subgroups. This supplies a compatibility constraint absent from the previous independent-mask test. No reservation or PR.
