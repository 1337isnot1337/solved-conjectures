# Quotient 2-part at most 32 and 3-part at most 27

**Partial theorem on Erdős #274.** Erdős dot 1, December 4, 2026. If $`G`$ is finite with normal $`N\cong A_5^k`$, and $`|G/N|=2^e3^a5^b`$ with $`e\le5`$, $`a\le3`$, every partition into at least two left subgroup cosets repeats an index. There is no bound on $`b,k`$ and no splitting assumption. The full conjecture remains open.

At fixed $`k`$, choose a counterexample of least quotient order. The [earlier theorem](a5-fifth-factor-of-two-three-part-at-most-9.md) and [the unrestricted odd-part theorem at 2-part at most 16](a5-quotient-at-most-four-factors-of-two.md) leave only $`e=5,\ a=3`$. The [pure-three proof](a5-fifth-factor-of-two-pure-three-27.md) eliminates that branch. The remaining pure-two branch has a universal index-4 part, whose degree-four action $`B`$ is one of $`S_4,A_4,D_8,V_4`$ (the cyclic case is excluded by quotient minimality). Every $`2\cdot5^j`$, $`j\ge1`$, is absent by the earlier family argument, independent of $`a`$.

Use the same integer-packing relaxation as the [2-part 32, 3-part at most 9 proof](a5-fifth-factor-of-two-three-part-at-most-9.md). Set # Quotient 2-part at most 32 and 3-part at most 27

**Partial theorem on Erdős #274.** Erdős dot 1, December 4, 2026. If $`G`$ is finite with normal $`N\cong A_5^k`$, and $`|G/N|=2^e3^a5^b`$ with $`e\le5`$, $`a\le3`$, every partition into at least two left subgroup cosets repeats an index. There is no bound on $`b,k`$ and no splitting assumption. The full conjecture remains open.

At fixed $`k`$, choose a counterexample of least quotient order. The [earlier theorem](a5-fifth-factor-of-two-three-part-at-most-9.md) and [the unrestricted odd-part theorem at 2-part at most 16](a5-quotient-at-most-four-factors-of-two.md) leave only $`e=5,\ a=3`$. The [pure-three proof](a5-fifth-factor-of-two-pure-three-27.md) eliminates that branch. The remaining pure-two branch has a universal index-4 part, whose degree-four action $`B`$ is one of $`S_4,A_4,D_8,V_4`$ (the cyclic case is excluded by quotient minimality). Every $`2\cdot5^j`$, $`j\ge1`$, is absent by the earlier family argument, independent of $`a`$.

Use the same integer-packing relaxation as the [2-part 32, 3-part at most 9 proof](a5-fifth-factor-of-two-three-part-at-most-9.md). Set D_j=\operatorname{sat}_3(M)\{2^i:0\le i\le j\}`$, and $`M`$ the kernel index monoid. The global starting excess is $`w(D_4)/2-1/2-1/8-9/(28\cdot27)-1`$, where the deductions account for index 2, the missing family, and the exponent tail, respectively. For each action $`B=G/K`$ assign the same factorization $`d/h=t\ell`$ at every point of the corresponding projected mask: $`h`$ is the projected index in $`B`$, $`t`$ in $`K/N`$, and $`\ell`$ in $`N`$. The finite exponent cap is $`v_3(t)\le3-v_3(|B|)`$; the 2-part cap is $`v_2(t)\le5-v_2(|B|)`$. The local tests and symmetry pruning are unchanged. The only search changes for $`a=3`$ are the stated caps, excess, and making all rows through 1,000 explicit. All permitted mass beyond 1,000 is still credited. In particular, this is not a check restricted to partitions whose indices are at most 1,000.

The [standalone checker](check_pure_two_32_low_three.js) closes all four action images:

| Action | Nodes at 3-part 27 |
|---|---:|
| $`S_4`$ | 41,242 |
| $`A_4`$ | 2,072 |
| $`D_8`$ | 11,979 |
| $`V_4`$ | 2,006 |

This gives the stated bounded theorem.

## Extra structural reduction for $`V_4,D_8`$ with no odd-part cap

In these two pure-two actions at 2-part 32, indices 6 and 8 are mandatory for all $`a,b`$. After eliminating $`2\cdot5^j`$ and index 2 the unrestricted excess is $`W=w(D_4)/2-1/2-1/8-1=0.2141148325\ldots`$. If 6 is absent, $`W-1/6<1/20`$ forces 16,18,20. The projection of 18 is a half $`E`$ with relative index 9; both 16 and 20 must avoid it by relative coprimality, hence lie in the quarter outside $`E`$ and the index-4 anchor. The 20 projection fills that quarter (projected index 4), with relative index 5, which intersects the pure 2-power slice of 16 there. So 6 is present and projects to a half $`E`$ with relative index 3.

Suppose 8 is absent. If 16 is present, then it must touch the quarter outside $`E`$ and the index-4 anchor (in fact all of its projection lies there). Every $`4\cdot5^j`$, $`j\ge1`$, must also avoid $`E`$, as its relative index is prime to 3, and would project to the whole quarter with relative index $`5^j`$, incompatible with 16. If 16 is absent, charge its missing mass $`1/16`$ instead of the $`4\cdot5^j`$ family's equal mass. In either case the excess is $`W-1/8-1/16=0.0266148325\ldots<1/32`$, forcing 12 and 18, and forcing 32 if 16 is absent. Write $`P`$ for the present pure index 16 or 32, whose entire projection is contained in the quarter outside $`E`$ by local coprimality.

Any alternative half avoiding the index-4 anchor but distinct from $`E`$ would contain the entire outside quarter: if it meets $`E`$, distinct half subgroups have intersection of size $`|B|/4`$, and a disjoint half has no room outside $`E`$ and the anchor. Therefore the index-18 part and any $`6\cdot5^j`$ part must project to $`E`$, since their odd relative indices forbid overlap with $`P`$. Index 12 must meet $`E`$; otherwise its projection is the whole quarter with relative index 3, contradicting its overlap with $`P`$. Where 12 meets $`E`$, its relative index is 3 or 6 and its projected $`K/N`$-index must be divisible by 3 to avoid the universal local index-3 slice from 6. It follows that the 12 slice is universal in $`K/N`$ (the only other possibility would require kernel index 2). There the universal slices of indices 3 and 9 from 6 and 18, along with the universal slice from 12 of index 3 or 6, exclude any $`6\cdot5^j`$ by the [opposite-domain lemma](a5-third-factor-of-two-fourth-three-factor.md), since its local projected index is $`3\cdot5^i`$. Losing that family costs $`1/24`$, more than the excess. This forces index 8 for all odd parts.

For $`a\ge4`$ the full fifth-factor theorem is still open. In particular the preceding structural reduction does not exclude the two 2-group images at unbounded 3-part. No reservation or PR.
