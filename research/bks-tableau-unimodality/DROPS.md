# Every coefficient decrease through degree n−2

For a nonrectangular straight shape of size $`n\ge7`$ let $`f_j`$ count standard tableaux by major index above its minimum. The following table lists **all** the decreases $`f_{j-1}\gt f_j`$ for $`1\le j\le n-2`$. Include transposes in both rows.

| Size | Shape | Degree $`j`$ | $`f_j-f_{j-1}`$ |
| --- | --- | --- | --- |
| even | $`(n-2,2)`$ | $`n-3`$ | $`-1`$ |
| odd | $`(n-2,1,1)`$ | $`n-2`$ | $`-1`$ |

Both polynomials have degree $`2n-6`$ after the shift. The even case drops at the middle coefficient. The odd case drops just after the middle, which is compatible with unimodality. The [two-cell calculations](THIN.md) already give the signs for these shapes. The new part is excluding every other shape on this interval. In particular, if at least three cells lie outside every row and every column, the initial coefficients through degree $`n-2`$ are weakly increasing.

The classification concerns the first part of the distribution for [Billey, Konvalinka and Swanson, Conjecture 8.1](https://arxiv.org/pdf/1905.00975#page=24). The table uses degrees counted from the minimum even when they lie beyond the midpoint.

## The exceptional hook counts

Write $`F(q)=\sum_j f_jq^j`$ and $`D(q)=(1-q)F(q)`$. By the [hook equality theorem](HOOK-EQUALITY.md), only the following types with $`\gcd(u,v)\gt1`$ still need a check.

```math
 (u+1,1^v),\qquad (u,2,1^{v-2}).
```

Transposition interchanges $`u,v`$ and preserves the hook multiset, so take $`u\ge v\ge2`$. When $`v=2`$, the common divisor forces $`u`$ even. In degrees $`n-3,n-2`$, respectively, the [two-cell formulas](HOOK-EQUALITY.md#from-equality-to-the-sharp-coefficient-bound) give coefficients $`1,-1`$ for the hook and $`-1,1`$ for the second shape. Indeed the geometric series in $`q^2`$ supplies one at each even degree, and the first numerator exponent subtracts one at the indicated odd degree. Below suppose $`v\ge3`$. By the sharp uniform interval it suffices to check $`k=n-3,n-2`$.

For positive integers $`b,a`$ let $`p_{b,a}(i)`$ count partitions of $`i`$ with parts in $`[b,a]`$. Put $`P_a=p_{2,a}`$ and $`A_a=p_{1,a}`$, taking all counts below zero to vanish. Counts at zero are one.

## Hooks

For $`(u+1,1^v)`$ we have $`n=u+v+1`$ and

```math
 D(q)=\frac{\prod_{j=u+1}^{u+v}(1-q^j)}
                 {\prod_{j=2}^v(1-q^j)}.
```

No pair of numerator exponents has sum at most $`k`$. Thus the coefficient at $`k`$ is at least

```math
 P_v(k)-\sum_{j=0}^{v-2}P_v(j).
```

This is nonnegative whenever $`k\ge 2v-2`$. For $`v=3`$ the sum is one, and every integer at least two is a sum of twos and threes. For the induction step $`v\ge4`$, remove one largest part from partitions containing $`v`$. This gives

```math
 P_v(k)=P_{v-1}(k)+P_v(k-v).
```

The first term covers the sum through $`v-3`$ by induction, since the allowed part $`v`$ has no effect at those indices. The second covers $`P_v(v-2)`$. Indeed $`k-v\ge v-2`$, and adjoining twos suffices when the difference is even. For the other parity, first increase one largest part by one. This is injective because the new largest part is unique and is at most $`v-1`$. Then adjoin the required twos.

## One cell in the interior

For $`(u,2,1^{v-2})`$ we have $`n=u+v`$. Write $`a=v-2\ge1`$ and put

```math
 Q(j)=[q^j]\frac{1}{(1-q^v)\prod_{i=1}^{a}(1-q^i)}.
```

Again by cancellation,

```math
 D(q)=\frac{(1-q^n)(1-q^{u-1})\prod_{i=u+1}^{n-2}(1-q^i)}
              {(1-q^v)\prod_{i=1}^{a}(1-q^i)}.
```

The two smallest numerator exponents sum to $`2u\gt k`$. Put $`s=k-u+1`$, which is either $`a`$ or $`a+1`$. Since $`Q(j)=A_a(j)`$ for $`j\lt v`$, the coefficient at $`k`$ equals

```math
 Q(k)-A_a(s)-\sum_{j=0}^{s-2}A_a(j).
```

An empty sum is zero. For $`Q(k)`$ count partitions with zero or one part of size $`v`$. For $`A_a(k)`$ remove one largest part, then use $`k\ge2a+1`$ and the availability of ones to obtain

```math
 Q(k)\ge A_a(k)+A_a(k-v),\qquad
 A_a(k)=\sum_{i=1}^a A_i(k-i)\ge\sum_{i=1}^a A_i(i)
       =\sum_{i=1}^a A_a(i).
```

When $`s=a`$ this suffices, since $`A_a(k-v)\ge1`$. For $`s=a+1`$ we have $`k-v\ge a`$. The needed inequality $`A_a(a+1)\le2A_a(a)-1`$ follows by separating the partitions that have no one, then partitioning those by largest part.

```math
 A_a(a+1)-A_a(a)=P_a(a+1)=\sum_{i=2}^a P_i(a+1-i)
 \le\sum_{j=1}^{a-1}P_a(j)=A_a(a-1)-1.
```

Here the last equality inserts all required ones into a nonempty partition without ones. This excludes exactly the partition consisting only of ones. Since $`A_a(a-1)\le A_a(a)`$, the claimed inequality follows. In particular, after subtracting $`\sum_{j=0}^{a-1} A_a(j)`$ from the lower bound on $`Q(k)`$, at least $`2A_a(a)-1`$ remains to cover $`A_a(a+1)`$.

The argument is independent of the [proposed full classification](README.md). The later coefficients remain outside this argument.

## Checks

[HookDropShapes.lean](HookDropShapes.lean) states `HookAudit.early_drops_explicit` for the major-index distribution, with all four lists of row lengths and the size of each decrease. [HookDrops.lean](HookDrops.lean) gives the equivalent condition in terms of the width and height. The [verification script](verify_hook_gaps.sh) includes both statements. From `lean/`, with the [same dependencies](HOOK-EQUALITY.md#checks-and-scope), run

```bash
lake env bash ../research/bks-tableau-unimodality/verify_hook_gaps.sh
```

The proof uses the [verified hook formula](HOOK-AUDIT.md#deriving-the-hook-identity) to pass from the product to cardinalities of major-index fibres. [HookDropSign.lean](HookDropSign.lean) establishes the signs using the partition bounds. [HookDropFormula.lean](HookDropFormula.lean) gives the cancellations for the two remaining families.

A clean local build with warnings as errors and kernel replay passed for all 65 modules. The script checked ten restatements and audited 181 public theorems in 54 modules, including 30 in the ten new files. The only reported axioms were `propext`, `Classical.choice` and `Quot.sound`.

Run `python3 check_hook_drops.py` here with Python 3.12. The [check](check_hook_drops.py) uses the [tableau recurrence](check_hook_equality.py) by the row of the largest label. It compared all 135,605 adjacent pairs in the stated range across 7,238 nonrectangles of sizes 7 through 24 and found exactly the 36 decreases predicted by the table.

Clear1nsight used OpenAI Codex for this extension to the [initial interval](HOOK-EQUALITY.md). The [project credits](README.md#source-and-status) identify the roles of Cinna Davis, OpenAI Codex and Claude. The two-cell formulas and the shifted hook product are from the project’s [end-case argument](THIN.md) and [main proof](PROOF.md).
