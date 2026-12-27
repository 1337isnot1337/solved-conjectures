# Reusing one coordinate for consecutive insertions

Let $`h\ge3`$, $`m=h-1`$ and $`L(x)=\lceil\log_2 x\rceil`$ for positive integers, with $`L(0)=0`$. Suppose $`A,T`$ are subsets of an abelian group and $`T\setminus hA`$ is finite. Assume $`\{t\in T:t-g\notin T\}`$ is finite for every group element $`g`$. Sums have exactly the indicated number of terms and allow repetitions. Write

```math
E=\{c\in A:T\setminus (2h-1)(A\setminus\{c\})\text{ is infinite}\}.
```

**Theorem.** The set $`E`$ is finite. Put $`a=L(8m)`$, $`q=\lceil(h+1)/3\rceil=\lfloor(m+4)/3\rfloor`$ and $`B=3^q`$. Then

```math
\begin{aligned}
|E| &\le 6m^2\,2^{16(a+3)B},
\\ L(L(|E|)) &\le L\big(16(a+3)B+L(6m^2)\big)
\\ &\le L(B)+L(a+1)+5.
\end{aligned}
```

In particular the last expression is $`\frac{\log_2 3}{3}h+O(\log\log h)`$. Combining the estimate with the [earlier counting bound](density.md) also gives $`L(L(|E|))\le h+4`$ for every $`h\ge3`$.

This applies to asymptotic bases of the natural numbers and to [translatable semigroups](extension.md), including all infinite abelian groups. It counts deletions that destroy the basis property as well as those raising the exact order above $`2h-1`$. The choice of endpoint for $`S(h)`$ remains open here for $`h\ge4`$.

For example, at $`h=60`$ the new upper bound has second ceiling logarithm $`41`$, since $`2^{40}\lt192\cdot3^{21}+15\le2^{41}`$. The earlier scalar bound has second ceiling logarithm $`64`$, since $`2^{15}\lt16\cdot59^2\lt2^{16}-1`$.

## Why the coefficient decreases

The [earlier argument](density.md#one-translation-for-a-fraction-of-any-finite-table) pays for two rows at each insertion and squares the denominator of the retained fraction. Here we keep the same coordinate, called the pivot, for a segment of consecutive insertions. We count two fractions separately. One measures how many fibers survive with the pivot coordinate left open. The other measures the available choices at the pivot in each surviving fiber.

A single occurrence of a pivot mark in a representation restores every option in its fiber. When this happens in enough fibers, we can end the segment and discard the second cost. Over a segment of length $`k`$ this makes the new logarithmic cost at most $`k`$ times the old one plus a quadratic error. Only the last segment needs one extra unit of length. The factor $`3^{1/3}`$ comes from $`k^3\le3^k`$ for positive integers.

## Rows and omissions

Put $`n=2^{16(a+3)B}`$. Suppose $`C\subseteq E`$ has $`6m^2n+1`$ elements. By the [finite box argument](density.md#a-maximal-set-of-represented-labels), it suffices to show that for every finite nonempty table $`(u_w)`$, one common translation puts at least a $`1/n`$ fraction of the labels into $`mA`$. The same table entry can occur at many labels.

Choose $`m`$ disjoint lists of $`n`$ distinct marks from $`C`$. Since $`C`$ is nonempty, $`T`$ is infinite. By [finite exclusion](density.md#parameters-and-omissions), fix a common $`b`$ and representations

```math
b-u_w=\sum_{\ell=1}^h v_{\ell,w},\qquad v_{\ell,w}\in A.
```

Write $`V_w`$ for the sum of the first $`j`$ terms at stage $`j`$. A row consists of a label $`w`$ and one mark $`x_i`$ from each list. For a common $`z`$ the row is active if

```math
y=z+\sum_{i=1}^m x_i-V_w\in mA\setminus mC.
```

We use two [omission operations](density.md#parameters-and-omissions).

* **Reflection.** From a finite list of represented values $`y\in mA`$ we can keep at least half with $`s-y\in mA\setminus mC`$ for one $`s`$. Thus two reflections on the initial mark sums give an active fraction of at least $`1/4`$ at stage zero.
* **Insertion.** If $`y\in m(A\setminus\{c\})`$ and $`y+c\in(m+1)(A\setminus\{c\})`$ throughout a finite list for one $`c\in C`$, a single $`t`$ works in $`t-y+v\in mA`$ on this list for every $`v\in A`$. A reflection restores the original sign, subtracting $`v`$ from the input up to a common translation.

Call the rows with a fixed label and all but one coordinate fixed a fiber. A conditional form of reflection keeps at least half the fibers and at least half of the listed entries within each surviving fiber. Indeed, choose one representation per entry. In a given nonempty fiber at most $`2m`$ marks occur in more than half of them. Since $`|C|\ge4m`$, one mark avoids this obstruction on at least half of all fibers. Apply the omission at that mark on all retained entries at once.

## One insertion at a fixed pivot

Fix a position $`i`$. Let $`X`$ range over the fibers obtained by varying $`x_i`$. Use $`p`$ for the mark at the pivot and $`y_p`$ for the value in that row. In each selected fiber suppose we have a set $`U_X`$ of at least $`dn`$ active options $`p`$ with chosen representations of $`y_p`$ omitting $`p`$. Assume $`dn\ge4(m+1)`$. Let $`\mu`$ be the fraction of all rows in these sets, counting unselected fibers as empty.

For $`c\in U_X`$ keep $`p\in U_X`$ if $`p\ne c`$ and the representation at $`p`$ avoids $`c`$. Each $`p`$ loses at most $`m+1`$ choices of $`c`$, so at most $`2(m+1)`$ choices fail to retain half the options. Thus at least half the choices in $`U_X`$ work. Counting incidences between fibers and choices of $`c`$ and averaging over the $`n`$ marks of the pivot list, one $`c`$ works on at least a fraction $`\mu/2`$ of all fibers.

For every retained $`p`$ in those fibers,

```math
y_p\in m(A\setminus\{c\}),\qquad
y_p+c=y_c+p\in(m+1)(A\setminus\{c\}).
```

Insert $`v_{j+1,w}`$ for each label and reflect conditionally. This advances one stage, keeping at least a fraction $`\mu/4`$ of all fibers, each with at least a fraction $`d/4`$ of its options active.

## Starting, continuing and ending a segment

Start with an active fraction of at least $`2^{-e}`$. We track at least a fraction $`2^{-P_k}`$ of all fibers, each with at least a fraction $`2^{-Q_k}`$ of its options active after $`k\ge1`$ insertions in this segment.

**Start.** At least one of the $`m`$ distinct marks of each active row is absent from a chosen representation, since otherwise the value would lie in $`mC`$. Choose a position absent on at least $`2^{-e}/m`$ of all rows. Discard fibers where fewer than a fraction $`d=2^{-e}/(2m)`$ of the options are active with this mark absent. We still have $`\mu\ge d`$. One insertion therefore gives both fractions at least $`2^{-e}/(8m)`$. Take $`P_1=Q_1=e+a`$.

**Cancel or continue.** If more insertions are needed, check each surviving fiber for an option $`p`$ with $`y_p-p\in(m-1)A`$. This difference is independent of $`p`$.

* If at least half the surviving fibers pass, every option in them gives an $`m`$-term sum by appending its mark. All lists are disjoint. Two reflections restore the exclusion from $`mC`$ at the same stage, giving ordinary active fraction at least $`2^{-(P_k+3)}`$. End this segment and choose the next pivot afresh.
* Otherwise, in at least half the surviving fibers every representation at each active option omits its own mark. Insert again at this pivot with $`d=2^{-Q_k}`$ and $`\mu\ge2^{-(P_k+Q_k+1)}`$. Thus $`P_{k+1}=P_k+Q_k+3`$ and $`Q_{k+1}=Q_k+2`$ suffice.

It follows that

```math
P_k=k(e+a)+k^2-1,\qquad Q_k=e+a+2(k-1).
```

**Finish.** At stage $`h`$ use the fraction $`2^{-(P_k+Q_k)}`$ without another cancellation. Charge length $`r=k`$ to a segment ending with cancellation and $`r=k+1`$ to this last segment. In either case the output fraction is at least $`2^{-e'}`$ with

```math
e'=re+(a+3)r^2.
```

The total charged length is $`h+1`$.

## Controlling the cost across segments

Put $`D=a+3`$. For any integer $`r\ge1`$, let $`M=\max(8r,r^2+8)`$. Then $`M^3\le8^3 3^r`$. Indeed, check $`r=1,2,3`$ directly. For $`r\ge3`$ both $`8r`$ and $`r^2+8`$ grow by a factor of at most $`10/7`$ in the next step. For the latter use $`3r^2-14r+17\gt0`$. Now $`10^3\lt3\cdot7^3`$. Consequently,

```math
8(e'+8D)=8re+(r^2+8)8D\le M(e+8D).
```

Starting with $`e=2`$, after total charged length $`u`$ this gives

```math
(e+8D)^3\le3^u(2+8D)^3.
```

Since $`u\le h+1\le3q`$, we have $`e\le9DB`$. This also verifies the size condition **before** each insertion. Use the bound on $`e`$ at the start of its segment. The reciprocal of the option fraction $`d`$ needed initially or after $`k`$ insertions is at most $`2^{e+a+3k}`$, taking $`k=0`$ initially. Using $`4(m+1)\le2^a`$ and $`k\le h\le3q\le3B`$ gives

```math
\log_2\!\left(\frac{4(m+1)}d\right)
\le e+2a+3k\le9DB+2a+9B\le16DB=\log_2 n.
```

Thus every step is available. The final active fraction is at least $`1/n`$. Freeze one tuple of marks by averaging. At stage $`h`$ we have $`V_w=b-u_w`$, so the retained labels for this tuple have one common translation into $`mA`$. The finite box now rules out the proposed $`C`$.

## Ceiling logarithms and verification

The first ceiling logarithm of $`6m^2n`$ is exactly $`16DB+L(6m^2)`$. This is at most $`32(a+1)B`$ since $`L(6m^2)\le2a`$ and $`a\ge4`$. Taking the next ceiling logarithm proves the displayed inequalities. The leading coefficient follows from $`L(B)=\lceil q\log_2 3\rceil`$ and $`q=h/3+O(1)`$.

For $`m\lt32`$ the [earlier count](density.md) gives $`|E|\lt2(16m^2)^{2^h}\le2^{2^{h+4}}`$. For $`m\ge32`$ we have $`q\ge12`$, so $`a+1\le m+4\le3q+2\le2^{q-4}`$ by induction on $`q`$ for the last inequality. Then $`L(B)+L(a+1)+5\le3q+1\le h+4`$.

In Lean a [fiber](GrekosSegmentDefs.lean) is indexed by a full row, with the unused old pivot entry retained. The [exchange count](GrekosSegmentStart.lean) accounts for this uniform multiplicity. The [pair count](GrekosSegmentPairs.lean) and [conditional reflection](GrekosSegmentReflect.lean) yield the [insertion](GrekosSegmentInsert.lean). The [cancellation and final count](GrekosSegmentEnd.lean), [two alternatives](GrekosSegmentLoop.lean) and [budget](GrekosSegmentBudget.lean) combine in the [table theorem](GrekosSegmentAssembly.lean). The [bounds](GrekosSegmentBound.lean) include the exact first logarithm, both ceiling estimates and the natural-number theorems `segment_nat_rate` and `segment_nat_four`. See the [common verification instructions](density.md#verification-and-scope).

This proof builds on the [finite table and box argument](https://github.com/Clear1nsight/solved-conjectures/blob/d58f2c580d46a976332afecc75f98d997254f838/research/grekos-exact-order/density.md). The [short-representation proof](https://github.com/1337isnot1337/solved-conjectures/blob/b259406a2816669ed0c2fafbe63efbf05ab9fb87/research/grekos-exact-order/short-representations.md) gave a double logarithm bounded by $`h+O(\log\log\log h)`$. OpenAI Codex developed this segment argument and its Lean formalization for Clear1nsight as a partial result on [issue 1620](https://github.com/1337isnot1337/solved-conjectures/issues/1620).
