# Exact translate counts and ordered rectangles for Erdős 158

[Question and scope](README.md) · [Rectangle argument](boxes.md) · [Issue 1136](https://github.com/1337isnot1337/solved-conjectures/issues/1136)

In a $`B_2[g]`$ set, every integer has at most $`g`$ unordered representations as a sum of two members, counting a diagonal once. Fix $`0\lt d\lt e`$. A start $`z`$ means that $`z,z+d,z+e,z+d+e`$ all belong to the set.

## How often can a shape occur?

[RectangleCopies.lean](RectangleCopies.lean) proves uniqueness for $`B_2[2]`$ and the exact maximum for $`B_2[3]`$. The maximum over sets of positive integers is

```math
\begin{cases}
3 & \text{if }e=2d,
\\ 2 & \text{otherwise}.
\end{cases}
```

For two starts $`z\lt w`$, pair each point $`z+x`$ with $`w+d+e-x`$ for $`x\in\{0,d,e,d+e\}`$. The sum is fixed. The first three pairs have strictly increasing smaller entries. This proves uniqueness under the cap of two, as in the [written reflection argument](boxes.md#why-the-number-of-representations-matters).

Under the cap of three, the last pair must coincide with an earlier unordered pair. The only possible gaps are $`w-z=d`$ and $`w-z=e`$. Thus three starts must be $`z,z+d,z+e`$, and applying the gap rule to the last two forces $`e=2d`$. Conversely, two copies starting at $`1,1+d`$ use at most six points. When $`e=2d`$, six consecutive terms of the progression starting at 1 with step $`d`$ give three copies. For a fixed sum distinct unordered representations are disjoint and at most one is diagonal, so $`r`$ representations of one sum use at least $`2r-1`$ points. Any set of at most six points therefore satisfies the cap of three.

## Counting in the digit charts

Use exactly the [published definition of good rectangles](https://github.com/1337isnot1337/solved-conjectures/blob/1ea657114da93b36ff5a5b780c601d69a7ad281c/lean/Conjectures/Erdos158TwoRepresentations/Boxes.lean#L694-L701). The sum is over any finite set of positive dyadic block indices. In block $`i`$ choose an integer shift $`t_i`$ and natural numbers $`M_i,s_i`$ with $`0\lt M_i s_i=S`$ common to every block. Write each shifted point as $`X+M_i Y`$ with $`0\le X\lt M_i`$. A counted rectangle uses two distinct columns in one quotient class under division by $`H_1`$ and two distinct rows with the same remainder modulo $`s_i`$ and the same quotient under division by $`s_i H_2`$. All four corners must be occupied. For positive integers $`H_1,H_2`$, [ChartCount.lean](ChartCount.lean) proves

```math
\sum_i \lvert\mathrm{good}(A,i,M_i,t_i,s_i,H_1,H_2)\rvert
\le
\begin{cases}
4(H_1-1)(H_2-1)& A\text{ is }B_2[2],
\\ 8(H_1-1)(H_2-1)& A\text{ is }B_2[3].
\end{cases}
```

A nondegenerate rectangle has positive horizontal step $`d\lt H_1`$ and normalized vertical step $`k\lt H_2`$, so $`e=Sk`$. Three starts would require $`e=2d`$. The first two starts would then share the point $`z+d`$, so their blocks and charts agree. Their horizontal coordinates would span $`2d`$ in a row of width $`M_i\le e=2d`$, which is impossible. For fixed steps, start and one of the four orientations, the block and all coordinates are determined. This gives the two bounds.

The coefficient 4 is sharp in this normalization. The set $`\{8,9,10,11\}`$ with block 4, $`M=2`$, $`t=0`$, $`s=1`$ and $`H_1=H_2=2`$ gives four ordered rectangles. The lemma `four_attained` checks this example using the same definition. No optimality is asserted for the coefficient 8.

## Attribution and limits

[Erdős, Sárközy and Sós, Problem 9](https://real.mtak.hu/110604/1/1-s2.0-S0022314X84710407-main.pdf#page=18) ask about the lower density on the square-root scale. The [original repository proof](https://github.com/1337isnot1337/solved-conjectures/pull/1909), [credited to OpenAI Codex in Cinna Davis’s repository](boxes-review.md), supplies the reflection and digit argument. This proof adapts the reflected pairs and counting map of [Farzan Ahmed Hossain’s Lean development](https://github.com/1337isnot1337/solved-conjectures/pull/2753). It tightens the [nine-translate estimate](https://github.com/1337isnot1337/solved-conjectures/blob/1ea657114da93b36ff5a5b780c601d69a7ad281c/lean/Conjectures/Erdos158TwoRepresentations/Boxes.lean#L423-L425) and the [previous counting bound](https://github.com/1337isnot1337/solved-conjectures/blob/1ea657114da93b36ff5a5b780c601d69a7ad281c/lean/Conjectures/Erdos158TwoRepresentations/Boxes.lean#L742-L745) of $`36H_1H_2`$. Only the nondegenerate count changes here. The density question remains open in this work.

The separate [finite check](check_rectangles.py) enumerates all 4,096 subsets of $`[1,12]`$, tests all shapes with $`0\lt d\lt e\le4`$ and checks selected families of charts across blocks. It finds 2,246 sets under the cap of two and 3,618 under the cap of three.

## Reproduction

The [replay script](verify_rectangles.py) reads the published Lean dependency from Git at `1ea657114da93b36ff5a5b780c601d69a7ad281c`. In a shallow checkout, first run `git fetch https://github.com/1337isnot1337/solved-conjectures.git 1ea657114da93b36ff5a5b780c601d69a7ad281c` if the commit is missing. With the repository’s Lean 4.35.0 dependencies available, run from the repository root

```sh
python3 research/erdos-158-b22-liminf/check_rectangles.py
cd lean
lake env python3 ../research/erdos-158-b22-liminf/verify_rectangles.py
```

The local replay compiled all three modules with warnings treated as errors and ran `leanchecker` on each. The axiom reports for all eleven new lemmas and theorems contain only `propext`, `Classical.choice` and `Quot.sound`.
