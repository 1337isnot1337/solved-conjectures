# A finite spacing bound at seven summands

[Pairwise sums](README.md) · [Rigidity argument](rigidity.md) · [Issue 1364](https://github.com/1337isnot1337/solved-conjectures/issues/1364) · [Lean proof](QuartetSpacing.lean)

Let $`A\subseteq[1,2N]`$ contain no complete set of pairwise sums of seven distinct **integers**. The summands may lie outside $`A`$ and need not be positive. Write $`E=\{x\in[1,N]:2x\in A\}`$ and let $`m`$ count the odd integers of $`[1,2N]`$ missing from $`A`$.

## Statement

Choose integers $`p\le q`$, a subset $`R\subseteq E\cap[p,q]`$ of one parity $`a`$, and a member $`w\in E`$ of the opposite parity. Set $`l=2p-q`$ and $`h=2q-p`$. Assume

```math
w\ge h,\qquad
\lvert R\rvert(\lvert R\rvert-1)>(q-p+1)(12m+4).
```

For distinct $`u,v\in E`$ of parity $`a`$ with $`l+u+v\ge w+2`$, `endpoint_spacing` gives

```math
\lvert u-v\rvert>D,\qquad D=\min(w+l-2,\ 2N-w-h).
```

Suppose further that $`p\ge1`$, $`100(q-p)\le p`$ and $`w\ge2p`$. Then $`h\le51w/100`$, $`l\ge1`$ and $`N\ge w\ge2`$, so $`D\ge49w/100`$. Thus `mixed_spacing` strengthens the $`w/3`$ separation in [section 2](rigidity.md#2-concentration-forced-by-one-exception) under the displayed finite hypotheses. If $`L\le N`$ and $`l+2L\ge w+2`$, `tail_packing` bounds the number of members of $`E\cap[L,N]`$ of parity $`a`$ by

```math
1+\left\lfloor\frac{N-L}{D+1}\right\rfloor .
```

## Proof

The ordered pairs of distinct points of $`R`$ have integer midpoints in $`[p,q]`$. Some midpoint has more than $`12m+4`$ ordered pairs. Write $`P`$ for their common sum. For any forbidden set $`B`$ of size at most $`3m`$, choose two pairs with disjoint endpoints and first entries $`x,y`$. For a third first entry $`z`$ form the quartet

```math
b=x+y+z-P,\qquad 2x-b,\qquad 2y-b,\qquad 2z-b.
```

Excluding the four previously used endpoints leaves more than $`4\lvert B\rvert`$ choices. Each forbidden value rules out at most four, since each expression has slope 1 or $`-1`$ in $`z`$. The four resulting integers are distinct, have parity $`a`$, and lie in $`[l,h]`$. Their pairwise sums are twice the six chosen endpoints.

Take the triple $`u+v-w,w+u-v,w+v-u`$. Its entries have the other parity, are distinct, and sum in pairs to $`2u,2v,2w`$. If $`\lvert u-v\rvert\le D`$, translating $`[l,h]`$ by any of the three entries stays within $`[2,2N]`$. For the first translate use the cutoff on $`u+v`$ and $`h\le w`$. For the other two use the two terms defining $`D`$. Take $`B`$ to be the union of the missing odds translated by the negatives of the three entries. Avoiding $`B`$ now forces every cross sum into $`A`$, a contradiction. Finally, intervals of $`D+1`$ consecutive integers starting at $`L`$ each hold at most one tail point.

## Attribution and limits

[Choi, Erdős and Szemerédi](https://doi.org/10.4064/aa-27-1-37-50) posed the threshold problem. [Van Doorn](https://arxiv.org/abs/2605.00040) distinguishes the integer and positive conventions. [Koch’s Theorem 2](https://doi.org/10.5281/zenodo.24543678) gives the earlier comparison with the five-summand extremum. See the [source comparison](sources.md).

The quartet, forbidden-value argument and triple come from [the repository’s rigidity proof](https://github.com/1337isnot1337/solved-conjectures/pull/1537). This module reuses [Farzan Ahmed Hossain’s Lean definitions and quartet construction](https://github.com/1337isnot1337/solved-conjectures/pull/2688), including [Seven.lean](https://github.com/1337isnot1337/solved-conjectures/blob/1ea657114da93b36ff5a5b780c601d69a7ad281c/lean/Conjectures/Erdos866PairwiseSums/Seven.lean). It makes the size test explicit and keeps both endpoint constraints. Selecting the band, justifying the orientation and completing the asymptotic stability theorem remain outside this module. The sharp growth order is unresolved here.

## Example

The [finite check](check_spacing.py) takes $`N=230400`$, $`p=19200`$, $`q=19392`$, $`w=96001`$, all odds and the doubles of 29 specified band points together with the doubles of $`46080,w,N`$. The size test is $`812>772`$. The script reconstructs all 556 possible one-parity quartets from opposite edge averages. All are even and none admits a fifth even summand. Seven summands would therefore need four even and three odd entries. None of the 465 possible odd triples works with any quartet. At $`L=38498`$ the tail has two even points, attaining the bound with $`D=115007`$. This example is checked separately in Python.

## Reproduction

The [replay script](verify_spacing.py) reads the published Lean dependencies from Git at `1ea657114da93b36ff5a5b780c601d69a7ad281c`. In a shallow checkout, first run `git fetch https://github.com/1337isnot1337/solved-conjectures.git 1ea657114da93b36ff5a5b780c601d69a7ad281c` if the commit is missing. With the repository’s Lean 4.35.0 dependencies available, run from the repository root

```sh
python3 research/erdos-866-pairwise-sums/check_spacing.py
cd lean
lake env python3 ../research/erdos-866-pairwise-sums/verify_spacing.py
```

The local replay compiled all six modules with warnings treated as errors and ran `leanchecker` on each. The axiom reports for all seven new lemmas and theorems contain only `propext`, `Classical.choice` and `Quot.sound`.
