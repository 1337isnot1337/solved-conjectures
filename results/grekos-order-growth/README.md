# The asymptotic typical order of an additive basis

**Theorem.** Grekos's typical order after one deletion satisfies

```math
2h-2\le S(h)\le 2h-1\qquad(h\ge 3).
```

The [Lean proof](../../lean/Conjectures/GrekosGrowthEstimate.lean) establishes both bounds, the limit and the simultaneous prescription of deletion orders below. It also gives a [uniform bound on exceptional deletions](../../lean/Conjectures/GrekosUniformBound.lean) in abelian groups. See the [statements and checks](FORMALIZATION.md).

In particular $`S(h)/h\to 2`$. This answers [Plagne's Problem 6](https://gaceta.rsme.es/abrir.php?id=549#page=9) and the limit question in [Lambert, Lê and Plagne, Section 1.1, p. 2 after (7)](https://home.olemiss.edu/~leth/papers/additive_bases.pdf#page=2) and [Bienvenu, Girard and Lê, Section 1.4](https://ems.press/content/serial-article-files/37164?nt=1#page=9). The project’s two bounds alone leave a gap of one.

**Earlier claim.** [Xiao-Hui Yan, Theorem 1.1](https://www.researchgate.net/publication/418987456_The_exact_value_of_Grekos%27_S_function) states $`S(h)=2h-1`$ for every positive integer $`h`$, which also gives the limit. ResearchGate dates the upload to 8 December 2026, before the [11 December arguments](https://github.com/1337isnot1337/solved-conjectures/issues/1597#issuecomment-7638868154). See Yan’s [13 December notice](https://github.com/1337isnot1337/solved-conjectures/issues/1575#issuecomment-7664348763). This entry is unranked pending review of that proof. Our simultaneous prescription of deletion orders is a separate assertion. Our Lean proof covers the bounds displayed here and that prescription.

## Definitions and quantitative bounds

Let $`A`$ be a set of integers bounded below. Write $`jA`$ for sums of exactly $`j`$ terms of $`A`$ with repetitions allowed, with $`0A=\{0\}`$. Write $`G(A)`$ for the least positive $`j`$ for which $`jA`$ contains all sufficiently large integers, or infinity if there is no such $`j`$. Then

```math
S(h)=\max_{G(A)\le h}
\ \limsup_{\substack{a\to\infty\\a\in A}}G(A\setminus\{a\}).
```

Thus high deletion orders must occur infinitely often **in one basis**. The [upper bound](upper.md) improves the bound $`2h`$ of [Cassaigne and Plagne](https://doi.org/10.1090/S0002-9939-04-07344-7). The lower bound follows from the next assertion by taking all $`k_i=2h-2`$ and considering individual deletions.

**Prescribing deletion orders.** Let $`h\ge3`$, and let $`(k_i)_{i\ge1}`$ be any sequence of integers in $`[h,2h-2]`$. There is a set $`A\subseteq\mathbb N_0`$ with distinct marked elements $`b_1,b_2,\ldots`$ such that for **every** set of positive indices $`J`$,

```math
G\bigl(A\setminus\{b_i:i\in J\}\bigr)
=\max\bigl(\{h\}\cup\{k_i:i\in J\}\bigr).
```

Here $`\mathbb N_0`$ includes zero. The assertion allows empty, finite and infinite $`J`$. At the displayed order the sumset in fact equals $`\mathbb N_0`$. For instance, at $`h=10`$ one can assign order 13 to the odd indices and 18 to the even indices. Removing any nonempty collection of odd marks alone gives order 13. Removing even one even mark, with any other marks, gives order 18.

## Proof guide

1. The [cyclic group lemma](cover.md) constructs a set whose $`(h-1)`$-term sums fill the group, but whose differences of two $`(h-2)`$-term sums miss a long interval. This uses the Haight–Ruzsa method.
2. [Repeated digits](blocks.md) turn that separation into a permanent restriction at each mark $`b`$. Modulo the current period, ordinary residues $`P`$ satisfy $`(h-1)P`$ full and $`b\notin(h-2)P-(h-3)P`$. A small allowance for unrestricted digits lets us introduce a block without losing coverage near the old cutoff.
3. In the [construction](construction.md), each residue $`y`$ gets a list of positions for summands. At a stage devoted to $`b_i`$ we use either $`h`$ ordinary positions or $`h-1`$ and the mark. We also give every residue a choice of $`k_i`$ ordinary positions. A digit condition forces any representation of a chosen target to use a complete list. The separation from step 2 then makes the target impossible with fewer than $`k_i`$ terms after removing $`b_i`$. Returning to each mark infinitely often gives the result.

For the [upper bound](upper.md), suppose infinitely many deletions lose order $`2h-1`$. An omission forces a reflected copy of any fixed finite subset of $`(h-1)A`$ back into $`(h-1)A`$. Repeating this operation and exploiting one unused input in a chosen representation lets us construct increasingly large arrays of sums. Eventually a whole line in a grid avoids one mark, providing enough replacements to repair its deletion. The [uniform extension](extension.md) bounds the number of exceptions in terms of $`h`$ alone, even for translatable semigroups.

An [independent, concurrent digit-block proof](https://github.com/mk03133-netizen/grekos-typical-order/blob/17d1c7818838ac4a7ff45554522099d06ba88e7d/PAPER.md) gives the same limit with a square-root error. We use its method for forcing a complete list in step 3. The [source notes, attribution and review](REVIEW.md) distinguish that work, our earlier modular proof of the limit and the present strengthening. The written proof is self-reviewed and has had no independent review or refereeing. [Issue 1597](https://github.com/1337isnot1337/solved-conjectures/issues/1597) tracks the limit and [issue 1620](https://github.com/1337isnot1337/solved-conjectures/issues/1620) tracks the remaining choice between the two endpoints.
