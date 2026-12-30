# Lean formalization of symbol coverage in submatrices of Latin squares

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3923) with Claude Sonnet 5.6. OpenAI Codex and Cinna Davis wrote the proofs.

[Lean source](../../lean/Conjectures/LatinSquareSymbolCoverage.lean) (root module; the proofs are in the [submodules](../../lean/Conjectures/LatinSquareSymbolCoverage/)). All names below are in the namespace `LatinSquareSymbolCoverage`.

The formalization is **partial**. The results on prescribed dimensions, prescribed numbers of rows and square submatrices, and the upper bound on $`3n-\Gamma(n)`$, are proved outright. The random-square lemma, the simultaneous lower bounds and the lower bound on $`3n-\Gamma(n)`$ assume a published decomposition theorem which is not proved in Lean.

## The assumed theorem

`BarberKuhnLoOsthusTaylor` is a proposition, taken as an explicit hypothesis `hB`. It states Theorem 1.2(i) of [Barber, Kühn, Lo, Osthus and Taylor](https://arxiv.org/abs/1603.01043) for $r=3$: for every $`\varepsilon>0`$ and all large $n$, a tripartite graph with three classes of size $n$ in which every vertex has equally many neighbours in the two other classes, and at least $(24/25+\varepsilon)n$ in each, decomposes into triangles. No axiom is declared.

## Definitions

A `Square n` is a function `Fin n → Fin n → Fin n`; `IsLatin L` says that rows and columns are injective. Logarithms are natural.

* `missed L X Y` counts the symbols absent from the rows `X` and columns `Y`; `minMissed L a b` is $`M_L(a,b)`$; `M n a b` and `G n a b` are $`M_n(a,b)`$ and $`G_n(a,b)`$.
* `coverSide L` is $s(L)$, `s n` is $s(n)$, and `colNumber n a` is $`b_n(a)`$.
* `missedIn L k X Y` is the set of labels of class `k` missed by the sets `X`, `Y` in the two other classes. Classes 0, 1, 2 are rows, columns, symbols, and `card_missedIn_two` identifies class 2 with `missed`.
* A cover is a set of cells whose rows, columns and symbols meet every label (`IsCover`). `IsMinimalCover` asks each cell to have a private label, and `isMinimalCover_iff_minimal` proves this equivalent to minimality under inclusion. `gammaL L` is $`\Gamma(L)`$ and `gamma n` is $`\Gamma(n)`$.
* `lam n a b` is $ab/n$ and `entropy n a b` is $`\log\binom na+\log\binom nb`$.

## Prescribed dimensions

* `tendsto_M`: if eventually $`a,b\ge1`$, $a,b=o(n)$ and $H=o(ne^{-\lambda})$, then $`M_n(a,b)/(ne^{-\lambda})\to1`$.
* `tendsto_G`: if eventually $`a,b\ge1`$ and $a,b=o(n)$, then $`G_n(a,b)/(n(1-e^{-\lambda}))\to1`$. `G_uniform` is a uniform form of the same statement.
* `M_le_mul_exp`: $`M_n(a,b)\le ne^{-\lambda}`$ for all $`a,b\le n`$. `M_lower` is a uniform form of the matching lower bound.
* `tendsto_M_example`: for fixed $`0\lt c\lt 1/2`$ and $`a=b=\lfloor\sqrt{cn\log n}\rfloor`$, $`M_n(a,a)/n^{1-c}\to1`$.
* `tendsto_G_sqrt`: $`G_n(\lfloor\sqrt n\rfloor,\lfloor\sqrt n\rfloor)/n\to1-1/e`$.

## Prescribed number of rows

* `colNumber_bounds`: there is $`H_0`$ such that whenever $a\ge H_0$ and $`n/a\ge H_0`$, with $h=\min(a,n/a)$,

```math
\log h-3\log\log h\lt\frac{a\,b_n(a)}{n}\le\log h+\log\log h+9 .
```

* `tendsto_colNumber`: for $a\to\infty$ and $a=o(n)$, $`b_n(a)`$ is asymptotic to $(n/a)\log\min(a,n/a)$.
* `tendsto_colNumber_rpow`: for $`0\lt\alpha\lt 1`$, $`b_n(\lfloor n^\alpha\rfloor)`$ is asymptotic to $`\min(\alpha,1-\alpha)\,n^{1-\alpha}\log n`$.

## Square submatrices

* `s_bounds`: for all large $n$,

```math
\tfrac12\log n-3\log\log n\lt\frac{s(n)^2}{n}\le\tfrac12\log n+\tfrac12\log\log n+5 .
```

* `lt_s_sq`: for every $`\varepsilon>0`$ and all large $n$, $`s(n)^2/n\gt\tfrac12\log n-(\tfrac32+\varepsilon)\log\log n`$.
* `tendsto_s`: $`s(n)/\sqrt{n\log n/2}\to1`$.
* `every_square_small_cover`: for every $`\varepsilon>0`$ and all large $n$, every Latin square of order $n$ has row and column sets of size at most $`(1+\varepsilon)\sqrt{n\log n/2}`$ containing every symbol.
* `exists_square_many_missed`: for $`0\lt\varepsilon\lt 1`$ and all large $n$, some Latin square is such that every choice of row and column sets of size at most $`(1-\varepsilon)\sqrt{n\log n/2}`$ misses at least $`n^{1-(1-\varepsilon)^2/2}/2`$ symbols.

## The random square and the three orientations (assume `hB`)

* `random_square_lemma`: for all large $n$ there is one probability distribution on Latin squares of order $n$ such that, with $`m=\lfloor n/\log n\rfloor`$, every class `k` and all $X,Y$ of sizes $`a,b\le m`$ with $`ab\le n\log n`$, the probability that fewer than $B/4$ labels are missed is at most $`2e^{-B/16}`$, where $`B=m\exp(-(ab+n)/(n-11m))`$. The written lemma has the weaker constant 3.
* `simultaneous`: there is an absolute $`c'>0`$ such that for every $`K>0`$ and all large $n$ some Latin square has, in all three orientations, at least $`c'\sqrt n(\log n)^2`$ missed labels for all $X,Y$ of sizes at most $`K\sqrt{n\log n}`$ with $`\lvert X\rvert\,\lvert Y\rvert\le n(\tfrac12\log n-3\log\log n)`$.

## Largest minimal covers

* `deficit_le` (no assumption): for all large $n$,

```math
3n-\Gamma(n)\le3\sqrt{n\log n/2}+9\sqrt{n/\log n}\,\log\log n .
```

* `le_deficit` (assumes `hB`): $`3n-\Gamma(n)\ge3\sqrt{n\log n/2}-15\sqrt{n/\log n}\,\log\log n`$ for all large $n$.
* `cover_size` (assumes `hB`): $`3n-\Gamma(n)=3\sqrt{n\log n/2}+O(\sqrt{n/\log n}\,\log\log n)`$.
* `tendsto_deficit` (assumes `hB`): $`(3n-\Gamma(n))/\sqrt{n\log n/2}\to3`$.

## Where the Lean proof differs from the written one

* **Edge estimate (1)** is `card_filter_edge`, with the error written out as $`28\theta/\delta^4`$.
* **Cut discrepancy (2).** The written proof samples rows. Lean bounds the cut counts through blocks of rows (`step_cuts`, `disc_after`) with $`\lfloor\sqrt{\lfloor\sqrt n\rfloor}\rfloor`$ blocks. The resulting bound on the discrepancy is of order one over the number of blocks.
* **Small cuts (3)** are `density_after`, with $`\lambda+2\xi`$ in place of $`\lambda+\xi`$. The one-matching moments (4) are `moments_hits`.
* **Probability statements in `MISSING.md`.** `disc_after` and `density_after` are deterministic statements about a sequence of matchings on which no exceptional event occurred. The union bound in `exists_square_missed` shows that such a sequence with all the required properties exists. The assertions that (2) and (3) hold with probability tending to one are not stated as separate Lean theorems.
* **Lower bound for squares.** `RECTANGLES.md` obtains it from the simultaneous bound. Lean obtains `s_bounds`, `lt_s_sq` and `exists_square_many_missed` from the prescribed-dimensions theorem (`M_lower`), as in the refinement in `ASPECT.md`, so they need no assumption.
* **Coupon argument.** The comparison with coupon collecting and Poisson splitting is replaced by a function `phi` defined by recursion, with an exponential bound (`phi_le_exp`), applied through successive exposure (`sum_phi_partners`). This gives the constant 2 in the lemma.
* **Cost of exposing an edge** is `card_pm_through` and `card_pm_le_div`.

## Not covered

The finite checks in `REVIEW.md` (all reduced squares of orders 2 to 4 and the switch counts on nine graphs) are computations, and are not reproduced in Lean. The remarks on sources and on open questions contain no statement to prove.
