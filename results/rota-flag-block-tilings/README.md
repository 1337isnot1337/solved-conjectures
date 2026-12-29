# Rota’s basis conjecture: prescribed flag blocks

**Status:** Partial result on an open problem.

**Rank five.** [Ali Uyar’s 12 December paper, version 2](https://zenodo.org/records/25128724/files/rota-basis-conjecture-rank-5.pdf#page=1) reports a Lean proof for five bases of an arbitrary rank-five matroid. The criterion here varies the rank and places extra restrictions on the inputs.

[Samuil Petkov](https://hexagonmath.org/pdf/2612.01721v1#page=2) also reports the rank-five case when the simplification is not three-connected. We did not rerun the external Lean proofs.

**Rectangular arrays.** [Sidhartha Mani and Pranjal Mittal, Theorem 1.1](https://hexagonmath.org/pdf/2612.06446v2#page=1) obtain $`m`$ rainbow bases from any $`m\ge36r`$ bases of a rank-$`r`$ matroid. Repeated elements have separate occurrences. The square case here has $`m=r`$.

**Large girth.** [Saman Farhat, Theorem 1.1](https://hexagonmath.org/pdf/2612.09660v1#page=2) gives a square rainbow decomposition for $`n`$ disjoint bases of a rank-$`n`$ matroid of girth at least $`n-q+1`$. For an integer $`q\ge2`$ it suffices that $`n\ge(q+1)(2q-1)`$ for $`q\ge3`$, or $`n\ge11`$ for $`q=2`$. Equivalently, the girth hypothesis asks that every set of at most $`n-q`$ elements of the union be independent. The project instead prescribes the flag blocks.

**Special matroids.** For $`m\ge r`$ input bases of rank $`r`$, [Yan-Cheng Lin, Theorems 1.1 and 1.2](https://hexagonmath.org/pdf/2612.01857v1#page=1) obtains an exact decomposition for pairwise disjoint bases of a split matroid. With overlaps and repetitions allowed, Lin obtains the same conclusion if the simplification of the restriction to the union of the bases, or its dual, is paving. Both results include $`m=r`$.

**Different matroids.** [Saman Farhat, Theorem 1](https://hexagonmath.org/pdf/2612.09042v1#page=1) allows $`k`$ matroids of rank $`m`$ on the union of $`m`$ disjoint rows, each spanning every matroid. For $`m\ge L(k)`$ with $`L(k)=(2\sqrt{2}+o(1))k^{3/2}`$, one can choose disjoint transversals, one basis for each matroid. This need not use all entries of the rows.

**Lean status:** partial. [`RotaFlagBlockTilings.lean`](../../lean/Conjectures/RotaFlagBlockTilings.lean) proves the prescribed-block criterion, its sharpness, the separate-budget criterion and the flag transfer with only the standard axioms. The transfer takes the square Rota statement for each nonunit quotient layer as an explicit hypothesis, as the written proof does. The other notes are not formalized. See the [formalization scope](FORMALIZATION.md).

An elementary Hall criterion tiles a bipartite grid by square blocks respecting specified row groups. The criterion is sharp under separate bounds on missing row and column adjacencies. It converts local square rearrangements of quotient bases into a full transversal decomposition for bases adapted to a common flag, subject to stated resource conditions. Neither an arbitrary flag instance nor the full conjecture is resolved.

**Subsequent work.** [Saman Farhat, Theorem 1](https://hexagonmath.org/pdf/2612.09045v1), cites these notes in reference 6 and uses overlapping cyclic intervals. If all rows are adapted to a common flag whose rank increments are at most three, the rearrangement works with one copy of each row. Here the block construction assumes the indicated local rearrangements and tiling conditions.

**Two final arrivals.** [David Ganz, Theorem 1.1](https://hexagonmath.org/pdf/2612.10658v1#page=3) allows the last two bases to arrive separately, with each placement irrevocable. The first $`n-2`$ bases must be adapted to a common flag with rank increments two. The ambient matroid must satisfy Ingleton’s inequality, be almost entropic, or have a pseudomodular lattice of flats. These restrictions matter when comparing online placement criteria.

[Ganz, p. 7](https://hexagonmath.org/pdf/2612.10658v1#page=7) compares this online setting with [joint completion in this project](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/rota-flag-block-tilings/TWO-ROW-COMPLETION.md). His [reference 4](https://hexagonmath.org/pdf/2612.10658v1#page=52) credits Cinna Davis and OpenAI Codex. Joint completion takes both final rows as input.

[Proof, attribution and written audit](PROOF.md) · [Coordination issue #298](https://github.com/1337isnot1337/solved-conjectures/issues/298)

[Irregular block factors](IRREGULAR-BLOCKS.md) remove rank divisibility in the stated local setting, and [multiplicity transfer](MULTIPLICITY-TRANSFER.md) combines exact local repeated-copy arrangements. Neither resolves arbitrary one-copy instances.

The [last-row cofactor transfer](UNRESTRICTED-LAST-ROW.md) and the [matroid witness transfer](MATROID-WITNESSES.md) cover noncoset schedules with stated local completion data. The unrestricted one-copy conjecture remains open.

[Grade switches](GRADE-SWITCH-CYCLES.md), the [two-row cycle coefficient](TWO-LATE-CYCLE-COEFFICIENT.md), the [one-sided sign formula](ONE-SIDED-SIGNED-COEFFICIENT.md), and [paired-factor tests](PAIRED-FACTOR-SIGNS.md) characterize aspects of the frozen alternating certificate. The [small-cut formula](SIGNED-SMALL-CUTS.md) gives odd-shore cancellation, exact two-edge splicing, and connected nonzero masks at the stated already-known block-sum ranks. They do not establish the unrestricted one-copy conjecture.

## Repetition and two prescribed final rows

For an arbitrary matroid of rank $n$, the [exchange and rounding argument](TRANSVERSAL-REPAIR.md) gives an exact rainbow decomposition whenever every element is repeated $k$ times for any integer $`k\ge Cn^{5/2}(\log(2n))^{3/2}`$, with an absolute constant $C$. This estimate needs no common flag.

At one copy, the [two-row theorem](TWO-ROW-COMPLETION.md) keeps an early placement fixed when the column flats come from deleting pairs of a reference basis and each reference element is missing twice. Every cycle pattern works if the two remaining bases are known together. A [Hall test](HALL-REPAIR.md) gives a short repair for another class of prescribed placements.

The [review, sources and checks](REPAIR-AUDIT.md) distinguish these statements from the earlier alternating certificate. The one-copy problem for arbitrary inputs remains open.
