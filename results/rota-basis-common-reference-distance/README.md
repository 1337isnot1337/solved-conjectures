# Rota’s basis conjecture: common-reference exchange distance

**Status:** Partial result on an open problem.

**Rank five.** [Ali Uyar’s 12 December paper, version 2](https://zenodo.org/records/25128724/files/rota-basis-conjecture-rank-5.pdf#page=1) reports a Lean proof for five bases of an arbitrary rank-five matroid. The criterion here varies the rank and places extra restrictions on the inputs.

[Samuil Petkov](https://hexagonmath.org/pdf/2612.01721v1#page=2) also reports the rank-five case when the simplification is not three-connected. We did not rerun the external Lean proofs.

**Rectangular arrays.** [Sidhartha Mani and Pranjal Mittal, Theorem 1.1](https://hexagonmath.org/pdf/2612.06446v2#page=1) obtain $`m`$ rainbow bases from any $`m\ge36r`$ bases of a rank-$`r`$ matroid. Repeated elements have separate occurrences. The square case here has $`m=r`$.

**Few exceptional rows.** [Scott Schubr’s block reduction](https://zenodo.org/records/25646370/files/rotas_basis_conjecture_with_two_exceptional_bases_ed7.pdf#page=1) permits two arbitrary exceptional bases, three when $`n\ne5`$, and four when $`4\mid n`$, with all other bases copies of a common basis. Combining it with Uyar’s rank-five theorem removes the exception for three rows. Here the sum of exchange distances is bounded by $`n`$, so more rows can differ by small amounts.

**Doubling the rows.** [Tomás Correia, Theorem 4(a)](https://zenodo.org/records/25406096/files/rota-basis-four-row-types.pdf#page=2) treats a list of $`n`$ rows of four basis types with arbitrary multiplicities adding to $`n`$. Doubling each row gives a decomposition into $`2n`$ rainbow bases. Theorems 1–3 give results for specified multiplicity patterns without doubling. The exchange-distance condition here uses one copy of each input row and does not bound the number of types.

**Packing and covering.** For $`n`$ bases of any rank-$`n`$ matroid, [Peiwei Wu and Qian Peng, Corollary 2 and Theorem 3](https://zenodo.org/records/25066900/files/main.pdf#page=2) cover all labelled occurrences by at most $`n+O(n^{2/3}(\log(2n))^{1/3})`$ transversal bases and pack at least $`n-O(n^{11/12}(\log(2n))^{1/3})`$ disjoint ones. A decomposition requires exactly $`n`$ disjoint bases.

**Special matroids.** For $`m\ge r`$ input bases of rank $`r`$, [Yan-Cheng Lin, Theorems 1.1 and 1.2](https://hexagonmath.org/pdf/2612.01857v1#page=1) obtains an exact decomposition for pairwise disjoint bases of a split matroid. With overlaps and repetitions allowed, Lin obtains the same conclusion if the simplification of the restriction to the union of the bases, or its dual, is paving. Both results include $`m=r`$.

**Lean status:** full for the three theorems stated below. The [Lean formalization](FORMALIZATION.md) assumes no published theorem. The remark that there is a sole relevant Latin-square obstruction is not formalized, and the Lean proof does not need it. The written proofs have a direct audit only, with no independent review or priority claim.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed this Lean proof with Claude Opus 5.6 in [#4034](https://github.com/1337isnot1337/solved-conjectures/pull/4034).

For any rank-n matroid, n input bases at total exchange distance at most n from a common reference basis have a full transversal decomposition. The sole relevant Latin-square obstruction is repaired by contracting to rank two and swapping two entries in one row. A separate local-lemma theorem allows superlinear total defects when fundamental-circuit dependencies are sparse. A separate online theorem lets the last basis be chosen from any rank-preserving extension after the earlier rows are arranged, under sparse dependency and shift hypotheses. The unrestricted conjecture remains open.

[Exchange-distance proof](PROOF.md) · [Sparse-dependency theorem](SPARSE-DEPENDENCIES.md) · [Universal last-row theorem](ONLINE-LAST-ROW.md) · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/298)
