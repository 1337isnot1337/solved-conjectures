# Lean formalization of bounded gaps with Poissonian pair and triple correlation

The module [`PoissonCorrelationsBoundedGaps.lean`](../../lean/Conjectures/PoissonCorrelationsBoundedGaps.lean) formalizes the main theorem of the [written proof](PROOF.md). It defines the explicit sequence and proves every stated property: strictly increasing and nonnegative terms, mean spacing one, every gap below three, limsup of the gaps equal to three, and Poissonian ordered distinct-index pair and triple correlations for all bounded intervals. The proof uses no `sorry` and no custom axioms. Its axioms are exactly `propext`, `Classical.choice` and `Quot.sound`.

## The sequence

The definitions follow the source. `M b` is $`3b^4`$, the size of the alphabet $`\{1,2,3\}\times\{0,\ldots,b-1\}^4`$. `P b` is $`b(3b^4)^b`$, the length of the lexicographic list of all words of length $`b`$. Stage $`b\ge1`$ is $`P_{b+1}`$ copies of that list and starts at block `stageStart b`. Block `n` gets the letter `letterCode n`, which is digit `p` (most significant first) of the word index `q` in base $`3b^4`$. The block lies on $`[2n,2n+2)`$. It always has a point in its even cell at offset $`(u_1+1/5)/b`$. When $`c=3`$ it also has points in its odd cell at offsets $`(u_i+i/5)/b`$ for $`i=2,3,4`$. `seq i` lists these points sorted within each block, and it is the source's $`\gamma_{i+1}`$.

## Main statement

`pairStat γ I N` is $`\frac1N\#\{(i,j): i\ne j,\ \gamma_j-\gamma_i\in I\}`$ with $`i,j\lt N`$. `tripleStat γ I₂ I₃ N` is $`\frac1N\#\{(i,j,k)\ \text{pairwise distinct}: \gamma_j-\gamma_i\in I_2,\ \gamma_k-\gamma_i\in I_3\}`$ with all indices below $`N`$. These are the source's $`T_2`$ and $`T_3`$ over the first $`N`$ terms. A bounded interval is a bounded order-connected subset of the reals: open, closed, half-open, a single point or empty. Its length is its Lebesgue measure.

**Lean excerpt**

```lean
theorem main_theorem :
    StrictMono seq ∧ 0 ≤ seq 0 ∧
    Tendsto (fun N : ℕ => seq N / ((N : ℝ) + 1)) atTop (𝓝 1) ∧
    (∀ i, seq (i + 1) - seq i < 3) ∧
    limsup (fun i => seq (i + 1) - seq i) atTop = 3 ∧
    (∀ I : Set ℝ, IsBoundedInterval I →
      Tendsto (pairStat seq I) atTop (𝓝 (MeasureTheory.volume I).toReal)) ∧
    (∀ I₂ I₃ : Set ℝ, IsBoundedInterval I₂ → IsBoundedInterval I₃ →
      Tendsto (tripleStat seq I₂ I₃) atTop
        (𝓝 ((MeasureTheory.volume I₂).toReal * (MeasureTheory.volume I₃).toReal)))
```

The third conjunct is $`\gamma_N/N\to1`$ written with zero-based indices. `exists_bounded_gaps_poisson_pair_triple` states the same properties for some sequence. Some component results also have their own names: `seq_gap_lt`, `seq_limsup_gap`, `seq_mean_spacing`, `pairCorr_tendsto` and `tripleCorr_tendsto`.

## Proof outline

The Lean proof follows the source's argument except at the limit step for exact offsets, described under **Exact offsets** below.

* **Gaps.** Every even cell holds a point, so each gap is below three. For $`b\ge2`$ each word starts with two letters having $`c=1`$, with $`u_1=0`$ and then $`u_1=b-1`$, which gives a gap of $`3-1/b`$ (`exists_gap`).
* **Block averages.** `block_avg_upper` and `block_avg_lower` show the following. Take a bounded block statistic controlled by a function of the $`2D+1`$ letters around the block. Suppose its expectation under independent uniform letters tends to $`L`$. Then its averages over every prefix of blocks tend to $`L`$. Within one word the list average is exactly that expectation (`word_avg`), and blocks near word boundaries, incomplete lists and early stages contribute a vanishing fraction.
* **Expectations.** The window expectation of the binned count splits into a sum over cell patterns, which is `Ewin_F3bin` and `Ewin_F2bin`. The source's weight identity $`\rho(c)+\rho(c+1)=2`$ (`rho3_shift`, `rho2_shift`) comes from a finite Boolean check, `key3` and `key2`, carried out by `decide`. Averaging over the anchor parity reduces the sum to lattice counts (`Ewin_F3bin_eq`, `Ewin_F2bin_eq`). These are within $`O(1/b)`$ of $`2|I_2||I_3|`$ and $`2|I|`$ (`Ewin3_upper`, `Ewin3_lower`, `Ewin2_upper`, `Ewin2_lower`).
* **Exact offsets.** The exact offsets differ from the grid offsets by less than $`1/b`$. The source passes to continuous uniforms and uses bounded convergence. The Lean proof replaces that step with a sandwich: closed intervals are widened by $`1/b`$ and open intervals are shrunk by $`1/b`$ (`F3rel_le_bin`, `F3bin_le_rel`).
* **Actual points.** `bridge3` and `bridge2` show that the count of actual point tuples anchored at a block equals the window functional of the neighbouring letters.
* **From blocks to the first N terms.** `tripleCount_K_upper` and `tripleCount_K_lower` compare the counts over the first $`N`$ points with block sums. `squeeze_up` and `squeeze_lo` then use $`K_m/m\to2`$, where $`K_m`$ is the number of points in the first $`m`$ blocks.
* **General intervals.** Every bounded interval lies between $`(x,y)`$ and $`[x,y]`$ with length $`y-x`$ (`interval_sandwich`). This gives all bounded intervals at once.

## Coverage

The module covers the main theorem of [PROOF.md](PROOF.md) completely: the explicit sequence, mean spacing one, gaps below three with limsup three, and the pair and triple limits for all bounded intervals.

The order-$`k`$ bounds of the [finite-order theorem](FINITE-ORDER.md) are not in this module. They have an [external Lean proof](README.md#external-lean-proof-of-the-mission-goal):

```math
\lceil k/2\rceil\le G_k\le k/2+O(\sqrt{k\log k})
```

The [interpolation note](INTERPOLATION.md) is not in this module either. The external proof uses a variant of its lemma as a helper (`interp`), with 200 in place of 8 and for every order $`K\ge2`$.

## Checks

No independent mathematical review of the written proof is recorded here. The module is imported by `lean/Conjectures.lean`, and both main theorems are in the axiom audit of `scripts/verify_lean.sh`.

The module was checked with `lake env lean -DwarningAsError=true Conjectures/PoissonCorrelationsBoundedGaps.lean` and built with `lake build Conjectures.PoissonCorrelationsBoundedGaps` under the pinned toolchain. `#print axioms` for `main_theorem` and `exists_bounded_gaps_poisson_pair_triple` report `[propext, Classical.choice, Quot.sound]`.
