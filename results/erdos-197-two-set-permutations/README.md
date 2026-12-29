# Two progression-free lists do not suffice

**Unranked.** On 3 December 2026 humanfia posted a [written proof](https://github.com/humanfia/math/blob/906cb4aab9fee6b8831d40055caa0c25a457f375/erdos/erdos_197/reference/proof.md#L1-L5) and a [Lean submission](https://github.com/humanfia/math/blob/906cb4aab9fee6b8831d40055caa0c25a457f375/erdos/erdos_197/Solution.lean) for the same question. Our [written argument](https://github.com/1337isnot1337/solved-conjectures/issues/926#issuecomment-7657248736) followed on 12 December. See the [statement comparison, dates and verification limits](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-197-two-set-permutations/AUDIT.md#earlier-public-submission).

[Yi Yu’s 1 December paper](https://zenodo.org/records/24732205/files/ext_erdosproblems_197_erdos_197_sc_ext1.pdf#page=1) rules out a cell containing all sufficiently large joint polynomial return times to an open set of a torus, assuming at least one positive return. The full problem allows arbitrary cells.

[Peilin Liu’s paper](https://github.com/peilinliu66-dev/number-theory-notes/blob/0a3d2157e9585f0a004c92f7a3e72e67188fbe49/JSP-000186.pdf#page=1) also gives a negative answer. The [13 December mathematical submission](https://github.com/TheJustinSunPrize/awards/pull/5796) and the [17 December Lean submission](https://github.com/TheJustinSunPrize/awards/pull/5849) are separate records. Neither changes the date of humanfia’s earlier submission.

**Negative answer to [Erdős problem 197](https://www.erdosproblems.com/197).**
Three lists are necessary and sufficient. This is a written proof
with an [author audit and finite checks](AUDIT.md). The written argument has had no
independent review, external refereeing or local Lean verification.

**Theorem.** If two one-sided lists between them contain each positive
integer exactly once, then in one of them there are positions
$`i\lt j\lt k`$ whose entries satisfy $`a_i+a_k=2a_j`$.
The common difference may be positive or negative. Equivalently, two
permutable sets cannot partition the positive integers. The minimum
number is therefore three, by the construction in Davis,
Entringer, Graham and Simmons,
[Concluding Remark 3, p. 89](https://mathweb.ucsd.edu/~ronspubs/77_06_no_long_aps.pdf#page=9).

The same assertion about finding a progression holds for two lists
covering all the integers in any infinite arithmetic progression, by
restriction, deletion of repeats and affine relabelling. There is no
claim about four-term progressions or an enumeration with positions
ordered like the two-sided integers.

## Proof

Suppose there is a counterexample. A useful feature of one-sided
enumerations is that any fixed entry eventually precedes every
sufficiently large integer of its colour. For such an early entry
$`a`$ and a later middle integer $`n`$, the reflection $`2n-a`$,
if in the same list, must occur before $`n`$. The proof combines
these comparisons with what can be seen from triples of typical
integers at a common scale.

1. [Limit laws](MODEL.md) encode list ranks by weighted scores and
   retain both ordinary residues and oscillatory phases. A tie of
   adjacent scores in a limiting progression forces all three scores
   to agree. Early entries give a separate inequality even when
   the two reflected colours are dependent.
2. [Packing on a line](PACKING.md) shows that at fixed real position
   and residue, variation in a colour's score can occur on at most
   half the connected phases. Equality forces the inverse image of a
   half-circle. This step uses the earlier [real atomicity result](background/BOUNDED-LAG.md#3-why-real-scores-must-have-atoms).
3. [Orders on half-circles](ORDERS.md) and
   [propagation between positions](CELLS.md) give a dichotomy. At
   almost every position a colour of mass at least half has a single
   score, or both colours occupy complementary half-circles with
   affine dependence on position throughout the line.
4. [Selection at consecutive doubles](SELECTION.md) treats the first
   alternative. If it holds at almost every residue, the
   [doubling rigidity lemma](background/DOUBLING-RIGIDITY.md) and the earlier
   [binary order and density argument](background/oscillation/density.md)
   give a contradiction.
5. [Restriction to arithmetic progressions](REDUCTION.md) turns
   the remaining alternative into a sequence of windows with
   alternating intervals of asymptotically equal length and a
   vanishing proportion of errors. This uses one carefully chosen
   residue class at a time.
6. [The final anchor comparison](BLOCKS.md) rules out even those
   approximate windows. A second limit keeps the indices of the
   intervals as well as the ordinary residues. Early anchors identify
   the lower branches of the index order. One intermediate anchor
   reflects two parts of the same interval to opposite sides of its
   common score, which is impossible.

These two contradictions exhaust the alternatives in step 3 and
prove the theorem. The [supporting arguments](background/README.md)
are included here with their research history.

The [finite checks](check_phase.py) exercise local identities and
examples separately. The proof uses no finitary extrapolation from
these computations.
