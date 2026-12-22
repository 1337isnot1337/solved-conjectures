# Scope and proof audit

**11 December 2026.** This is the author’s audit of a written disproof. The [temporary review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) applies. There is no independent mathematical review or external refereeing. The binary case has since been [proved in Lean](FORMALIZATION.md). The [source note](SOURCES.md) records the prior-resolution search and its limitations.

## Quantifiers

* [The conjecture](https://arxiv.org/pdf/2610.08629v2#page=20) predicts an upper bound as well as a lower bound. A failure of its upper bound on primes alone suffices. For every fixed $k\ge3$ the exponent gain is $(k-1)/(k(k+1))>0$. It absorbs any fixed logarithmic factor and the loss $\exp(O_k((\log n)^{2/3}))$.
* A prescribed $T$ is fixed before any random choice. The construction may change with $T$. It succeeds simultaneously for all required output points for that one $T$. It does not assume the different outputs are independent.
* $kA$ allows exactly $k$ summands with repetition from a single set. All types of mixed sums must avoid $T$, including types involving many copies of one element. Only one type needs to realize the complement. Multiplication by $k$ must be onto in order to undo the translation of $T$.

## Checks on the proof

1. **Geometric estimates.** The box sizes have a rounding loss of at most one side length for $D$ and three for the second progression. Both are absorbed by $U$. In a heavy translate one can start with one word per distinct point and eliminate the unknown shift by subtraction. Over a composite modulus the selected integer minor only has to be nonzero as an integer. The adjugate gives at most $|\Delta|^d$ choices per pivot, even for nonunits. For arbitrary-dimensional elementary groups coordinates inject into the field in the large-characteristic case. In the other range the subspace argument works directly over the field.
2. **Order of choices.** The set of shifts is fixed before translating $T$. A common translation preserves the maximum local load. The sets $F_i$ may contain every label that can cause a conflict with the entire palette, even if no selected shift will use it. Their expected sizes are small because $hq=n$. Lower-order labels need no bound on their local load.
3. **Cancellations.** Zero is excluded from $F_i$ by avoiding each $(k-i)P$, and from the lists by discarding a few shifts. If repeated points have zero coefficients as maps on the group, they can be dropped in counting. A lower-order deletion only applies to a point whose own coefficient is nonzero as a map. This ensures the retained spoiling equation still meets the desired edge. A nonzero map may have a kernel, which is accounted for separately.
4. **Edge packing.** Only simple edges are needed as desired witnesses. Repetitions are retained in the forbidden witnesses. In the absence estimate, only the absence of earlier edges **disjoint** from the given edge is used before subtracting its neighbors. The cost of guessing a maximal packing is multiplied by its inclusion probability. The exponent margin $4r-2-(2r+1)=2r-3$ is positive.
5. **Counting a common core.** A single lower-order obstruction can spoil many choices. The sunflower is taken on unions of supports, before counting pairs. A first-type obstruction supported entirely on the core is limited by the disjoint labels, and a second-type obstruction must meet its own edge outside the core. Two pivots suffice even with other coincidences. A second-type petal has at most $2r-2$ vertices. This saves exactly the power $b^{2/r}$ used for the number of its possible labels. The remaining powers of $U$ pay for all lists. Finally $U^{-3U}$ absorbs the choices of the core and the union over all $g$.
6. **Separate upper bound.** Translating by $(k-2)a$ reduces the avoidance of $T_0$ to a two-sum obstruction. At three or more summands small input cardinality by itself need not preclude a large sumset. Counting the supersets of $T_0$ supplies the extra argument. The cited forbidden-sums theorem is a separate written result. Its status does not affect the disproof.

## Finite checks

Run the [check program](check_construction.py) with Python 3 and assertions enabled.

```sh
python3 -I -B check_construction.py
```

It exhausts nonempty hole sets and all pairs of initial sample and palette satisfying the pure exclusions in five small groups. It checks the mixed-sum exclusions directly with set operations. It also enumerates the actual thresholds in small cyclic groups using bit rotations. These examples check the conventions and finite steps. They give no numerical evidence for the asymptotic exponents at the much larger orders required by the estimates.

The finite run gave 104,544 trials, 44,440 with deletions. The column headed “Survival” counts cases where a point occurring with zero coefficient in an offending tuple survived all the deletions. “Coverage” counts trials in which both surviving sets were nonempty and the single designated type covered the complement.

| Group | Summands | Trials | Deletions | Survival | Coverage |
| --- | ---: | ---: | ---: | ---: | ---: |
| Cyclic of order 5 | 3 | 282 | 52 | 0 | 5 |
| Cyclic of order 7 | 4 | 1,582 | 495 | 0 | 7 |
| Cyclic of order 6 | 5 | 1,260 | 266 | 0 | 37 |
| Binary, dimension 3 | 5 | 61,200 | 26,187 | 1,512 | 967 |
| Ternary, dimension 2 | 4 | 40,220 | 17,440 | 0 | 125 |

For three, four and five summands in that order, the exact cyclic thresholds were $(1,0)$ at order 5 (omitting the inadmissible five-fold case), $(0,0,1)$ at order 7, $(2,0,0)$ at order 11 and $(1,1,0)$ at order 13.
