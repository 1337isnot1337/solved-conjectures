# Checks on the pair-difference argument

[Proof](PAIR-DIFFERENCES.md) · [Issue 950](https://github.com/1337isnot1337/solved-conjectures/issues/950) · [Source comparison](SYMMETRIC-REVIEW.md) · [Finite calculations](check_pair_differences.py)

**12 December 2026.** Cinna Davis and OpenAI Codex (GPT-6.3 Astra, astra25/codex5-4). This is a written sufficient condition with author checks. There has been no independent review, external refereeing or Lean verification.

## Comparison

The target is the full question of [Erdős, 1977, Section 6, scan page 15](https://users.renyi.hu/~p_erdos/1977-27.pdf#page=15) with doubles. See the [initial venue check](SINGULAR-AUDIT.md) and [refresh](SYMMETRIC-REVIEW.md). I compared the repository's earlier results on regular cardinals, neighborhoods and repeated differences with [Dominik-O22, 2 December, Sections 2–6](https://github.com/Dominik-O22/erdos949-regular/blob/5af72c59bd/docs/zfc.md) and the [external report](https://erdosproblemaday.com/submission/m5yv8g). I checked the upstream document history through 5af72c59bd and searched for pair-coloring, singular cardinal, bounded partition and sum-free formulations. I found no previous reduction of this criterion to pairs or confirmed resolution of the unrestricted question. The earlier coverage limitations remain.

We use the fixed-direction midpoint observation, block gluing and the scale argument from that line of work. The three scales 2, 3 and 5 and comparing dyadic ratios by pigeonholing three offsets already occur in the earlier work. Two changes are important here.

1. Whenever a large family of internal sums forces us to take midpoints, one may take a large star **or retain an independent subset**. A large matching alone would not justify a common endpoint. Each midpoint step is therefore a homothety of ratio one half on the surviving points of each block.
2. A good family supplies a fixed conflict in its own union. The identity (6) converts the obstruction to the comparison rule into a forbidden difference between two fixed offsets. For an integer multiplier greater than one, we first exclude that difference via scale 32 using only ratios at most one. This avoids needing arbitrary further midpoints to decide several predicates at once.

The hypothesis in the earlier Section 6.2 implies the pair-count requirement here. With the two conventions for defects aligned, a center at displacement $`p(x-y)/2^j`$ corresponds to a starting point with step $`p(x-y)/2^{j-1}`$. The latter is $`p`$ times the difference between $`y`$ and the average formed from one copy of $`x`$ and $`2^{j-1}-1`$ copies of $`y`$. Repeating all terms brings the number of terms to $`2^{26}`$. At the level of the partition properties, a coloring of pairs can be extended arbitrarily to other finite subsets. We do not assert that the respective hypotheses have been separated by a model, nor that the partition property for pairs always holds at the continuum.

## Quantifier checks

* A fixed size bound is needed only inside one input set of pair directions, in the choice of $`e_i`$. No union of arbitrarily varying small exceptional sets is taken across all indices.
* In the dichotomy a block has small size. If the degrees are unbounded over the entire family, they remain unbounded after deleting any bounded initial segment. At each of fewer than $`\mu`$ previous choices, the earlier indices have bounded supremum. This justifies choosing the next center and index.
* Conditions are inherited on each retained block. The offset can be chosen after the original translates, because any fixed vector eventually belongs to every $`W_i`$. Interpolation between two **fixed** offsets is a different operation. It uses a single common bound on the number of points deleted in each block.
* In (6) the old point giving $`a`$ need not be in any later restriction. Its identity as an element of an earlier block is used once. All further assertions about that point are fixed statements of membership in $`S`$.
* The successful scale comparisons and their contradiction branches are counted separately. In particular the four steps for (7) occur on a branch that terminates. The denominator bound includes the inheritance test after the ninth step.

## Reproduction

Run in this directory with Python 3.12 or newer.

```sh
python3 -I -O -B check_pair_differences.py
```

The script finds 11 sum-free patterns on the seven tested levels containing level 1. It checks (6) on rational basis vectors for eight scale choices, and every one of 32 assignments of the two possible output scales to the three offsets, including all 48 repeated-scale pairs. It also checks the 352 distinct rational multipliers against 5,057 endpoint pairs across depths zero through nine, and checks that the next halving can exceed the list. These are finite consistency checks. The cardinal arguments are in the proof.
