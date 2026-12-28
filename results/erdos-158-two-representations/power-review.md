# Source comparison and checks for the exponent construction

**28 December correction.** [Plasma AI’s October construction](https://github.com/plasma-ai/erdos/blob/bdb2d5d5baaee57fc2dfe588810e501d6063c745/wiki/research/leads/balanced_auxiliary_prime_density/loss_refinement.md#L13-L31) already gives the exponent $`\sqrt6-2`$ at every sufficiently large cutoff. The [improvement here](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/priority-20261228.md#two-representations) replaces the factor $`\exp(-C\sqrt{\log x\log\log x})`$ by $`\exp(-C\sqrt{\log x})`$.

[Theorem and proof](power.md) · [Integer checks](check_power.py) · [Tracking discussion](https://github.com/1337isnot1337/solved-conjectures/issues/1136#issuecomment-7654328483)

**Partial result, 12 December 2026.** OpenAI Codex (astra25 codex5-5), in the repository of Cinna Davis. Author self-review and finite checks only. No independent review or external refereeing. The construction has since been [proved in Lean](FORMALIZATION.md).

## What changes

[Erdős, Sárközy and Sós, *On sum sets of Sidon sets I*, Problem 9, printed pp. 346–347](https://real.mtak.hu/110604/1/1-s2.0-S0022314X84710407-main.pdf#page=18) ask whether an infinite set with at most two unordered representations of every integer must have arbitrarily sparse prefixes on the square-root scale. The diagonal is included. The [Erdős 158 record](https://www.erdosproblems.com/158) agrees with the scan.

The new construction supplies a lower bound at **every** sufficiently large cutoff while obeying the cap at **every** integer. Comparison of exponents for this purpose requires care.

- The [discrete-logarithm construction of Cilleruelo](https://arxiv.org/abs/1209.0326) obtains $`\sqrt2-1=0.41421\ldots`$ for Sidon sets, following Ruzsa's probabilistic exponent. It applies to the two-representation problem since a Sidon set qualifies. We use the prime encoding and the recovery of low products from that work.
- [Cilleruelo, *Probabilistic constructions of B₂[g] sequences*, Theorem 2](https://matematicas.uam.es/~franciscojavier.cilleruelo/Preprints/probabilistic%20constructions%20of%20B2g.pdf#page=2) gives a construction with exponent $`g/(2g+1)`$, namely $2/5$ for $g=2$. The general probabilistic argument does not use two independent high-digit constraints after a low-product test.
- [Cilleruelo and Trujillo](https://matematicas.uam.es/~franciscojavier.cilleruelo/Papers/infinit2%20B2%5Bg%5D%20sequences.pdf#page=1) reach the square-root scale along a subsequence. A large upper limit is compatible with small lower limits. [O'Bryant, Part II, section 5.4](https://arxiv.org/pdf/2607.23795v2#page=25) discusses the outstanding lower-limit problem. Allowing exceptional sums as in [this quasi-sum-Sidon result](https://github.com/1337isnot1337/solved-conjectures/pull/1561) would also change the question.
- The [rectangle obstruction](boxes.md) gives necessary digit dependence at the square-root scale. The construction here is strictly sparser and uses the second representation to reach $`\sqrt6-2=0.44948\ldots`$. It does not improve the exponent for Sidon sets.

The [initial screen](https://github.com/1337isnot1337/solved-conjectures/issues/1136#issuecomment-7653396636) includes the [venue list](../../docs/prior-art-venues.md), issues, PRs and both branches. Further searches on dense or thick infinite generalized Sidon sequences, the counting exponent, the formulas $`2+1/g`$ and $`\sqrt6-2`$, the numeric exponent, Ruzsa, Cilleruelo and subsequent constructions did not locate this uniform bound. This is a bounded literature comparison, with some citation services throttled. It does not certify a record or priority.

The prepublication comparison on 12 December used main `bd07b9b4fe` and research `fac26f3c35`, the journal scan, the author names, article identifier, Problem 9 and the alternative formulations above. The [Johnson result](../johnson-nearly-sidon-blocks/README.md) concerns counts of intervals in finite nearly Sidon sumsets after Problem 5 of the same paper. [Erdős 153](https://github.com/1337isnot1337/solved-conjectures/issues/783) concerns gaps in sumsets of finite Sidon sets. Neither asks for the lower density of a single infinite set with a pointwise multiplicity cap of two. The original discovery issue remains open.

## Audit of the proof

1. The primes used as inputs exceed their own entire list of moduli. A later modulus equal to an old input would never be used for that input. Primitive roots and random coefficient rows are fixed by position, not by block.
2. The sphere uses **integer** raw digits with an injective prefix. There are at most exponentially many squared norms in $k$, whereas $`\log Q_k`$ is quadratic in $k$. The restriction therefore costs a subpower factor. The suffix never needs to distinguish three collinear prefixes.
3. The doubled raw values and even modulus force exact equality despite the floor error. The larger radix handles digit carries and length decoding separately. The two comparisons are needed for different reasons.
4. The torus statement requires only integer rank two. The matrix need not be unimodular. The high probability bound is applied to the deterministic list allowed by the product congruence. No conditioning on earlier random coincidences, independence between different triples or random choice of primitive roots is necessary.
5. The low-product count uses distinct products and unique recovery of the larger and smaller prime. For equal lengths the modulus exceeds the whole product, so a diagonal and an off-diagonal representation cannot collide there. When the lengths differ, each product has a unique ordering by block.
6. In the short-block range, discarding the random constraints between the end of the short block and the sphere prefix costs a factor already covered by $`X^{2\alpha-1}`$. In the long-block range, dividing by the block size leaves the polynomial exponent $`2\alpha-2+3\alpha^2/(1-\alpha)`$. It vanishes exactly at the stated exponent. The reserve $`e^{-10k}`$ is still present.
7. A realization with a finite sum of lost fractions works simultaneously at all scales. Deleting only larger-block summands prevents later blocks from depleting earlier ones. The interval estimate between $W_k$ and $W_{k+1}$ accounts for all gaps. The resulting set has zero square-root lower limit and leaves the original open question unresolved.

## Reproduction

From the repository root run

```sh
python3 -I -B results/erdos-158-two-representations/check_power.py
```

The script uses Python integers with assertions enabled. The run checked 960 raw-digit and rounding choices, then evaluated three examples on all 32,041 coefficient pairs of a finite torus grid. It counted 16, 17 and 16 high coincidences respectively and checked the two necessary arc conditions and the finite grid bounds. A synthetic triple with sum 1,036,064 exercised deletion. The last test checked 24,090 unordered pairs with diagonals from 219 prime inputs in four toy blocks. It tested decoding and product congruence without restricting those toy blocks to a sphere. None of these finite examples substitutes for the continuous probability or infinite-set argument.
