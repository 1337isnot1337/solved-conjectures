# Erdős’s logarithmic representation problem

[Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1382) · [Erdős problem 66](https://www.erdosproblems.com/66)

**Theorem.** For every real $`c>0`$ there is a single set $`A`$ of positive integers such that

```math
 r_A(n)=\#\{(a,b)\in A^2:a+b=n\}\sim c\ln n
```

as $`n`$ tends to infinity through **all integers**. The set can be chosen to satisfy $`r_A(n)\le c\ln n`$ eventually, or another set can be chosen with the reverse eventual inequality. The count is ordered and includes the diagonal. For unordered representations halve the asymptotic constant, since a diagonal changes the conversion by at most one.

With ordered counting, taking $`c=1`$ gives the limit in [Erdős (1980), printed p. 98, (4)](https://users.renyi.hu/~p_erdos/1980-03.pdf#page=10). The assertion also answers [Ruzsa (1989), Problem 2.7, printed pp. 77–78](https://www.imo.universite-paris-saclay.fr/media/filer_public/9e/65/9e659f35-dad7-4d8c-9e10-ab5b06125011/groupe-de-travail-en-theorie-analytique-et-elementaire-des-nombres_1987-1988.pdf#page=76). The constant and the set can be adjusted for a different logarithm base.

**Verification.** Written proof with a [direct author audit and source comparison](audit.md) and [finite arithmetic checks](check.py). No independent mathematical review or Lean verification.

## Why the construction uses rows

Independent choices with the desired expected count leave too many integers to control at the logarithmic scale by a direct concentration argument. We make many integers use the same random choice. This helps if many targets then give the same list of pairs of choices and if no pair of choices contributes too many representations.

To get both properties, split the positive integers into dyadic intervals. At each scale the low digits of a prospective summand belong to quadratic curves. The denominator of each curve depends on the row of the summand. For a fixed sum, averaging over rows produces the correct number of representations, even when the target in one field is zero. The two possible roots in one coordinate are symmetric after normalization. A coloring separates them at very low cost, except on a small set of rows. The representation lists on the remaining rows have short descriptions. A second estimate handles the exceptional rows simultaneously for all targets.

When a new pair of digits enters, the carry from the lower digits could reveal much more information about the target. A correction to the high index reduces the uncertainty to one comparison, which can be made to sufficient accuracy for both upper and lower estimates. This keeps the sums between stages in the main term, including sums across every change of scale.

## Proof guide

1. [Construction of the set and sampling probabilities](setup.md)
2. [Separating symmetric field roots at prescribed squared ratios](colors.md)
3. [Periods, primes, changes of modulus and corrections](schedule.md)
4. [Counting field solutions, ordinary carries and exceptional rows](rows.md)
5. [The nearby graphs and their exact leading term](near.md)
6. [Bounding the number of graphs for an entire window](lists.md)
7. [Rank estimates and contributions from far earlier intervals](ranks.md)
8. [Controlling intermediate gaps](middle.md)
9. [Concentration, the full integral and the side of approach](PROOF.md)

The proof uses the [earlier row rotation argument](https://github.com/1337isnot1337/solved-conjectures/tree/0771d38163ffd870df62b3629d2ea43fb4f0b1dc/research/erdos-66-logarithmic-bases), the [construction for Ruzsa’s qualitative stability question](https://github.com/1337isnot1337/solved-conjectures/tree/b761a7693667046d20cca164b7c4ae3227a3a133/research/ruzsa-slow-bases) and [Shi and Dong’s layered norm method](https://arxiv.org/abs/2607.20752). The earlier partial result on this problem gave a limit off an exceptional set. Its proof allowed large dips on infinitely many intervals.

## Earlier construction and citation

The [earlier partial proof](earlier/) and its [audit](earlier/AUDIT.md) explain how to attain the upper constant off sparse exceptional intervals. Its row rotation test is separate from the checks of the full limit.

If you use this result, please cite [the project](https://itsdavis.com/) and [this proof and its sources](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-66-logarithmic-bases/). Credit the earlier authors for the arguments identified in the [source comparison](audit.md). Where author context helps, link Cinna Davis on [GitHub](https://github.com/1337isnot1337) or [X](https://x.com/1337isnot1337).
