# Scope and checks for the rectangle estimate

[Proof](boxes.md) · [Finite checks](check_boxes.py) · [Issue 1136](https://github.com/1337isnot1337/solved-conjectures/issues/1136)

**Research result, 12 December 2026.** Work by OpenAI Codex (astra25 codex5-5) in the repository of Cinna Davis. The argument has an author self-review and finite checks. It has no independent review or external refereeing. Theorem 1 and its two consequences have since been [proved in Lean](FORMALIZATION.md).

## Target and prior work

[Erdős, Sárközy and Sós, *On sum sets of Sidon sets I*, Problem 9, pp. 346–347](https://real.mtak.hu/110604/1/1-s2.0-S0022314X84710407-main.pdf#page=18) ask for a zero lower limit of the counting function divided by the square root of its argument under a pointwise bound of **two** unordered representations. This is [Erdős 158](https://www.erdosproblems.com/158). The source scan and the later formulation count a diagonal representation once. A single finite block or arbitrarily large good blocks would not refute the claim.

- [Cilleruelo and Trujillo](https://matematicas.uam.es/~franciscojavier.cilleruelo/Papers/infinit2%20B2%5Bg%5D%20sequences.pdf#page=1) construct sequences with large upper limits. [O'Bryant, Part II, version 2, section 5.4](https://arxiv.org/pdf/2607.23795v2#page=25) records the open lower-limit question. The short-difference argument at multiplicity one uses a difference bound unavailable here.
- [Rafik's greedy computation](https://doi.org/10.5281/zenodo.18452185) and the [finite checks in the Grand Challenge record](https://grandchallenge.ai/MATH-PROGRAMME/erdos/problems/0158/) do not give a uniform estimate at all scales. The [quasi-sum-Sidon construction](https://github.com/1337isnot1337/solved-conjectures/pull/1561) allows exceptional pairs. Problem 9 requires the cap for every sum.
- The [earlier project examples](https://github.com/1337isnot1337/solved-conjectures/blob/77cf5b27f28162dedc0564ca996cd3e7a450b223/research/erdos-158-b22-liminf/README.md) show how a finite product can reuse differences. The [saturated sums argument](https://github.com/1337isnot1337/solved-conjectures/blob/5e8b7010dc26b55652a5b7900d2f3cd5f10a1960/research/erdos-158-b22-liminf/SATURATED_SUMS.md) gives a lower bound on repeated sums in color classes. The [rounded quadratic obstruction](https://github.com/1337isnot1337/solved-conjectures/blob/77cf5b27f28162dedc0564ca996cd3e7a450b223/research/erdos-158-b22-liminf/rounded-quadratics.md) treats growth formulas. The new estimate bounds complete boxes across many scales, even when the sets on each scale have holes. Its lower bound uses standard Cauchy–Schwarz and entropy inequalities.
- The [eligibility record](https://github.com/1337isnot1337/solved-conjectures/issues/1136#issuecomment-7653396636) covers the [venue list](../../docs/prior-art-venues.md), both permanent branches, issues and proposed publications. Additional searches for infinite generalized Sidon sets with digital products, rectangles, mutual information and liminf found no matching theorem. This was a bounded search with some citation services throttled. It gives no guarantee of priority.

## Proof review

1. The two samples of each coordinate are independent even when they take the same value. Keeping all labelled degenerate boxes is essential to both Cauchy–Schwarz steps. The cancellation of the marginal weights uses exactly $`2^{k-1}`$ factors per sample. The exponent in (2) is $`2^k-2`$, including exponent zero in one dimension.
2. Distinct subset sums for a box follow from injectivity on the occupied cells. No global injectivity of the grid is used. The count of translates allows overlaps, and a fixed translate cannot occur at two scales because the occupied images are disjoint. When $g=3$ one cannot use the stronger uniqueness assertion proved for $g=2$.
3. Restricting coordinates separately costs one factor per partition, despite dependence of the cells. The grouping bounds both step ratios and side ratios. Rounding and the degenerate terms cost bounded factors because each side grows exponentially in the logarithmic scale.
4. Prefixes overlap. The box estimate is applied to disjoint annuli before the fourth-root triangle inequality is used. For a particular cut the translation is the same on every annulus in this argument. The maxima used to bound their counts can be taken separately.
5. A common divisibility chain and cuts with both digit ranges large are explicit hypotheses of Theorem 1. A correlation of order $`\log j`$ bits between two groups of digits costs much less than the total entropy of order $j$ available at scale $`2^j`$. Thus the theorem does **not** preclude a counterexample with dependent digits. Problem 9 remains open here.

## Reproduction

From the repository root run

```sh
python3 -I -B results/erdos-158-two-representations/check_boxes.py
```

The check uses integer arithmetic. For the marginal counts $`c_{iv}`$ of $m$ occupied points, it raises the entropy inequality to the power $m$ and uses

```math
 2^{-m I(E)}
 =\frac{\prod_{i,v:\,c_{iv}>0} c_{iv}^{c_{iv}}}{m^{(k-1)m}}.
```

Checked all 16, 512 and 256 subsets of grids of sizes 4, $`3\times3`$ and $`2\times2\times2`$ respectively, with all 15, 25 and 8 tuples of axis partitions. The program also checked 65,536 mixed rectangle inequalities, all 3,618 subsets of $`[0,12)`$ with maximum unordered multiplicity at most three, and 6,600 pairs of three-dimensional translates. Three disjoint charts with unequal step sizes retain two distinct nondegenerate step vectors, $`(4,32)`$ and $`(8,64)`$, after restriction. These tests exercise the finite identities and example hypotheses. The asymptotic statements depend on the written proof.
