# Statement, sources and checks for Question 5.7

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026

Tracking issue https://github.com/1337isnot1337/solved-conjectures/issues/3244

## Exact question

Neil Hindman and Dona Strauss, [*Image partition regular matrices and concepts of largeness, II*](http://www.nhindman.us/research/largeiprpost.pdf), [Topology Proceedings **61** (2023), 49–76](https://topology.nipissingu.ca/tp/reprints/v61/tp61003p1.pdf). We use the author’s posted copy, identified on its first page as the final submission to the best of the author’s knowledge. The public journal extract gives the volume, pages and electronic publication in 2021 but does not show Section 5.

[Question 5.7](http://www.nhindman.us/research/largeiprpost.pdf#page=16) asks whether the J-set and B-set versions of (a) and (e) can join the equivalences of Theorem 5.6. Here (a) concerns all positive integer inputs whose outputs lie in the given set, and (e) only asks for existence. The comparison condition (h) is image partition regularity over $`\mathbb N`$ together with $`Az=\mathbf1`$ for some $`z\in\mathbb Z^v`$. Neither full row rank nor positivity of $`z`$ is part of (h).

* [Definition 2.1(4)](http://www.nhindman.us/research/largeiprpost.pdf#page=4) quantifies over finite families of sequences. A single index set and a single positive shift must work for a whole family. Our J-set misses the entire image pattern even though the matrix satisfies (h). This refutes both proposed equivalences. It does not decide whether the two J-set conditions are equivalent to one another.
* [Definitions 2.4 and 2.7](http://www.nhindman.us/research/largeiprpost.pdf#page=6) use boxes with all side lengths arbitrarily large. No ultrafilter idempotent is required for a B-set. Both B-set conditions are equivalent to (h).
* The separate sign note proves that (h), (a) and (e) remain equivalent without appealing to either strong class. With positive shifts, the B-set conditions join all the equivalences, including (l), in every rank. The literal negative shifts in [Definition 5.3 of the posted text](http://www.nhindman.us/research/largeiprpost.pdf#page=15) invalidate the comparison with (b) and (l) already in full rank. We make no claim about whether the journal changed the convention.

## Mathematical checks

**Density.** In Lemma 1 the inner mean is taken with the base point fixed. There is no use of a product measure or an exchange of ultrafilter limits. In Lemma 2 the exceptional sets lose less than half the density budget, and the individual thresholds can all be fixed before the number of required subsums is known.

The only word theorem needed for the density proof is the [density Hales–Jewett theorem](https://annals.math.princeton.edu/wp-content/uploads/annals-v175-n3-p06-p.pdf#page=2). Lemma 3 fixes its word length using one threshold. Lemma 4 uses that length to specify the number of variables in the next induction step. The good sums have positive density by slicing in one free group of coordinates. Each finite cube of such sums needs only finitely many translated-intersection estimates. This is why the varying sizes of the translations do not require uniform convergence.

For [Hindman, Leader and Strauss, Theorem 2.2(c) and (e)](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i2p29/pdf/#page=6), the first entries representation applies to the enlarged matrix with scaled coordinate rows. This is the same algebraic reduction as in the [earlier D-set proof](https://github.com/1337isnot1337/solved-conjectures/blob/43e13ab7c96e83e71da422fdf6d209163d29dad1/results/hindman-strauss-largeness/PROOF.md). A B-set need not be a translate of a D-set, by [Theorem 5.2 of the sequel](http://www.nhindman.us/research/largeiprpost.pdf#page=15). Here a single finite list of subsum conditions suffices. The final integer shift of the inputs is fixed before the arbitrarily large boxes are used.

**J-sets.** [Baumgartner, Theorem 2](https://people.dm.unipi.it/dinasso/ULTRABIBLIO/Baumgartner%20-%20A%20short%20proof%20of%20Hindman%27s%20Theorem%20%281974%29.pdf#page=1) is used twice. First, both positions of a chosen difference are fixed. The same witness for the common tail must work in two comparisons. Second, the ordered pairs of functions are fixed. Their differences add without changing signs. Keeping the first summand and grouping the rest modulo a power of two bounds both earlier block sizes by one fixed integer. A pattern passing the test against all blocks passes it against every finite past, so the required copies occur arbitrarily late.

**Translates.** The dyadic exclusion construction bounds the number of excluded multiples on every finite initial interval. The shrinking sets form a compact subsemigroup after taking the intersection of their closures with the density ideal. Testing a negative shift against multiples of the denominator times a power of two gives an integral row vector. For nonnegative matrices every entry must be positive, and the omitted residues force each to equal one. The idempotent preimage results used in this note are [Hindman and Strauss, Theorem 1.4](https://nyjm.albany.edu/j/2020/26-12p.pdf#page=3) for C-sets and the D-set theorem cited above.

## Independent internal readings

One independent Codex reader checked the complete density proof, SHA-256 `bf9c442fd5247152008a5297b80c5e9931438084dde66cca8c580700638848b0`, including the iterated means, density thresholds, finite induction, slicing, divisibility and rational reduction.

Two further Codex readers independently checked the J-set counterexample, SHA-256 `f933881d9d2c09fc24e4bd29faf43e9890a011234bdac3d581c0a6c11a8fcbc2`. Both checked the question and comparison condition, the matrix, the two finite unions arguments, the use of past blocks and the final obstruction.

Two other Codex readers independently checked the sign note including the comparison with the posted text, the density and idempotent arguments and the criterion for nonnegative matrices, conditional on the cited preimage theorems. One reader requested and verified the correction of two display delimiters. The final SHA-256 is `000a7a5ca6ee2b43df7f98cd0475b6b7dc65ed083a537f727b9f29aabdca132a`.

These readings on 27 December 2026 found no mathematical gap. The work is written mathematics. No computational certificate or external referee report is claimed. The readings did not include Lean verification. A [Lean formalization](FORMALIZATION.md) was added later.

## Search for previous answers

The [first paper](https://nyjm.albany.edu/j/2020/26-12p.pdf) and [our earlier result](https://github.com/1337isnot1337/solved-conjectures/issues/3218) concern idempotent hypotheses. The [sequel’s Theorem 4.7](http://www.nhindman.us/research/largeiprpost.pdf#page=13) concerns $`\mathbb Z`$, where the sign of an input is unrestricted. We checked related papers on [combinatorial preservation](https://arxiv.org/abs/2008.06501), [combinatorially rich sets](https://arxiv.org/abs/2402.14732), [density in amenable semigroups](https://arxiv.org/abs/2412.14281), [Moreira’s theorem](https://arxiv.org/abs/2501.16595) and [preservation near zero](https://arxiv.org/abs/2512.02596). Their classes, input domains or required patterns differ.

On 27 December 2026 we searched the title, author surnames, Question 5.7, the filename *largeiprpost*, and combinations of *image partition regular*, *matrix*, *preimage*, *Banach density*, *strong B set*, *J-set*, *strong J set* and *preserving largeness*. We checked web and arXiv results, DataCite, GitHub issues, repositories and pull requests, Hexagon, Palomar, the OpenAI manuscript index and catalogues in the [prior work guide](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/prior-art-venues.md), including Omega, Principia Math, Mathlib, Formal Conjectures, Open Math Agents and the Justin Sun Prize. Direct OpenAlex and Semantic Scholar requests were rate limited. We checked both repository branches and concurrent claims. We found no earlier resolution of Question 5.7. A bounded search cannot establish priority.
