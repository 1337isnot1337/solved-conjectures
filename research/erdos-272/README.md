# Erdős 272 and arithmetic progression intersections

**Source update, 29 December 2026.** Two preprints dated 14 December claim the exact maximum $`\binom{N}{2}+\lceil N/4\rceil`$ for every positive integer $N$. Both concern pairwise intersections of **distinct** members. The [problem record on 23 December](https://github.com/plasma-ai/erdos/blob/14395a4a7365b2a9884b34bd8436f879cf6b9974/wiki/problems/additive_combinatorics/E0272/_index.md) lists both as claims.

* [Samyak Jain, Theorem 1.1](https://github.com/samyakj5/erdos-272/blob/3ec1f327f5d213daad737881db9a4abe540c8909/README.md#L5-L23). The reported Lean endpoint check covers $`1\le N\le20`$ and $`N\ge300`$. The split check for $`22\le N\le299`$ covers preliminary bounds and case selection. The middle range, including $N=21$, still needs review of the written argument and computations.
* [Devin O’Keefe, Theorem 1.1](https://zenodo.org/records/25211062/files/Erdos272-v1.pdf#page=1). The floor form coincides with Yang’s formula below. [Page 2](https://zenodo.org/records/25211062/files/Erdos272-v1.pdf#page=2) cites the two-point result here and Jain’s manuscript. The [22 December assessment](https://github.com/plasma-ai/erdos/blob/14395a4a7365b2a9884b34bd8436f879cf6b9974/wiki/problems/additive_combinatorics/E0272/claims/evidence/verify/whole_claim/grade.md) evaluates a conditional implication and explicitly leaves numerical premises open.

We compared the statements without rerunning the [Jain](https://github.com/samyakj5/erdos-272/releases/tag/v3.7.2) or [O’Keefe](https://doi.org/10.5281/zenodo.25211062) verification packages. The arguments in this directory cover restricted cases.

**Partial results, 12 December 2026.** [Project issue #1474](https://github.com/1337isnot1337/solved-conjectures/issues/1474) gives the target and prior-work search. [Szabó, sections 5 and 6](https://page.mi.fu-berlin.de/szabo/PDF/aps.pdf#page=21), gives the construction and asks for the exact maximum. [Yang, Conjecture 1.3](https://arxiv.org/pdf/2607.23004#page=2), proposes $`1+\binom N2+\lfloor(N-1)/4\rfloor`$ for every positive integer $`N`$.

The [two-point theorem](SMALL.md) gives the exact maximum for every $`N\ge2`$ if **some two points together meet every member**. The pair may lie anywhere and need not belong to the family. Thus every counterexample to the unrestricted conjecture would have transversal number at least three. The [large-ground argument](TWO-POINTS.md) handles $`N\ge52`$. The new proof for $`16\le N\le51`$ uses [three bounds on contacts with a fixed pair](CONTACTS.md) and charges arithmetic progressions at both roots. The checks are [layers.py](layers.py), [small.cpp](small.cpp) and [transversal.cpp](transversal.cpp).

The [sharp common-pair bound](MINIMUM.md) gives at most $`|U|-a+2`$ nonprogressions sharing a fixed pair, where $`U`$ is their union and $`a`$ is their minimum size. The final unit is needed in general. It can be removed if three points are common or the distance between the two points is not divisible by six. The proof works for all spans and gives a four-cycle restriction on the possible triples through a point. The finite divisor check is [allowance.py](allowance.py).

The [weighted theorem and tree construction](TREES.md) determine the exact maximum of $`\sum_A (|A|-2)`$ over the nonprogressions containing a given point. The answer is at most $`\binom{N-1}{2}`$ and depends on the two distances to the ends. After removing the given point from each of these members, one can put a tree on each remainder with at most $`\lfloor(N-1)/8\rfloor+\lfloor(N-1)/12\rfloor`$ edge deletions needed for disjointness across all the trees. Both results have direct proofs. [Optional checks](trees.py) use Python 3.10 or later.

The [bound for a point in 22/23 of the family](HOLES.md) gives the exact maximum for every $`N`$ under that condition. In a counterexample every point would have to miss more than a fixed positive fraction of all members. The proof uses a geometric restriction on two or three sets avoiding a point and an all-size weighted count of missing triples. The [totient check](holes.py) uses standard Python 3.10+.

The [two-pair theorem](PAIRS.md) gives the exact maximum for every $`N\ge3`$ when two intersecting pairs each meet the whole family. These pairs can lie anywhere and need not be members. Thus a counterexample can be assumed maximal with either a unique two-element transversal or none. The [C++17 check](pairs.cpp) includes an upper bound using arithmetic closure and a matching of progressions to the available pairs.

The [common point argument](ANCHOR.md) gives the exact maximum for every $`N`$ if there exists a point missed by at most $`\lfloor(N-1)/4\rfloor`$ of the nonprogressions. It gives the sharp bound $`1+\binom N2`$ when $`N\ge16`$, all nonprogressions contain one point and **the family as a whole has no common point**. The same upper bound holds without a common point if the number of nonprogressions plus the number of two-element members is at most $`2(N-1)`$. See the [core lemma](CORE.md) and [C++17 verifier](anchor.cpp).

The [endpoint rectangle argument](RECTANGLES.md) gives the exact maximum for every $`N`$ if at most $`\lfloor(N-1)/4\rfloor`$ members of size at least four fail to be progressions. For the class singled out in [Yang, Remark 7.7](https://arxiv.org/pdf/2607.23004#page=11), in which every member of size at least four is a progression, it also gives the sharp maximum **without a common point** for $`N\ge16`$, namely $`1+\binom N2`$. The [C++17 check](rectangles.cpp) verifies the finite inequalities in the argument.

The [counting identity and window argument](WINDOWS.md) give the conjectured upper bound if intersections have sizes in $`\{1,2,3,4,5,7,8\}`$. Szabó's construction has intersections of size at most five, so this also determines the exact maximum with these restrictions. No upper bound on individual member sizes is assumed. The window argument alone does not cover arbitrary intersections.

## Why dependencies matter

Even with these restrictions and no common point, the incidence rows in the proof can be dependent. Write $`H(P)`$ for the row of a progression minus the two rows obtained by deleting just one end, plus the row obtained by deleting both ends. The surviving columns are exactly the features containing both ends of the progression. Then

```math
H(\{1,2,\ldots,9\})=H(\{1,3,5,7,9\}).
```

Both sides retain just the pair of endpoints and the triple with midpoint five. Use all eight rows of this relation and add the sets $`\{3,10\}`$ and $`\{7,10\}`$. These remove the common point while preserving all intersection conditions. This explains why a proof based only on independence of the rows would fail.

Run [the finite checks](check.py) with Python 3.10 or newer. The script verifies the example and checks the counting inequality on all nonempty subsets of a nineteen-point interval up to translation. The argument for arbitrary sets is in the proof.

## A limitation of the full signed form

The untruncated form used by [Bie](https://doi.org/10.5281/zenodo.24877040) for sizes 13 and 14 is $`g(S)=1-\lvert S\rvert+\sum_{j\ge2}\mu(j-1)a_j(S)`$, where $`a_j`$ counts increasing progressions of length $`j`$. It vanishes on every nonempty AP. Strict positivity on all nonprogressions does not extend to arbitrary size. For $`q\ge4`$ let $`S=[0,q]\setminus\{q-1\}`$. Then

```math
g(S)=-\sum_{j=1}^q\mu(j).
```

Indeed, compare the change on adding $`q`$ to $`[0,q-2]`$ with that on adding it to $`[0,q-1]`$. The latter change is zero. Exactly the progressions of step one ending at $`q`$ are lost from the increment, one for each length from two to $`q+1`$. This gives $`g(S)=0`$ for $`q=39`$ and $`g(S)=-1`$ for $`q=94`$. These examples concern a possible generalization, outside the sizes of Bie's theorem.

The mathematical argument and checks are by OpenAI Codex in Cinna Davis's project. The proof credits the earlier signed incidence and short-progression arguments where used. This is a self-checked research note with no independent review or Lean verification.
