# Review of the finite lower bound

11 December 2026 · [Proof](lower.md) · [Issue 1349](https://github.com/1337isnot1337/solved-conjectures/issues/1349)

## Statement and attribution

Write $`f(N)`$ for the greatest length of a strictly increasing sequence in $`\{1,\ldots,N\}`$ with pairwise distinct consecutive sums. [Erdős and Graham, 1980, pp. 58–59](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=54) credit Erdős and Harzheim and ask how fast this length grows. The specific density question $`f(N)=o(N)`$ is [Erdős 357](https://www.erdosproblems.com/357).

[Chandler Snively, *Bounds for increasing sequences with distinct consecutive sums*, Section 8, “Greedy sequences”](https://github.com/dreadpiratechan/erdos-357/blob/58025bf3b27889103eb32ce4f39c8bf6610a5c76/manuscript/main.tex#L881-L886), explicitly leaves boundedness of $`f(N)/\sqrt N`$ open. The question concerns the maximum over **all** increasing sequences, although its motivation there is a reverse greedy experiment. The [proof](lower.md) gives $`f(N)\ge c\sqrt{N\log N}`$ for every sufficiently large $`N`$. This answers that boundedness question negatively. Neither the density question nor a rate for a particular greedy algorithm follows.

The new argument combines a random perturbation of convex integer centers, a local count of near collisions and an application of a matching theorem. The matching result is due to [Michelle Delcourt and Luke Postle, Theorem 1.16](https://arxiv.org/pdf/2204.08981v4#page=7), also [published in JLMS](https://doi.org/10.1112/jlms.70660). The argument does not rely on the correctness of numerical records or any other group's new estimates for this problem.

## Search for an earlier answer

The [Erdős discussion](https://www.erdosproblems.com/forum/thread/357), [Pickhardt and Paratelligent](https://paratelligent.com/research/papers/new-bounds-for-sequences-with-distinct-consecutive-sums-in-erds-1hwQTOM4), and [Snively's paper](https://github.com/dreadpiratechan/erdos-357/tree/58025bf3b27889103eb32ce4f39c8bf6610a5c76) give context for the square-root scale. Snively's skip construction attains $`(15/\sqrt{21})\sqrt N-O(1)`$. The [upper coefficient 35/72](https://github.com/grigiq/erdos-357-upper-bound) and Yi Yu’s results for [fixed periods](https://zenodo.org/records/24765759/files/ext_erdosproblems_357_bigtheta_version_sc_ext2.pdf#page=2) or [one deletion](https://zenodo.org/records/24765734/files/ext_erdosproblems_357_bigo_version_sc_ext1.pdf#page=2) do not decide boundedness. [Hegyvári, Pach and Tang, November 2026, Sections 2–3](https://arxiv.org/abs/2611.30462v1) discuss convex Sidon sequences, including an earlier result of Ruzsa on almost polynomial growth. The bounds there do not yield this many increasing gaps of size at most $`N`$.

The [research search record](https://github.com/1337isnot1337/solved-conjectures/blob/d597664fb1ca97869da1522c2628266781afbea6/research/erdos-357-distinct-consecutive-sums/sources.md) lists the venues and access limits. Further searches included Snively's name, distinct consecutive sums beyond the square-root bound, increasing gaps, convex Golomb rulers, convex Sidon sets and the equivalent block-sum formulation. I found no earlier result with an unbounded ratio. Searches have incomplete coverage, particularly for rapidly changing unpublished work.

The duplicate check at main `c68431b52` and research `b702ff9e5` included the authors, problem number, object and source identifiers. The polynomial Sidon campaign asks for a fixed integer polynomial. The linear arboricity campaign uses a different theorem from Delcourt and Postle. [Issue 1123](https://github.com/1337isnot1337/solved-conjectures/issues/1123) permits repetitions between two nonsingleton sums. I found no competing claim in the issue and pull request inventory or the subsequent updates to 20:20 UTC.

## Proof audit

This is the author's self-check under the [owner's temporary review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264). There has been no independent mathematical review, refereeing or Lean verification.

1. **Ordering and cancellation.** Two distinct positive intervals with equal sums cannot properly contain each other. After removing their intersection they give ordered disjoint intervals. Their two inner endpoints can coincide. Both the four-index and the repeated-middle cases are present. A wholly old sum is smaller than even one new gap. After translating the final old mark to zero, every relevant equality therefore uses at most one old endpoint.
2. **Convexity.** The bump and its first derivative vanish at the edge of its support, so there are no derivative jumps when bounding unit second differences. At most two active bumps can change the base curvature 40, each by at most 8. Flooring has error less than 2 in a second difference. A fixed positive length sum thus increases by at least 20 per step, exceeding the width 4 of a near-equality test.
3. **Neighborhood count.** In the local count, a nonexceptional solution is recovered from the smaller second coordinate and both forward step lengths. Positivity of the step in the last coordinate ensures strict monotonicity. For a fixed anchor the number of long hits entirely in the blocked neighborhoods, divided by $`m`$, is $`O((\log m)^3 m^{-1/6})`$, which vanishes. For two anchors the allowance must include $`O(\sqrt m\log m)`$.
4. **Conditional probability.** The candidate lists are deterministic. A fresh variable has weight at least $`9P^2/16`$ and cannot occur at a position with opposite sign. Earlier hit indicators do not depend on it. Integrating in reverse order gives the product bound even if a variable is used in many later hits. Union bounding over the anchors costs $`O(m^2)`$, absorbed by $`2^{-\lceil10\log m\rceil}`$.
5. **Matching.** I checked Definitions 1.6, 1.10, 1.14 and 1.15 and Theorem 1.16 in version 4. The private leaves make the graph bipartite in their sense. Every forbidden edge set is a matching of size at least two. The repeated middle contributes just one vertex to such a set. The largest pair bound for size four is $`O(\sqrt m\log m\cdot L)=o(D^{7/4})`$. The pair bound for size three and the triple bound for size four are $`O(1+|S|)=o(D^{3/4})`$ for a fixed old prefix. The extra graph and common-degree hypotheses count size **two** configurations only. The star centers have no upper-degree restriction. Theorem 1.16 needs no girth condition.
6. **Quantifiers.** Choose the constant multiplying $`m/\log m`$ before prescribing the prefix. The threshold on $`m`$ can depend on its size and span. The final bound has an absolute leading constant. Iterating gives the bound at infinitely many endpoints, with no bound of this quality asserted between them.

## Finite check

Run `python3 -I -B check_lower.py` in the result directory. The script evaluates the bumps with integer arithmetic on a rational mesh and enumerates the forbidden partial assignments. For every offset tried, it compares the configuration prediction with direct enumeration of *all* positive differences of the actual marks. The seed has old terms 1 and 2. Twenty samples are supplemented by a deterministic example where $`2z_{35}=z_0+z_{65}`$.

| Old endpoint | Repeated middle | Forbidden assignments encountered in enumeration |
| --- | --- | ---: |
| No | No | 18,977 |
| No | Yes | 90 |
| Yes | No | 364 |
| Yes | Yes | 7 |

The test rejected 69 offsets. A separate sample with 640 new positions had maxima 19, 3 and 1 for the numbers of four-distinct-index hits through one, two and three prescribed positions. These examples test the equation reduction and degree bookkeeping. The probability estimates and matching existence are proved in writing.
