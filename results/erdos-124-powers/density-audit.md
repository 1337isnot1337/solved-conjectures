# Sources and checks for the uniform density theorem

**Target.** [Burr, Erdős, Graham and Li (1996), page 133](https://matwbn.icm.edu.pl/ksiazki/aa/aa77/aa7722.pdf#page=1)
form a sequence of pure powers with fixed positive lower exponent. We
consider finite sets of bases, as in [Erdős Problem 124](https://www.erdosproblems.com/124).
The [forum](https://www.erdosproblems.com/forum/thread/124) clarifies the
denominators in the reciprocal sum. We keep separate labels in case of
coincident powers, following the sequence convention. See also
[Bergelson and Simmons, footnote 6](https://people.math.osu.edu/bergelson.1/BS_CompleteSets.pdf).
The [theorem](density-one.md) answers the density question at the
sharp threshold. Failure of gcd one leaves an omitted residue class.
Below the threshold the original paper credits Pomerance with an
upper density strictly below one. At the threshold the result here
permits infinitely many isolated omissions.

## Prior work and scope

This proof builds on two earlier results of the repository,
the [full-prefix density limit](https://github.com/1337isnot1337/solved-conjectures/commit/65bc9f936245bc3b3ac916b211db8c8aed1cf657)
and [summability of overlap disagreements](https://github.com/1337isnot1337/solved-conjectures/commit/246c16dbdc3ac6db4f278baffff04a91c7fc4a61).
The previous [strict-surplus argument](https://github.com/1337isnot1337/solved-conjectures/blob/24a1eb3af959ba6559ead458c080095b9977899c/research/erdos-124/strict-mass-density-one.md)
reserves powers with bounded exponent gaps for convolution. At equality
there are arbitrarily long intervals of exponents where such deletions
break the bounded-gap argument. We use [agreement between copies](translations.md)
instead. The final rational separation is the same arithmetic idea
as in the strict-surplus argument.

The [search record of 12 December 2026](https://github.com/1337isnot1337/solved-conjectures/issues/1427#issuecomment-7649656018)
records the primary papers, database checks, formal and informal
repositories, and coverage limitations. We repeated searches for
density one, almost all integers, and positive exponent cutoffs.
No previous proof of uniform density one in the full finite critical
case was found. This is a bounded prior-art check.
[Fan, version 7, Theorem 1.6](https://arxiv.org/html/2607.14071v7)
proves cofiniteness with two separate parts of reciprocal mass at
least one, an additional coprime part and a restriction on common
powers. Results with exponent zero and [Melfi's infinite families](https://arxiv.org/abs/math/0404555)
have different quantifiers. Bounds on gaps alone and cancellation at
each individual nonzero frequency do not imply the theorem.

**A subcritical pair.** [Hasler and Melfi, pp. 141–142](https://doi.org/10.2140/cnt.2024.13.141) give $`P_{\{3,4\}}(x)\gg x^{0.97777}`$ for sums of distinct positive powers of three and four. See the [paper, Section 3](https://libra.unine.ch/server/api/core/bitstreams/66082c0f-9f01-4e86-a176-1bebb27e3a83/content#page=2). Those two bases have reciprocal sum $`1/2+1/3=5/6`$, outside the density-one hypothesis here. Adjoining base seven raises the sum to one.

## Proof checks

* The density lemma applies to entire prefix intervals, including
  their padded ends. Ordered ties can only enlarge the previous length.
  The disagreement series is used with the same padding at every step.
* At a short overlap the exceptional pairs use two different parent
  translations. In the far case the comparison at a later power uses
  two injective paths to a single position. Reducing along the period
  costs a bounded number of copies of its **total** discrepancy, even
  when the quotient of the two scales diverges.
* For the nearby case the selected coin has a strictly earlier neighbor.
  We never require that first neighbor to be an approximate period.
  The surplus at any later multiple of that neighbor pays for the
  selected period directly.
* The constant in the long-overlap argument is paid once per string.
  The separation of distinct short steps bounds the sum of the
  resulting coefficients **at each error index**. Multiplying a
  summable sequence by an unbounded logarithm without the disjoint
  windows and subsequence argument would be unjustified.
* Each convolution factor is compared on a prefix much longer than
  its support. The comparison between consecutive levels retains the
  descending probability vector. This avoids assuming uniform mass
  pushes to uniform mass. The Fourier identity is used only on the
  final level, where the input really is uniform.

As a [finite check of the index arithmetic](check_paths.py), we replayed
the two paths in Sections 2 and 3 of the translation proof. For
$1\le t\le17$, $t<x\le129$, $x\le L<x+t$ and
$`0\le\Delta\le\min(6t,L-t)`$ with $`t\mid x+\Delta`$, the 82,528
parameter choices gave 481,738 crossing pairs. Each path stayed
inside the word, had the specified endpoints and reused no edge
within either descending portion across the pairs of one instance.
For $2\le t\le32$, $2\le m\le7$, $`x=m(t+e)>t`$ with integral $e$
and $`m|e|\lt t`$, we also checked the path taking one step $t$, then
$m$ steps $e$, then $m-2$ steps $t$. For integral $L$ from
$`\max(x+\lceil t/2\rceil,2t)`$ through $x+t-1$, 16,794 choices gave
107,918 crossing pairs with valid paths. These tests check only
the path arithmetic. The proof uses no computational inference.

Author checks only. No independent mathematical review or external
refereeing is claimed. A later [partial Lean formalization](FORMALIZATION.md) proves the prefix lemma and the densities.

## The two-part conclusion

[The asymptotic for two parts](two-parts.md) keeps each part's
density separate. Only the union of their selected rays enters rational
separation. Neither part is assumed to have density one. In particular
it would be incorrect to apply the coprime density theorem to both
parts. The proof takes the limit in the target integer first, which
removes the error from truncating either convolution. The independent
bases used in the logarithm bound can differ between the two parts.

We checked the partition hypothesis against Section 7 of Fan's version
7 and the [earlier three-part claim record](https://erdosproblems.ai/wiki/problems/diophantine_problems/E0124/claims/2026_09_09_fan).
The latter refers to earlier theorem numbering. Searches for subsequent
improvements, two syndetic subset-sum sets and two-part mixed powers
found no general two-part count. A partition that already meets Fan's
hypotheses has known cofiniteness. We make no separate claim of priority
for the existence of representations in that case.
