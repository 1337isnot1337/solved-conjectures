# Zero-or-two exponent audit

[Proof](PROOF.md) • [Finite checks](check.py) •
[Continuation of the original campaign](https://github.com/1337isnot1337/solved-conjectures/issues/1421#issuecomment-7640884201)

## Statement and scope

[Frankl and Füredi, Discrete Mathematics 50 (1984), Problem 1, p. 328](https://users.renyi.hu/~furedi/PUBS3/furedi_028_frankl_exact-3-graphs.pdf#page=6)
ask for the maximum number of edges in an $`n`$-vertex $`r`$-graph
in which any $`r+1`$ points span zero or two edges.
[Jain, Luo and Mubayi, v1, pp. 1–3 and 11](https://arxiv.org/pdf/2606.20367v1)
give a polynomial lower bound of order $`r^{-3}`$ on density for this
case and study allowed lists of counts. Their concluding question
includes the threshold $`r^{-2}`$. The
[earlier work in this folder](https://github.com/1337isnot1337/solved-conjectures/blob/3a9eefe475b7ef1fe0d406e536573eb0b4b08b58/research/frankl-furedi-zero-two/PROOF.md)
already attains that threshold. The new contribution closes the
polynomial gap to the upper bound for all fixed lists containing
$`0,2`$. The ratio of the upper and lower bounds can still grow.
This is partial progress on the 1984 problem.

The [ordered bit tests](https://github.com/1337isnot1337/solved-conjectures/blob/61d6947a706e12c0829bd9e10c1a943fb8cfe079/research/pyz-odd-cycle-augmentations/PROOF.md)
were used for bipartite links. Containment in the family passing
the tests suffices there. Here every successful deletion must have a
partner. Retaining just the least passing table could remove that
partner. The proof uses fixed tables and counts **all** the deletions
passing them. One test per position, shared across all participating
bins, costs a factor exponential only in the maximum occupancy.
Balancing that cost against the number of field labels determines
the square root in the exponent.

## Mathematical self-review, 12 December 2026 UTC

- The two endpoints of the string in the lemma are artificial zeros.
  For an interior deletion it is the XOR of adjacent gap values
  that bridges the missing vertex. It can vanish even if both old
  comparisons pass. Counting changes handles this cancellation.
- The parity bit concerns total excess. In a parent it separates
  deleting a singleton from deleting in a larger bin, regardless of
  cap failures or label zero. Equality of the witness and deletion
  labels is possible in the second case, where the bin shrinks to a
  singleton. No division by a label occurs.
- The table indices disregard the singletons. After the nonsingleton
  bin is determined, the same outside summands define a function
  on **every** vertex in that bin. Conditioning on all other bins
  affects neither this identity nor the order used in it. The
  deletion argument requires no random independence.
- For the mean, distinct witnesses correspond to distinct first
  coordinates. Only the $`K-1`$ tables of the **one given set** need
  independent parity. The prefactor in (4) includes the additional
  fair excess bit. The cap union bound is evaluated with the prime
  on the upper side of the threshold before any use of asymptotic
  equivalence. A relative error raised to the growing power $`T`$
  would need separate justification.
- The finite upper bound counts ordered pairs and is valid for all
  the lists in the statement. Take $`n\to\infty`$ first for each
  $`r`$. An upper bound of order $`1/r`$ would fail for $`n=r`$.

On homelab run `python3 check.py`. The check covers all 349,525
normalized gap arrays for $`1\le t\le10`$. Independently complementing a
row changes no comparison. Only its three displayed positions can
be compared under deletion. The program also enumerates all 22,670
parent multiplicity profiles for $`p=3,5,7`$ and $`2\le r\le9`$.
It groups the facets by every passing combination of the parity and
two field parameters. It finds 28,670 singleton pairs and 102,504
nonsingleton groups. For the latter it regroups the actual table
indices symbolically by the vertex chosen from the deletion bin.
There are 88 exact rational mean comparisons for $`p=3,5`$, all the
same $`r`$ and all $`1\le T\le r`$. All passed. These checks are
supplementary. There is no independent mathematical review, external
refereeing or Lean verification of this supplement.

## Bounded priority check

The 12 December screen revisited the [earlier audit](../REVIEW.md)
using both permanent branches, open and closed issues and pull
requests, and recent coordination. The target instances were the
original campaign and [its existing publication PR](https://github.com/1337isnot1337/solved-conjectures/pull/1468).
The [augmented pentagon](https://github.com/1337isnot1337/solved-conjectures/issues/1356)
and the at-most-two problem permit a parent with just one edge.
Bounds allowing a growing number of facets also have different
quantifiers.

Search terms included zero or two, the authors, the paper identifier
2606.20367, even systems, upper shadows, cocycles, Turán density,
and counts on $`r+1`$ vertices. Checks included the original articles,
author publication lists, switching and at-most-two papers, recent
arXiv results, Semantic Scholar (129 citing records returned for
the older paper and zero for the new one), OpenCitations, DataCite
including Valency, Hexagon, Palomar, the Omega and Principia records,
public GitHub and formal libraries, indexed social posts, OpenAI
manuscripts and the listed problem and AI-result catalogues. Some
abstracts were unavailable. Some OpenAlex requests were throttled,
and the automated general web and forum queries had partial coverage.
GitHub searches affected by rate limits were retried. No earlier
resolution of this exponent for the exact count rule surfaced.
This screen cannot establish absolute priority.
