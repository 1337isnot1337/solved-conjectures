# Sources and limitations of the fixed-step obstruction

[Proof](ANCHOR-RECURRENCE.md) · [Discovery issue](https://github.com/1337isnot1337/solved-conjectures/issues/926)

## Problem and comparison

[Davis, Entringer, Graham and Simmons, concluding remark 3 on p. 89](https://mathweb.ucsd.edu/~ronspubs/77_06_no_long_aps.pdf#page=9)
give three classes and ask about two. The [Erdős archive](https://www.erdosproblems.com/197)
also cites Erdős and Graham. The enumerations have order type $`\omega`$.
A linear order with infinitely many predecessors of some term need not work.

* [Geneson](https://arxiv.org/abs/2608.12604) treats the density of one
  class. [The density-one approximation](https://hexagonmath.org/pdf/2612.00104v1)
  has two principal classes and an exceptional third one. Natural density
  bounds do not determine whether gaps in each fixed progression are bounded.
* [Kasel](https://arxiv.org/abs/2609.02939) rules out the alternating
  dyadic partition. The [Lopez project](https://github.com/Alex-lop/erdos-195-197-paper),
  [further notes](https://github.com/parksumin1017/erdos197-notes)
  and the [earlier repository argument](intervals-and-displacement.md)
  study order constraints and additional families. Our result imposes
  no quantitative displacement or interval hypothesis.
* [Yi Yu's rotation and polynomial obstruction](https://doi.org/10.5281/zenodo.24732205)
  uses a finite set of anchors and compactness to construct a chain
  $`x\mapsto 2x-a`$ from a tail of polynomial return times. We use the linear
  rotation case, allowing omissions of upper Banach density zero. Our main
  additional steps pass from failed propagation of **sets** to a small
  sumset, force equality on a rotation factor and use this to find a
  positive-measure intersection in a common ergodic component.
* For background on the spectral theorem and the Kronecker factor see
  [these ergodic theory notes](https://arxiv.org/abs/2407.20180).
  The needed compact sumset theorem is the first part of
  [Björklund, Theorem 1.4](https://www.impan.pl/shop/publication/transaction/download/product/92076#page=2),
  crediting Kemperman and Kneser. The passage to positive overlaps is
  included in the proof.

On 11 December 2026 I checked the original scan, the archive, forum and
proof-claim page, the public catalogue, both repository branches, open and
closed issues and pull requests, the problem's external wiki and aiXiv records,
arXiv and citation metadata, DataCite, GitHub trackers and personal project
records, Lean and other registries from the
[venue checklist](../../docs/prior-art-venues.md). I searched by identifiers,
names, the two-set and monotone progression formulations, gaps, recurrence
and Banach density. [Formal reductions](https://github.com/lefttosolve2/open-math-agents/pull/76438)
and [a displacement calculation](https://github.com/the-omega-institute/trureturing/pull/14920)
did not answer the original question. Some checks were limited to titles or
paths. OpenAlex and one GitHub search were rate-limited. I found neither a
complete answer nor the fixed-step obstruction in this bounded screen.

## Why finite anchors alone leave a gap

Consider the intervals $`[2^k,2^{k+1})`$ alternating colours. With any fixed
finite set of positive anchors, every sufficiently large starting value permits
at most **one** consecutive same-colour move $`y\mapsto 2y-a`$.
Indeed take $`M\le y\lt 2M`$ with $`M`$ a power of two larger than four times
the largest anchor. Then $`2y-a`$ is in the same or the next interval.
For the colour to agree it must stay below $`2M`$, and it exceeds $`7M/4`$.
The next move lands strictly between $`2M`$ and $`4M`$ and changes colour.
Thus having no infinite chain of this kind is consistent with a partition
whose failure is known from Kasel's separate order argument.

## Checks

This is a written research argument. No computation is used in the proof.
I checked that the enumeration ranks decrease via a maximum over a whole
window, that the factor for doubled shifts may have index two, that the
positive-overlap form of the compact sumset estimate uses conull subsets,
and that saturation precedes the choice of ergodic component. In the final
step the rotation obstruction is used on the **indices** $`j`$ with
$`2j-p\in B`$. This avoids assuming divisibility of the rotation group.
No independent review or formal verification has been performed. The
unrestricted two-set problem remains open.
