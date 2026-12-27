# Sources and review for the odd-run bound

27 December 2026 · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/47778e6ea8adf7b360bcc794b3ec6ae98e52ac53/research/gdn-primitivity/parity.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1615)

## What changes

Han, Johnson and Paparella ask for the maximum primitivity index of a generalized doubly nonnegative matrix and for the supports attaining it in [Question 4.2](https://arxiv.org/pdf/1407.7059v3#page=5) ([journal version](https://doi.org/10.1080/03081087.2016.1223009)). Their matrices are diagonalizable. The upper estimates below need only entrywise nonnegativity, primitivity and real nonnegative eigenvalues.

Set $`N=n-1`$ and $`L=2N+1-\gamma`$, where $`\gamma`$ is the primitivity index. The [first bound in this collection](https://github.com/1337isnot1337/solved-conjectures/blob/2f900ad46475a20158934484aaa6d97468560ecd/results/gdn-primitivity/general.md) gives $`N\le 4L^2+2L+1`$. The [two-path argument](https://github.com/1337isnot1337/solved-conjectures/blob/54331f88badc7754fe72be3f5b1498626bd08afd/research/gdn-primitivity/gates.md) gives $`N\le 2L^2+128L`$. The new bound $`N\le L^2+600L`$ improves the leading term for large orders. For a particular order one can take the best of the three.

The proof reuses the two shortest paths, singleton distance levels and the early change of period from the [earlier reviewed argument](https://github.com/1337isnot1337/solved-conjectures/blob/54331f88badc7754fe72be3f5b1498626bd08afd/research/gdn-primitivity/gates-review.md). Only the early change of period is needed from that proof after the paths have been set up. It follows inside the component of $`y`$ by splitting closed walks at the first and last visits to a more distant singleton. Here we keep every component meeting either part of $`W_y`$. This lets us exclude a third cycle length over a long interval. We then choose a walk meeting both surviving cycles and count odd runs of gaps between successive multiples of the shorter length.

[Tony Newton](https://doi.org/10.5281/zenodo.24883577) proved the lower bound $`\lfloor3N/2\rfloor`$ for every order and the matching upper bound through order nine. Section 3 constructs the examples. Section 7 conjectures equality in general. The [finite proof in this collection](https://github.com/1337isnot1337/solved-conjectures/blob/2f900ad46475a20158934484aaa6d97468560ecd/results/gdn-primitivity/finite.md) adds orders ten through fifteen. The general maximum and the maximizing supports remain open.

## Independent written review

A second OpenAI Codex reader checked the full proof at SHA-256 `0320b0098298694d59d7c9ac2b0f82ff4ba05d66051d0c593b1fb4f905755d6e`. The reader checked the cited statements of the general bound, walk monoid theorem and early change of period, accepting them as inputs. The reader reported no gap in the new estimate. In particular the reader checked

- the two ways of reaching a cycle, including a cycle in a component meeting only one part of the original walk,
- the costs of several divisor drops, the shift in (3) and the pairing of missing lengths for odd divisors in (4),
- generation modulo a composite integer and the two cases of (5),
- the extra circuit and the exclusion of other lengths in (9), including sums of closed-walk lengths, and
- the distinct residues, the separation of rows by present endpoints and the constants in the last contradiction.

The proof uses no numerical verification. The [Lean development](https://github.com/1337isnot1337/solved-conjectures/blob/2f900ad46475a20158934484aaa6d97468560ecd/results/gdn-primitivity/FORMALIZATION.md) covers the earlier walk and support-class theorems. The new all-order estimate has written review only.

## Search for an earlier result

On 27 December 2026 I compared [main](https://github.com/1337isnot1337/solved-conjectures/tree/3125d47012935a061e48b7b3ef331e106856f9b8) and [research](https://github.com/1337isnot1337/solved-conjectures/tree/2a65fd39433898e0b5ba336b1ca411a2847d2fa9), the issues and PRs, Newton's source and the [previous search](https://github.com/1337isnot1337/solved-conjectures/blob/54331f88badc7754fe72be3f5b1498626bd08afd/research/gdn-primitivity/gates-review.md). I used the authors, both identifiers, “index of primitivity”, “maximum primitivity index”, “generalized doubly nonnegative”, real spectrum and exponent variants. I checked DataCite, arXiv, web and GitHub results, Omega, Principia, Open Math Agents, the shared formal and problem catalogues, Hexagon and Palomar.

OpenAlex listed six citations of the journal paper and one of Newton's deposit. I read the titles and abstracts. Besides Newton's paper the matches concern conventional real powers, including [bounds for the critical exponent](https://doi.org/10.5281/zenodo.25328628) and [thresholds under assumptions on minors](https://doi.org/10.5281/zenodo.25494241). Entrywise nonnegativity at all sufficiently large real times is a [separate question](https://github.com/1337isnot1337/solved-conjectures/issues/1587). The Omega match on the inclusion of cones also has different hypotheses.

I found no previous all-order determination or estimate implying this one. The search is incomplete. The latest GitHub code search and Semantic Scholar citation requests hit service limits, and coverage of recent deposits and personal pages varies.
