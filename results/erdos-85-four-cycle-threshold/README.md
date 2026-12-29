# Erdős’s four-cycle threshold conjecture

**Lean status:** partial. For powers of two at least 1024 the proof gives the deletion lower bound in the standard affine-polarity model. The broader rigidity and change-of-order statements remain separate. [Proofs and attribution](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/mission-statements-20261226.md#four-cycle-threshold).

**Related earlier work (note added 29 November 2026).** Walters and collaborators' Erdős 85 Lean development, [release `erdos85-paper-v1`](https://github.com/rjwalters/lean-genius/blob/erdos85-paper-v1/proofs/Proofs/Erdos85BinarySquareRegularParity.lean) of 12 October 2026, already proves without `sorry` that in a regular candidate every component of the leave, their second-order defect graph, has order divisible by $`q`$ and contains exactly $`|C|/q`$ neighbors of every vertex. Cite that work for these component-balance identities. The affine-polarity deletion bound is not in it.

**Threshold at smaller orders.** Let $`f(n)`$ be the least minimum degree forcing a four-cycle in every simple graph of order $`n`$. [Yi Yu, Theorem 1](https://zenodo.org/records/24702057/files/ext_erdosproblems_85_erdos_85_sc_ext1.pdf#page=1) gives $`f(n)=q`$ from $`q^2-q`$ through $`q^2-q+2`$ for $`q=2^k`$ with $`k\ge2`$. For even $`k`$ the interval extends down to $`q^2-q-\sqrt q`$. The classification here starts at $`q^2-1`$ and imposes a bound on the changes to the given construction.

[Yu’s two-subplane construction, Theorem 1](https://zenodo.org/records/24738808/files/ext_erdosproblems_85_erdos_85_sc_ext2.pdf#page=1) gives two more orders. Put $`s=2^j`$ with $`j\ge1`$, $`q=s^2`$ and $`b=q^2-q`$. Then $`f(b-2s+2)=q`$, and for $`s\ge4`$ also $`f(b-2s)=q`$.

One vertex further, [Yu’s Theorem 1 for Erdős 552](https://zenodo.org/records/24764746/files/ext_erdosproblems_552_i_sc_ext2.pdf#page=2) gives $`f(d^2-d+3)\le d`$ for every integer $`d\ge14`$. Indeed, with $`n=(d-1)^2+2`$ and $`N=n+d`$, Yu proves $`R(C_4,K_{1,n})\le N`$. Color the edges of the given graph red and its nonedges blue. Minimum red degree at least $`d`$ leaves blue degree at most $`n-1`$, so the four-cycle must be red.

## New partial results on changes of order

For a power of two $`q\ge16`$, start with the nonzero vectors in the plane over the field of order $q$, joining pairs of determinant one. Let $`c=1/8000000`$. Consider any simple four-cycle-free graph of minimum degree at least $q$ on $`q^2-1+t`$ vertices with $`0\le t\le cq`$. Suppose it omits at most $`cq^2/2`$ old edges under some embedding of the old vertex set.

The [classification](EXTENSIONS.md) says $t$ is even. Up to relabelling, pair off $t$ distinct directions, delete the perfect matching between each paired set of directions and add two adjacent vertices per pair, each joined to its entire direction. This gives all the possibilities. In particular, every witness at $`q^2`$ must omit more than $`cq^2/2`$ old edges under every embedding. This leaves graphs far from the construction open.

The [general rigidity theorem](RIGIDITY.md) also gives quadratic bounds for the affine and Baer models. [Sources and author checks](RIGIDITY-AUDIT.md) · [Finite checker](check_extensions.py). Run `python3 results/erdos-85-four-cycle-threshold/check_extensions.py` from the repository root. The new arguments have no independent review or formal verification.

## Earlier partial results

For an even integer $`q`$, each leave component of a $`q`$-regular four-cycle-free graph on $`q^2`$ vertices has at least $`2q`$ vertices. For powers of two $`q\ge1024`$, any such graph requires more than $`q^{3/2}/100`$ edge deletions from the standard affine polarity graph. The same distance bound applies to the stated affine truncations in even-order planes. The eventual monotonicity of the Erdős threshold and the existence of such regular graphs at infinitely many powers of two remain open. [Original question](https://www.erdosproblems.com/85)

[Polarity deletion bound](PROOF.md) · [Leave-component theorem](LEAVE.md) · [Independent review](AUDIT.md) · [Path-count verifier](check_affine_paths.py) · [Research issue #835](https://github.com/1337isnot1337/solved-conjectures/issues/835)

If you use this result, please credit the problem authors and Cinna Davis’s proof, and cite [the project](https://itsdavis.com/) and [the specific proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-85-four-cycle-threshold/PROOF.md).

## External Lean proof of the mission goal

[Every regular four-cycle-free graph requires superlinear deletion distance](../../integrations/prove2me/missions/erdos-85-four-cycle-threshold/goal.lean) · [Lean proof](../../integrations/mission-proofs/affine_deletion_barrier.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. Whether any graph satisfying its hypotheses exists is open, so the statement may be vacuous. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).

## Prove2Me submissions

- [Every regular four-cycle-free graph requires superlinear deletion distance](../../integrations/prove2me/missions/erdos-85-four-cycle-threshold/goal.lean) · [@vincentmele](https://prove2.me/submissions/98f7f8d8-d4e2-4b3f-b241-737c21438739) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/erdos-85-four-cycle-threshold.lean)

  For any field F of order q = 2^k ≥ 1024, every q-regular four-cycle-free graph on F² omits more than q^(3/2)/100 edges of the affine polarity graph, leaving existence in Erdős Problem 85 open. Jaaaayden used Claude Opus 5.6 in an automated harness to formalize the affine deletion bound from Cinna Davis’s project. @vincentmele ported that proof to Prove2Me. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/f45f1798363a3cce6d38e6bf541cadf6a6bc16fb/integrations/mission-proofs/affine_deletion_barrier.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
