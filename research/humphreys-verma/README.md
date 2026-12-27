# Humphreys–Verma lifting conjecture

The question at <https://github.com/1337isnot1337/solved-conjectures/issues/3038> is open. For a connected semisimple simply connected group over an algebraically closed field of positive characteristic, does every indecomposable projective module for the first Frobenius kernel lift to a rational module for the group?

The 27 December 2026 draft at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/rank-three-char-two.md> treats all such modules for $\mathrm{Spin}_7$ and $\mathrm{Sp}_6$ in characteristic two. It uses an isotropic embedding for the kernel of a very special isogeny. The internal review at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/REVIEW.md> found no blocking gap in this partial result.

For the optional tensor calculation, run `python3 research/humphreys-verma/check_tensor.py` from the repository root. The standard-library script checks the two linear identities on the primitive exterior square and tensor space, then tests the rank and every entry of the Gram matrix over the prime field. The representation-theoretic arguments are in the written proof.

The additional draft at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/short-kernel.md> reduces the characteristic-two case of $F_4$ to one projective cover for the short-root kernel. It gives two different quotients of the square of the 4096-dimensional Steinberg module. Each quotient removes a different family of summands. The remaining mixed pairing prevents an immediate combination. The independent review covered the separate quotients.

Run `python3 research/humphreys-verma/check_short.py` from the repository root with Python 3.10 or later and assertions enabled. This calculation is part of the argument. It constructs the 246-dimensional simple module from an exterior square, checks the idempotent of rank 4096, and computes the two restrictions to the socles and the same-type pairings.

## Sources and scope

- The December 23 ProofAtlas edition ranks the question 497. See <https://www.proofatlas.ai/open-problems/#problem-top500-omission-w050054-humphreys-verma-conjecture-on-lifting-projective-indecomposable-g-1-modules>.
- For the distinction between the 1973 announcement and the lifting conjecture, see §4.1 of <https://arxiv.org/pdf/2609.13483#page=6>. The conjecture asks for some rational lift. The prescribed tilting module fails for the projective cover of the trivial module in type $B_3$ in characteristic two, by Theorem 4.1.1 of <https://arxiv.org/pdf/2107.11615#page=13>.
- Parshall and Scott obtain lifts of direct sums of copies and graded versions in <https://arxiv.org/abs/1003.3897> and <https://arxiv.org/abs/1212.0021>. For the obstruction to a single lift, see <https://arxiv.org/abs/1506.06115>.
- For a simple group of Coxeter number $h$, Theorem 1.2.1 of <https://arxiv.org/abs/2209.04675> covers $p\ge 2h-4$. Donkin and Geranios finished rank two with a subquotient of a tilting module for $G_2$ in characteristic two, <https://arxiv.org/abs/2606.23954>.

The 27 December screen searched the two repository branches and the issue and pull request history by name, Frobenius kernel, projective indecomposables, tilting and arXiv identifiers. The papers above and their available forward citations, DataCite, Hexagon, Palomar, the Omega problem texts, Principia Math, Mathlib and the other proof registries checked yielded no proof for the two groups at this prime. The Open Math Agents statement <https://github.com/lefttosolve2/open-math-agents/blob/1f7396065144b85423a68e19d70aba3a2991d3a5/statements/arxiv-2609.13483.lean> concerns the Levi coefficient identity in §5.2. The original publisher copy, some citation records and Conjectures.io were unavailable. The screened records do not establish priority.
