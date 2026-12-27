# Humphreys–Verma lifting conjecture

The question at <https://github.com/1337isnot1337/solved-conjectures/issues/3038> is open. For a connected semisimple simply connected group over an algebraically closed field of positive characteristic, does every indecomposable projective module for the first Frobenius kernel lift to a rational module for the group?

The 27 December 2026 draft at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/rank-three-char-two.md> treats all such modules for $\mathrm{Spin}_7$ and $\mathrm{Sp}_6$ in characteristic two. It uses an isotropic embedding for the kernel of a very special isogeny. The internal review at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/REVIEW.md> found no blocking gap in this partial result.

For the optional tensor calculation, run `python3 research/humphreys-verma/check_tensor.py` from the repository root. The standard-library script checks the two linear identities on the primitive exterior square and tensor space, then tests the rank and every entry of the Gram matrix over the prime field. The representation-theoretic arguments are in the written proof.

The first step at type $F_4$ at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/short-kernel.md> reduces the characteristic-two case of $F_4$ to one projective cover for the short-root kernel. It gives two different quotients of the square of the 4096-dimensional Steinberg module. Each quotient removes a different family of summands. The remaining mixed pairing prevents an immediate combination. The independent review covered the separate quotients.

Run `python3 research/humphreys-verma/check_short.py` from the repository root with Python 3.10 or later and assertions enabled. This calculation is part of the argument. It constructs the 246-dimensional simple module from an exterior square, checks the idempotent of rank 4096, and computes the two restrictions to the socles and the same-type pairings.

The draft at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/vector-sector.md> constructs three covers in the vector central character for type $D_4$ in characteristic two. Together with triality and the preceding results this first gives twelve of the sixteen covers in each of types $B_4,C_4,D_4$. The proof uses primitive exterior powers of the eight-dimensional vector space. The script at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/check_vector.py> checks the multiplicities, both alternating identities, both bracket contractions and the endpoint ranks. Run it with Python 3.10 or later and assertions enabled.

## Completing type F₄ and transferring the trivial cover

The proof at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/contraction.md> gives a rational lift of the last short-kernel projective. This proves the lifting assertion for all sixteen covers in type $F_4$ at $p=2$. It replaces the proposed single isotropic map by two distinct maps with mutually orthogonal images. To verify the four parameters and all the required pairings, run `python3 research/humphreys-verma/check_contraction.py` from the repository root with Python 3.10 or later and assertions enabled. It imports the short-kernel script. Both checks use only the standard library.

The transfer at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/rank-four.md> uses the action on the 26-dimensional short ideal to lift the trivial cover in a second special kernel. At this stage the counts are thirteen of sixteen in $D_4$ and fourteen of sixteen in each of $B_4$ and $C_4$. The remaining covers correspond to the vector representation and its triality mates.

The reviewed results have written proofs, with exact calculations in the exceptional and vector cases. They have no Lean proof.

## Sources and scope

- The December 23 ProofAtlas edition ranks the question 497. See <https://www.proofatlas.ai/open-problems/#problem-top500-omission-w050054-humphreys-verma-conjecture-on-lifting-projective-indecomposable-g-1-modules>.
- For the distinction between the 1973 announcement and the lifting conjecture, see §4.1 of <https://arxiv.org/pdf/2609.13483#page=6>. The conjecture asks for some rational lift. The prescribed tilting module fails for the projective cover of the trivial module in type $B_3$ in characteristic two, by Theorem 4.1.1 of <https://arxiv.org/pdf/2107.11615#page=13>.
- Parshall and Scott obtain lifts of direct sums of copies and graded versions in <https://arxiv.org/abs/1003.3897> and <https://arxiv.org/abs/1212.0021>. For the obstruction to a single lift, see <https://arxiv.org/abs/1506.06115>.
- For a simple group of Coxeter number $h$, Theorem 1.2.1 of <https://arxiv.org/abs/2209.04675> covers $p\ge 2h-4$. Donkin and Geranios finished rank two with a subquotient of a tilting module for $G_2$ in characteristic two, <https://arxiv.org/abs/2606.23954>.

The 27 December screen searched the two repository branches and the issue and pull request history by name, Frobenius kernel, projective indecomposables, tilting and arXiv identifiers. The papers above and their available forward citations, DataCite, Hexagon, Palomar, the Omega problem texts, Principia Math, Mathlib and the other proof registries checked yielded no resolution for these cases at this prime. The Open Math Agents statement <https://github.com/lefttosolve2/open-math-agents/blob/1f7396065144b85423a68e19d70aba3a2991d3a5/statements/arxiv-2609.13483.lean> concerns the Levi coefficient identity in §5.2. The original publisher copy, some citation records and Conjectures.io were unavailable. The screened records do not establish priority.

## The final vector cover

The proof at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/stable-vector.md> uses four additional projective summands to construct two mutually orthogonal injections. Its quotient supplies the missing vector cover. Run `python3 research/humphreys-verma/check_stable.py` with Python 3.10 or later and assertions enabled. It imports the three other scripts for types $D_4$ and $F_4$.

Together the six constructions apply in types $B_3,C_3,B_4,C_4,D_4,F_4$. Using the results in type $A$ through $A_4$ from <https://arxiv.org/pdf/2609.13483#page=8> and the rank-two results in <https://arxiv.org/pdf/2606.23954#page=14>, the conclusion holds for every Frobenius kernel in characteristic two when every simple factor has rank at most four. This is a partial result on the general conjecture.

## Two consequences for tilting modules

For $\mathrm{Sp}_6$ at this prime, the argument at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/sp6-tilting.md> gives the prescribed tilting lifts at every height. It uses the small weights in a Frobenius contraction to split off two projectives over the rational group.

For $\mathrm{Spin}_9$ the comparison at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/et.md> gives an example at each height where all first extension groups in the individual-weight criterion of Bendel, Nakano, Pillen and Sobaje vanish but the tilting module splits on the kernel. The [source and review notes](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/application-review.md) identify the earlier results used in these deductions.

## How many kernel heights have to be checked for the extension condition

A [separate argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/et-iterate.md) bounds the weights of first extension spaces at all primes. For a simple group of Coxeter number $h\le 2p+3$ the group-wide tilting condition on these extensions holds at every height if and only if it holds at height one. In general the argument gives a finite height at which the condition stabilizes. The [review](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/et-iterate-review.md) gives the scope and sources. This observation does not prove that the condition is equivalent to the Tilting Module Conjecture.

## Spin₇ in characteristic three

The [odd-characteristic argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/odd-forms.md) restricts the obstructions to skew-adjoint endomorphisms. The [calculation for Spin₇](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/b3-lifting.md) gives lifts of all 26 nontrivial first-kernel covers at three. For the trivial cover this method alone leaves a possible coefficient $L(4\omega_3)$. The [review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/b3-review.md) give details of the independent reading and the [calculation](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/check_b3.py).

The [vector tensor product](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/b3-translation.md) supplies the trivial cover as well. Thus all 27 restricted labels lift and the theorem follows for every kernel of Spin₇ in characteristic three. The [second calculation](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/check_translation.py) checks two socle multiplicities and the composition factors needed for the split. See the [review](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/translation-review.md) for its scope.
