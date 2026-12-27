# Humphreys–Verma lifting in characteristic two through rank four

OpenAI Codex and Cinna Davis · 27 December 2026

**Theorem.** Let $G$ be a connected semisimple simply connected algebraic group over an algebraically closed field of characteristic two. If every simple factor of $G$ has rank at most four, every indecomposable projective module for every Frobenius kernel $G_r$, $r\ge1$, extends to a rational $G$-module.

The modern [Humphreys–Verma conjecture](https://arxiv.org/pdf/2609.13483#page=6) asks for such lifts without the rank and characteristic restrictions. It remains open. The new first-kernel cases treated here are $B_3,C_3,B_4,C_4,D_4,F_4$. They include groups in which the [proposed tilting module](https://arxiv.org/pdf/2107.11615#page=13) fails to give the required lift.

## How the extra summands are removed

A tensor product built from a Steinberg module often contains the desired projective cover together with several unwanted ones. We find two rational submodules, each accounting for half the unwanted terms, and arrange that the two submodules are orthogonal. The orthogonal complement of one, divided by the other, gives the lift. They can intersect. In the last vector case it helps to add four more projective summands before choosing the maps.

For example, the final quotient for the short-root kernel in type $F_4$ has dimension 5,701,632. The calculation uses basis vectors of modules of dimensions 26 and 246 and a Gram matrix of order 4096. It checks the maps on the socles and recovers their pairings from values at two extremal weights. This avoids forming matrices of the final dimension.

Read the [proof and its dependencies](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/humphreys-verma-char-two/PROOF.md) and the [independent review and reproduction record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/humphreys-verma-char-two/REVIEW.md). The [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3038) concerns the unrestricted conjecture.

The written proof uses exact finite calculations in characteristic two. It has no Lean formalization.

## Two questions about tilting modules

For $\mathrm{Sp}_6$ the [prescribed tilting modules](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/humphreys-verma-char-two/sp6-tilting.md) give the lifts at every height. In $\mathrm{Spin}_9$ there is a [counterexample at every height](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/humphreys-verma-char-two/et.md) to the individual-weight test in [Question 7.2.2 of Bendel, Nakano, Pillen and Sobaje](https://arxiv.org/pdf/2107.11615v3#page=27). All the specified first extension groups vanish even though the proposed tilting module splits on the kernel. The [source and review notes](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/humphreys-verma-char-two/application-review.md) give the scope of these two deductions.

## Reproduction

Use Python 3.10 or newer, with assertions enabled and the standard library. From the repository root run

```sh
python3 -B results/humphreys-verma-char-two/check_tensor.py
python3 -B results/humphreys-verma-char-two/check_short.py
python3 -B results/humphreys-verma-char-two/check_vector.py
python3 -B results/humphreys-verma-char-two/check_contraction.py
python3 -B results/humphreys-verma-char-two/check_stable.py
```

The first script cross-checks the rank-three identities. The next two check the small modules and maps. The last two verify the specified coefficients for the orthogonal pairs, including the cancellation in the four added summands. The group-theoretic reductions are in the written proof.
