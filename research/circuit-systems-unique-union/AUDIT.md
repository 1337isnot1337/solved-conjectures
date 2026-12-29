# Sources and checks for circuit systems

**Correction, 29 December 2026.** The search below missed [Open Math, 27 November 2026](https://github.com/kolinhuang0427/open-math-results/blob/5697c5af6a422ea6ded896ee2808414308178443/targets/dochtermann-2609.13361-conj7.5/PROOF.md#L7-L19). The main theorem gives the stronger form of Conjecture 7.5 and Corollary 1 gives Conjecture 7.4. We make no priority claim for the December argument.

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 · [Issue 3594](https://github.com/1337isnot1337/solved-conjectures/issues/3594)

A Claude session found and wrote the proof for Cinna Davis’s project.

## The questions

The source is [Dochtermann, Huang, Mawhinney, Oh and Xu, *Matroids with cycle systems are regular*](https://arxiv.org/abs/2609.13361), version 1 of 11 September 2026.

| Statement in the paper | Status |
| --- | --- |
| [Conjecture 7.4](https://arxiv.org/pdf/2609.13361#page=22), a circuit is the unique union of one subfamily only | **proved**, Theorem 2 |
| [Conjecture 7.5](https://arxiv.org/pdf/2609.13361#page=22), elements in at least three circuits | **proved**, Theorem 1 |
| [Question 7.6](https://arxiv.org/pdf/2609.13361#page=22), injectivity of the unique union for connected matroids | **no**. The circuit system in [Example 6.8](https://arxiv.org/pdf/2609.13361#page=20) is a counterexample |
| [Question 7.7](https://arxiv.org/pdf/2609.13361#page=22), bases with the unique union property | not treated |

The introduction of the paper states Conjecture 7.4 for circuit systems, as we do. [Figure 3](https://arxiv.org/pdf/2609.13361#page=18) of the paper shows that it fails for cycle systems whose members are not all circuits. The authors proved that Conjecture 7.5 implies Conjecture 7.4. We give a direct proof from Theorem 1.

## Inputs

The proof uses Propositions 3.5, 3.6 and 3.7, Corollary 3.8 and Theorems 3.10 and 3.13 of [Corry, Dochtermann, McClain, Perkinson and Yi](https://arxiv.org/abs/2509.11460), version 1. This is a preprint. We read the proofs of these statements and found no gap. The proof does not use that matroids with cycle systems are binary or regular.

## Mathematical readings

An OpenAI Codex session that took no part in the work read the [proof](PROOF.md) completely, including the comparison with both papers, and found no gap. It took the published theorems as inputs. A second independent reading has been requested.

## Computer check

Every matroid with a circuit system is binary by [Theorem 4.3](https://arxiv.org/pdf/2609.13361#page=14) of the paper, and the $`C_i`$ form a basis of its circuit space. So up to coloops and elements in series such a matroid is given by a set of vectors in $`\mathbb F_2^g`$, where the vector of $`e`$ records the $`C_i`$ that contain $`e`$. The [program](check.py) uses the Python standard library. It tests Theorems 1, 2 and 3 for all such sets with $`g\le4`$ and for random ones with $`g=5,6`$. It also tests the example for Question 7.6. Run of 20 seconds with seed 1:

| Corank | Circuit systems | Circuits tested | Cases of Theorem 1 |
| --- | --- | --- | --- |
| at most 4, complete | 615 | 6,172 | 250 |
| 5, random | 4,224 | 67,081 | 1,246 |
| 6, random | 1,518 | 36,230 | 299 |

There was no failure. The number of random cases depends on the speed of the machine. The program rejects a time limit that is not finite and positive, fails if a random part tests no case, and does not rely on `assert`. `--control` tests a false statement and must exit with status 1. We ran it with and without `-O`.

```sh
python3 -I -B check.py 20 1
python3 -I -B check.py --control
```

## Search for an earlier answer

The search ran on 27 December 2026. It covered both branches, the issues and pull requests of this repository, an index of public proof collections that includes Kiwi, Principia, Omega, Mathlib and wispiANt, GitHub code and repositories, and general web search. The terms were cycle system, circuit system, unique union, coparking, the authors’ names and both arXiv numbers.

* A [Lean4Human repository](https://github.com/lean4human/L4H-20261210-042742-F524-CorryCycleSystemMatroidsAreBinary) treats the theorem that matroids with cycle systems are binary.
* [Omega](https://github.com/the-omega-institute/trureturing/blob/8ad6bb3e94bb5eb7db407d39bcaff411e14bf398/Problems/corry-et-al-2025-book-cycle-system-maximality.md) settled Conjecture 6.5 of the paper by Corry et al. on numbers of cycle systems.
* The article [*Relaxed coparking functions and Stanley’s conjecture for matroid h-vectors*](https://arxiv.org/abs/2609.17446) treats a generalization of cycle systems.

None of them treats Conjecture 7.4 or 7.5. The search can miss new or unindexed work.
