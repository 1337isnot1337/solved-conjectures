# Sources and checks for circuit systems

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

An OpenAI Codex session that took no part in the work read the [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/circuit-systems-unique-union/PROOF.md) completely, including the comparison with both papers, and found no gap. It took the published theorems as inputs.

On 28 December 2026 a second OpenAI Codex session, independent of the author and the first reader, read the full [submitted proof](https://github.com/1337isnot1337/solved-conjectures/blob/0a9062518c4ec204bcca9ac053926147f5403c2b/results/circuit-systems-unique-union/PROOF.md) and found no gap. Its SHA-256 digest is `844f032814f9ec7f56c1980e209d869e1b19e141d69561b4eb2182cf5ca0bfd6`. This was an internal review.

The reader compared the two conjectures and Question 7.6 with [the original statements](https://arxiv.org/pdf/2609.13361v1#page=22) and checked (F1) to (F6) against [Corry and coauthors](https://arxiv.org/pdf/2509.11460v1#page=8), taking those results as inputs.

For Theorem 1, contracting all but one element of the circuit leaves the last element as a loop. The first component in Step 4 must have an index meeting the circuit, since equality of the two ranks would otherwise split the original matroid. After omitting that index, the dependent set from the new last component lies inside a circuit of the contraction, so it is the whole circuit. In Step 6 the same minimality argument applies to the nonempty part of the smaller circuit outside the contracted set.

For Theorem 2, a removed index cannot occur in any representation of the target circuit. At termination the multiplicity bound excludes a proper subfamily with the same unique union. For Theorem 3, minimality in both directions identifies the bonds with the circuits, including when the graph has parallel edges. In [Example 6.8](https://arxiv.org/pdf/2609.13361v1#page=20), every nonempty subset of the five edges forms a forest with at least two leaves. Deleting the central edge preserves the four leaves of the full tree, which verifies the collision in the remark.

## Computer check

Every matroid with a circuit system is binary by [Theorem 4.3](https://arxiv.org/pdf/2609.13361#page=14) of the paper, and the $`C_i`$ form a basis of its circuit space. So up to coloops and elements in series such a matroid is given by a set of vectors in $`\mathbb F_2^g`$, where the vector of $`e`$ records the $`C_i`$ that contain $`e`$. The [program](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/circuit-systems-unique-union/check.py) uses the Python standard library. It tests Theorems 1, 2 and 3 for all such sets with $`g\le4`$ and for random ones with $`g=5,6`$. It also tests the example for Question 7.6. Run of 20 seconds with seed 1:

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

**Correction, 28 December.** The search below missed the [27 November manuscript in kolinhuang0427/open-math-results](https://github.com/kolinhuang0427/open-math-results/blob/5697c5af6a422ea6ded896ee2808414308178443/targets/dochtermann-2609.13361-conj7.5/PROOF.md#L7-L19). With the same hypothesis on the total unique union, its main theorem concludes that no element belongs to three circuits, just as Theorem 1 here does. [Corollary 1](https://github.com/kolinhuang0427/open-math-results/blob/5697c5af6a422ea6ded896ee2808414308178443/targets/dochtermann-2609.13361-conj7.5/PROOF.md#L141-L151) states uniqueness for each circuit. Corollary 2 gives a graph description and a converse for connected matroids of positive corank. Our Theorem 3 states the graph conclusion for the given system without coloops.

The [other project’s audit](https://github.com/kolinhuang0427/open-math-results/blob/5697c5af6a422ea6ded896ee2808414308178443/targets/dochtermann-2609.13361-conj7.5/AUDIT.md) reports that a revised proof passed its internal review. We compared the statements and dates. The review receipts in this directory concern the December argument.

The search ran on 27 December 2026. It covered both branches, the issues and pull requests of this repository, an index of public proof collections that includes Kiwi, Principia, Omega, Mathlib and wispiANt, GitHub code and repositories, and general web search. The terms were cycle system, circuit system, unique union, coparking, the authors’ names and both arXiv numbers.

* A [Lean4Human repository](https://github.com/lean4human/L4H-20261210-042742-F524-CorryCycleSystemMatroidsAreBinary) treats the theorem that matroids with cycle systems are binary.
* [Omega](https://github.com/the-omega-institute/trureturing/blob/8ad6bb3e94bb5eb7db407d39bcaff411e14bf398/Problems/corry-et-al-2025-book-cycle-system-maximality.md) settled Conjecture 6.5 of the paper by Corry et al. on numbers of cycle systems.
* The article [*Relaxed coparking functions and Stanley’s conjecture for matroid h-vectors*](https://arxiv.org/abs/2609.17446) treats a generalization of cycle systems.

These three comparisons concern other statements.
