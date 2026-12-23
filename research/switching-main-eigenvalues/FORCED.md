# Forced binary equations for the switching certificate

[Issue #306](https://github.com/1337isnot1337/solved-conjectures/issues/306) asks for a switching making all distinct adjacency eigenvalues main in each connected simple graph except the two stated exceptions. The [original question](https://doi.org/10.1016/j.laa.2020.04.029) and [asymptotic result](https://arxiv.org/abs/2609.27046) concern actual switchings. This note decides the narrower mod-4 certificate on a spectral class of unrestricted order. A negative answer leaves ordinary switching undecided, as the [seven-vertex obstruction](README.md#5-obstruction-to-a-universal-fixed-modulus-four-or-modulus-eight-shortcut) illustrates.

## Statement

Work in a single component of the [modular criterion](README.md#4-exact-modular-certificate). Drop the factors that have an integer spectral vector with odd coordinate sum. For each remaining factor $f$, let $U_f$ be the binary reduction of the integer spectral lattice, of dimension $t_f$ equal to degree times multiplicity. Let $\eta_f$ be the functional taking a reduced lattice vector to half the sum of its integer coordinates modulo two. Section 4 of the linked proof justifies these definitions and independence across components.

A binary functional $b$ must avoid all the events

```math
B_f=\{b:b|_{U_f}=\eta_f\}.
```

In coordinates, each event is a simultaneous system of $t_f$ binary equations. The component union bound can fail even when some equations force a useful choice.

**Proposition.** Eliminate the forced conditions below. If at most four events survive in each component, the existence of a mod-4 certificate is decided exactly by binary elimination, a sum of relative sizes and at most six pairwise consistency checks per component. It suffices to start with at most four factors of dimension at least two per component. The number of one-dimensional factors is unrestricted. In particular, the decision applies to every graph of order at most nine since the dimensions before discarding sum to its order.

## Proof

Start with the full dual space $S$ for the component. At each stage row-reduce a forbidden system against the current affine equations for $S$.

1. If inconsistent, discard that event.
2. If no independent row remains and the system is consistent, it covers $S$. Report failure.
3. If exactly one independent row remains, impose its opposite value, discard the event and recompute the other restrictions.

Over the binary field the last step keeps precisely the points avoiding the event. Each step removes a condition, and restricting a system cannot increase its number of independent rows. The implementations can choose the next eligible index in any order.

If the process has not reported failure, each surviving event cuts out a nonempty affine subspace of $S$ of relative size $2^{-r_f}$, with $r_f\ge2$ the residual rank. Let $M$ be the sum of the relative sizes. If $M<1$, a point survives. If $M=1$, a point survives exactly when two forbidden sets intersect. Indeed a shared point is counted twice, leaving a missing point. Conversely disjoint sets of that total size cover $S$. Stacking the equations of two events with those of $S$ tests intersection. At most four events guarantee $M\le1$. The same test works whenever $M\le1$ even with more events. For larger sums the test can return undecided.

This yields a witness when at most four events remain. Count the uncovered points by inclusion-exclusion on the residual events, computing intersection sizes by elimination. Fix successive coordinates, each time retaining a half with positive uncovered count. Use the same residual events throughout. Combine the component functionals and recover the signs as in §4.

## Optional reduction by rank

The following separate shortcut can be used before the size test. For a subset $J$ of the eligible indices set $W_J=\sum_{j\in J}U_j$. Choose a smallest maximizer of

```math
\lvert J\rvert-\dim W_J
```

including the empty set. Avoidance on $J$ is equivalent to avoidance on the full component. For any subset $T$ of the remaining indices, maximality gives

```math
\dim W_{J\cup T}-\dim W_J\ge \lvert T\rvert.
```

Apply [Rado's theorem, Corollary 41.1c](https://page.math.tu-berlin.de/~felsner/Lehre/SemMatS/Literatur/Schrijver-41:MatIntersection.pdf#page=3) to the images of the remaining $U_f$ in the quotient by $W_J$. Choose one representative $u_f$ per remaining factor, independent modulo $W_J$. Any solution on $W_J$ extends by assigning $1+\eta_f(u_f)$ on those representatives and then completing a basis. Restriction gives the converse. The diagnostic enumerates subsets for this optional comparison only.

## Reproduction and scope

The [diagnostic](check_forced.py) reuses [the original spectral lattice computation](verify_modular.py) and its component union bound. Run `python3 research/switching-main-eigenvalues/check_forced.py` with Python 3.10 or later, SymPy, NetworkX and NumPy. Tested with Python 3.12.3, SymPy 1.12, NetworkX 3.4.2 and NumPy 1.26.4.

| Test on the 995 connected graphs of orders 2–7 | Yes | No mod-4 certificate | Undecided |
|---|---:|---:|---:|
| Component union bound | 775 | 0 | 220 |
| Rank reduction followed by the union bound | 860 | 0 | 135 |
| Forced equations and size test | 951 | 44 | 0 |
| Direct integer dot products over sign choices | 951 | 44 | 0 |

The forced test agreed graph by graph with direct enumeration up to global sign. These tests share the spectral inputs. A separate comparison with brute force checked 2,152 generated binary systems and two equality examples. Orders eight and nine follow from the dimension argument. They were outside the enumeration.

[ForcedModFour.lean](ForcedModFour.lean) proves the finite affine proposition for families of additive maps into a group of exponent two. Restriction to each spectral block is such a map, padding coordinate tuples with zeros to use a common codomain. `reduction` proves preservation of feasibility and termination is checked by decreasing index count. The empty slice represents failure. `test_iff` verifies the sum and intersection test, `four_test` handles the residual bound, and `initial_test` and `budget_test` give the two input bounds. The map image size in `budget_test` is bounded by two to the block dimension. The spectral interpretation, extraction of a witness and optional Rado argument are written proofs. The Python implementation is checked by comparison, outside the Lean proof.

The bounded search covered both repository branches, the thread, switching for main eigenvalues, modular spectral obstructions and binary constraint elimination. The [real rank criterion](KOSZUL.md) and [bounded-degree reduction](FINITE.md) have different conclusions. This is an application of elementary affine counting. No priority claim is made for the method.

To check the standalone module, run the following from the repository root with the pinned Lean and Mathlib dependencies available in `lean/`. Use a fresh directory for the compiled file.

```sh
cd lean
work=$(mktemp -d)
cp ../research/switching-main-eigenvalues/ForcedModFour.lean "$work/"
lake env bash -ec 'cd "$1"; export LEAN_PATH="$PWD:$LEAN_PATH"; lean -j2 -DwarningAsError=true -o ForcedModFour.olean ForcedModFour.lean; leanchecker -v ForcedModFour' _ "$work"
```

The local check used Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The module passed with warnings treated as errors and kernel replay succeeded. The printed dependencies contain only standard axioms (`propext`, `Classical.choice` and `Quot.sound`). Independent mathematical review is pending.
