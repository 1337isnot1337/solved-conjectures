# Lean formalization of the residue-length lemma (partial)

**Status: partial.** This page covers one bounded component of the written result on [Shallit's divisibility problem for finite automata](README.md): the residue-length lemma of [residue-length.md](residue-length.md). It does not formalize the classification of regular languages of divisors, the lower bounds, or the divisibility problem itself, which remain written results only.

Lean source: [`Conjectures/ShallitResidueLength.lean`](../../lean/Conjectures/ShallitResidueLength.lean).

## Statement

An automaton is a map $`\delta : Q \to \mathrm{Fin}\,k \to \mathrm{Option}\,Q`$ on a finite state type, so it is deterministic and may omit transitions. A path from $`s`$ to $`t`$ labelled by a word $`w`$ is `run δ s w = some t`. The value `val k w` of a word is its numerical value with the first digit most significant, so leading zeros are allowed exactly where the transitions allow them. A state is branching when two differently labelled outgoing edges both lead back to it, which is the condition that both stay in its strongly connected component.

**Lean excerpt**

```lean
theorem shallit_residue_length (N k : ℕ) (hk2 : 2 ≤ k) :
    ∃ D : ℕ, ∀ (δ : Fin N → Fin k → Option (Fin N)) (s t : Fin N) (M : ℕ), 1 < M →
      Nat.Coprime M k → ∀ w : List (Fin k), run δ s w = some t →
        ∃ w' : List (Fin k), run δ s w' = some t ∧ w'.length ≤ D * orderOf (k : ZMod M) ∧
          ((val k w' : ℕ) : ZMod M) = ((val k w : ℕ) : ZMod M)
```

In words: for $`k\ge 2`$ and $`N`$ states there is a constant $`D`$ such that for every automaton, every start and end state and every modulus $`M>1`$ coprime to $`k`$, each residue modulo $`M`$ attained by a path from the start to the end is attained by such a path of length at most $`D\cdot\mathop{\mathrm{ord}}_M(k)`$. The quantifier order matches the written lemma: $`D`$ is chosen after $`N`$ and $`k`$ and before the automaton and the modulus. The module also proves `residue_length_fintype` for an arbitrary finite state type `Q`, with the explicit constant

**Lean excerpt**

```lean
def D (N k : ℕ) : ℕ := N * (N + 1) + N ^ 2 * k ^ N + 4 * N * k ^ (2 * N)
```

where $`N`$ is the number of states.

## Proof structure in Lean

- A path through a branching state: two return words of equal total length with first digits $`c_1\lt c_2`$ give blocks of values $`a\lt b`$. A shortest path with the same residue modulo $`C=b-a`$ that still visits the state is found by shortening in the product with the residues modulo $`C`$ and a visit bit (`shorten_visit`). Then $`K-1`$ passes of $`r`$ blocks, with $`K=k^d`$, are inserted (`core`); the inserted all-$`a`$ part vanishes modulo $`M`$ and the choice of which blocks to switch to $`b`$ reaches every residue.
- A path avoiding branching states: `decomp` splits it into walks inside one component and forward edges, `segment` removes consecutive copies of a cycle whose number is a multiple of $`r(K-1)`$, and `caseA` combines these by induction on the number of states reachable from the start (the rank).

## Covered and not covered

Covered: the lemma for $`k\ge2`$, for the two path types and their combination. The constant $`D`$ depends only on $`N`$ and $`k`$, uniformly over all automata with $`N`$ states. The written page allows dependence on the graph, which is equivalent because there are finitely many such automata.

Not covered: the arbitrary modulus extension in the last paragraph of the written page (moduli not coprime to $`k`$), the rest of the written result, and the unrestricted divisibility problem. Digit words here are over the alphabet `Fin k`, the start and end states are arbitrary parameters, and no `sorry` or additional axiom is used.

## Check

`lake build Conjectures.ShallitResidueLength` succeeds under the package memory limit. `#print axioms` for `shallit_residue_length` and `residue_length_fintype` lists only `propext`, `Classical.choice` and `Quot.sound`.
