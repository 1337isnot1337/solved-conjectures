# Lean formalization of the two-position theorem

The module [`CernyTwoPositions`](../../lean/Conjectures/CernyTwoPositions.lean) formalizes the [written proof](TWO-POSITIONS.md) for all $n$. Its proofs use only `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, no custom axiom and no `native_decide`, and no step of the argument is assumed as a hypothesis.

## Definitions

States are `Fin n` and letters are maps `Fin n → Fin n`. A word is a list of letters read in the order of application: `act [a₁, …, aₖ] x = aₖ (… (a₁ x))`. The occupied set after a word $w$ is the image `X.image (act w)`.

- `IsShortCycle b` says that $b$ acts as a single transposition $(x\ y)$ or a single directed three-cycle $x \mapsto y \mapsto z \mapsto x$ and fixes every other state. `isShortCycle_iff` proves that this is the same as being a Mathlib permutation with `Equiv.Perm.IsSwap` or `Equiv.Perm.IsThreeCycle`.
- `supportGraph B` is the `SimpleGraph` that joins two distinct states when some letter of $B$ moves both. Connectivity is Mathlib's `SimpleGraph.Connected`.
- `IsResetWord w` says that `act w x = act w y` for all states $x, y$.

## Main theorems

**Lean excerpt**

```lean
theorem two_positions (n : ℕ) (B : Set (Fin n → Fin n)) (hB : ∀ b ∈ B, IsShortCycle b)
    (hG : (supportGraph B).Connected) (X : Finset (Fin n)) (hX : 2 ≤ X.card)
    (p q : Fin n) (hpq : p ≠ q) :
    ∃ w : List (Fin n → Fin n), (∀ a ∈ w, a ∈ B) ∧ w.length ≤ 2 * (n - X.card) ∧
      p ∈ X.image (act w) ∧ q ∈ X.image (act w)

theorem cerny_swaps_three_cycles (n : ℕ) (A B : Set (Fin n → Fin n)) (hBA : B ⊆ A)
    (hB : ∀ b ∈ B, IsShortCycle b) (hG : (supportGraph B).Connected)
    (c : Fin n → Fin n) (hcA : c ∈ A) (hc : ¬ Function.Bijective c) :
    ∃ w : List (Fin n → Fin n), (∀ a ∈ w, a ∈ A) ∧ w.length ≤ (n - 1) ^ 2 ∧ IsResetWord w
```

`CernyTwoPositions.two_positions` is the two-position theorem. Every occupied set $X$ with $|X| \ge 2$ and $r = n - |X|$ empty states can occupy any two prescribed distinct positions after at most $2r$ letters of $B$.

`CernyTwoPositions.cerny_swaps_three_cycles` is the partial result on Černý's conjecture. The alphabet $A$ is arbitrary apart from containing the connected family $B$ and one nonbijective letter $c$, whose rank is unrestricted. The proof applies the two-position theorem to a pair identified by $c$ and then applies $c$. Since each value of $r$ is charged at most once,

```math
\sum_{r=0}^{n-2}(2r+1)=(n-1)^2.
```

`CernyTwoPositions.path_two_positions_sharp` formalizes the sharpness remark. On the path with its adjacent transpositions (`pathLetters n`, proved connected and of the required form), with the first $r$ positions empty and $r + 2 \le n$, some word of length exactly $2r$ occupies positions 0 and 1. By `path_lower_bound`, no shorter word does. `CernyTwoPositions.path_two_positions_sharp_iff` states both halves as one conjunction.

## Proof structure

The Lean proof follows the written argument.

1. `attempt` routes the nearer destination $p$ along a word of minimum length $d$. Trajectory lemmas show that the intermediate states are distinct holes, so $d + 1 \le r$.
2. Moves holding $p$ (`Arc`, `Cheap`, `TriP`) cost one letter, or two letters of a three-cycle $(x\ y\ p)$. `letter_hwalk` proves that two states moved by one letter are mutually reachable while holding $p$.
3. `caseB` treats the case where the component of $q$ contains no token. The token at $p$ is routed to $q$ inside that component in at most $s$ letters, and an outside token is returned to $p$ in at most $r - s + 1$ letters.
4. `caseA` takes a walk of moves holding $p$ with the fewest arcs. Its length is at most $r$. For $d \ge 2$ its two-letter arcs have distinct heads that are in-neighbours of $p$, so there are at most $r - d + 1$ of them. `shortcut` replaces two non-consecutive two-letter arcs with four letters. Otherwise the attempt ends in the excess configuration: $d = r - 1$, and the last arc $y \to q$ needs the three-cycle $(y\ q\ p)$ and has no one-letter replacement.
5. `two_positions_core` runs the attempt again with $p$ and $q$ exchanged, along the shortest path through $y$. A second excess would supply the letter $(y\ p\ q)$, a one-letter move contradicting the first attempt.

## Scope

The module covers the stated theorem completely: the two-position theorem, the reset bound $(n-1)^2$ for the whole class, and the sharpness of $2r$ on paths. It makes no claim about the sharpness of the reset bound for this class. It also omits the remark on backward extension ("Why use forward images here?") and the comparison with earlier results. The finite search in [`check_two_positions.py`](check_two_positions.py) is not used.

The module builds with `lake build Conjectures.CernyTwoPositions` under the default lakefile.
