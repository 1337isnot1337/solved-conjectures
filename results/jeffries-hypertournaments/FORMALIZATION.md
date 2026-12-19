# Lean formalization of the hypertournament dice theorem

The target is [Jeffries's Conjecture 6.27](prior-art.md) in the strengthened form of the [written proof](proof.md): for every $r\ge 2$, all prescribed weak orders on all groups of $2$ through $r$ players are realized at once by $n$ fair dice with $g(r) n!$ faces. The final statement is `JeffriesHypertournaments.jeffries_conjecture_6_27`. The construction and its balance are proved in Lean for all $n$ and $r$. No step is taken as a hypothesis.

[Lean source](../../lean/Conjectures/JeffriesHypertournaments.lean)

## Definitions

A die is a function from `Fin F` to the natural numbers, giving the label of each face. For a set `S` of players, `wins lab S i` is the number of maps from `S` to `Fin F`, one face per player, in which player `i` has the strictly largest label. With distinct labels the probability that $i$ wins the game on $S$ is $W_i(S)/F^{\lvert S\rvert}$, so comparing win counts is comparing winning probabilities.

A prescription for the group $S$ is a total preorder `R S` on $S$. Here `R S i j` means that $i$ ranks at most as high as $j$. The intermediate theorems instead take a rank function `ρ S : Fin n → ℕ`, where a larger value means a higher rank and equal values are a tie.

**Lean excerpt**

```lean
def wins {n F : ℕ} (lab : Fin n → Fin F → ℕ) (S : Finset (Fin n)) (i : Fin n) : ℕ :=
  (univ.filter (fun f : S → Fin F =>
    ∃ k : S, (k : Fin n) = i ∧ ∀ j : S, j ≠ k → lab j (f j) < lab k (f k))).card
```

## Main theorems

`jeffries_conjecture_6_27` says that there is a function $g$ with the following property. Let $n$ and $r\ge 2$ be given, together with a relation that is total and transitive on each group of size $2$ through $r$. Then there are dice with $g(r) n!$ faces each. Their labels are positive and pairwise distinct across all faces of all dice. On every such group the win counts satisfy $W_i(S)\le W_j(S)$ exactly when `R S i j` holds.

**Lean excerpt**

```lean
theorem jeffries_conjecture_6_27 :
    ∃ g : ℕ → ℕ, ∀ n r : ℕ, 2 ≤ r → ∀ R : Finset (Fin n) → Fin n → Fin n → Prop,
      (∀ S : Finset (Fin n), 2 ≤ S.card → S.card ≤ r →
        (∀ i ∈ S, ∀ j ∈ S, R S i j ∨ R S j i) ∧
        (∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, R S i j → R S j k → R S i k)) →
      ∃ lab : Fin n → Fin (g r * n.factorial) → ℕ,
        (∀ v a, 0 < lab v a) ∧
        (∀ v a w b, lab v a = lab w b → v = w ∧ a = b) ∧
        ∀ S : Finset (Fin n), 2 ≤ S.card → S.card ≤ r → ∀ i ∈ S, ∀ j ∈ S,
          (wins lab S i ≤ wins lab S j ↔ R S i j)
```

`exists_dice_rank` gives the same conclusion for rank functions: $W_i(S)\lt W_j(S)$ if and only if $\rho_S(i)\lt\rho_S(j)$.

`exists_dice_exact` is the exact score formula of the written theorem. On layer $a$ the dice use the labels $na+1$ through $na+n$, one label per die. For every group $S$ with $2\le s=\lvert S\rvert\le r$ and every $i\in S$,

```math
s\,W_i(S) = F^{s} + s\bigl(\#\{j\in S:\rho_S(j)\lt\rho_S(i)\} - \#\{j\in S:\rho_S(i)\lt\rho_S(j)\}\bigr),\qquad F=g(r) n!.
```

**Lean excerpt**

```lean
theorem exists_dice_exact :
    ∃ g : ℕ → ℕ, ∀ n r : ℕ, 2 ≤ r → ∀ ρ : Finset (Fin n) → Fin n → ℕ,
      ∃ lab : Fin n → Fin (g r * n.factorial) → ℕ,
        (∀ v (a : Fin (g r * n.factorial)), n * (a : ℕ) + 1 ≤ lab v a ∧ lab v a ≤ n * (a : ℕ) + n) ∧
        (∀ v (a : Fin (g r * n.factorial)) w b, lab v a = lab w b → v = w ∧ a = b) ∧
        ∀ S : Finset (Fin n), 2 ≤ S.card → S.card ≤ r → ∀ i ∈ S,
          (wins lab S i : ℤ) * S.card
            = ((g r * n.factorial : ℕ) : ℤ) ^ S.card
              + S.card * (((S.filter (fun j => ρ S j < ρ S i)).card : ℤ)
                - (S.filter (fun j => ρ S i < ρ S j)).card)
```

`core_exact` proves the same formula for any finite field that contains the players as nonzero points, any number of layers per scale divisible by the block length, and sufficiently many layers. The face count is then obtained from the field $\mathrm{GF}(2^a)$ with $a=\lfloor\log_2 n\rfloor+1$. The explicit function is

```math
g(r)=(L+1)\,L\,r^2\,(r!)^{r-1}\,2^{8E^2},\qquad L=2^{r-1}-1,\quad E=r(r-1).
```

Each of the four theorems depends only on `propext`, `Classical.choice` and `Quot.sound`.

## The formalized construction

The Lean proof follows the written argument: balanced layers, then signed switches that move one win inside one group, then inclusion–exclusion over prefix sets. Several details differ from the written construction.

* The balanced blocks are indexed by pairs consisting of a monic polynomial of degree $r$ over the field, given by its coefficients, and a permutation of $r$ slots. Players are ordered by the field value of the polynomial at their point, with ties broken by the permuted slot. The Prouhet digit-sum classes run over this whole index set, which has $q^r r!$ elements, rather than over slot permutations alone. Exact min-wise independence then follows from Lagrange interpolation and uniform fibres.
* Players are embedded injectively as distinct nonzero field elements (the field has more than $n$ elements, so not every nonzero element is a player), and $0$ is the single auxiliary point. The switch polynomial for a group of size $s$ is $X^{r-s}\prod_{v\in S}(X-\iota v)$.
* The switches use $r^2$ intervals indexed by ordered slot pairs and $L=2^{r-1}-1$ scales. Each scale is a region of $N$ consecutive layers. The signs of the dilations follow the Thue–Morse sequence.

## Coverage

The formalization covers the full theorem for every $n$ and every $r\ge 2$. It gives exactly $g(r) n!$ faces, distinct positive labels with one label per die in each block of $n$ consecutive integers, and the exact score formula, so ties in a prescription give exactly equal win counts. The case $n\lt r$ is included, and so is $n=0$.

Not covered:

* The polynomial alternative $F=O_r(n^r)$ of the written proof is not formalized. Because the Prouhet classes run over the whole index set, the block length in the Lean construction is $(q^r r!)^{r-1}$. This gives $O_r(n^{r(r-1)})$ faces before the factorial is introduced.
* The written proof does not determine the minimum number of faces, and neither does the formalization.
* The Lean statement uses counts of winning face tuples. The step from these counts to probabilities for fair, independent dice is the elementary identity above. It is not restated in measure-theoretic language.
