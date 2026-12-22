# Lean formalization of the hypertournament dice theorem

The target is [Jeffries's Conjecture 6.27](prior-art.md) in the strengthened form of the [written proof](proof.md): for every $r\ge 2$, all prescribed weak orders on all groups of $2$ through $r$ players are realized at once by $n$ fair dice. The written theorem gives two face counts, and each has its own Lean module.

* [`JeffriesHypertournaments`](../../lean/Conjectures/JeffriesHypertournaments.lean) proves the result with exactly $g(r) n!$ faces. Its final statement is `JeffriesHypertournaments.jeffries_conjecture_6_27`.
* [`JeffriesHypertournamentsPolynomial`](../../lean/Conjectures/JeffriesHypertournamentsPolynomial.lean) proves it for $n\ge 1$ with $0\lt F\le C(r) n^r$ faces. Its final statement is `JeffriesHypertournamentsPolynomial.jeffries_conjecture_6_27_polynomial`.

The constructions and their balance are proved in Lean for all $n$ and all $r\ge 2$ in these ranges. No step is taken as a hypothesis.

## Definitions

A die is a function from `Fin F` to the natural numbers, giving the label of each face. For a set `S` of players, `wins lab S i` is the number of maps from `S` to `Fin F`, one face per player, in which player `i` has the strictly largest label. With distinct labels the probability that $i$ wins the game on $S$ is $W_i(S)/F^{\lvert S\rvert}$, so comparing win counts is comparing winning probabilities.

A prescription for the group $S$ is a total preorder `R S` on $S$. Here `R S i j` means that $i$ ranks at most as high as $j$. The intermediate theorems instead take a rank function `ρ S : Fin n → ℕ`, where a larger value means a higher rank and equal values are a tie.

**Lean excerpt**

```lean
def wins {n F : ℕ} (lab : Fin n → Fin F → ℕ) (S : Finset (Fin n)) (i : Fin n) : ℕ :=
  (univ.filter (fun f : S → Fin F =>
    ∃ k : S, (k : Fin n) = i ∧ ∀ j : S, j ≠ k → lab j (f j) < lab k (f k))).card
```

## Main theorems with $g(r) n!$ faces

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

## Main theorems with polynomially many faces

`exists_dice_exact_polynomial` is the exact score formula with $F=O_r(n^r)$. There is a function $C$ such that for every $n\ge 1$ and $r\ge 2$ some $F$ with $0\lt F\le C(r) n^r$ works for all rank functions at once: $F$ is chosen before `ρ`. The three conclusions are those of `exists_dice_exact`. Layer $a$ uses the labels $na+1$ through $na+n$, one per die, all labels are distinct, and the score formula holds with this $F$.

**Lean excerpt**

```lean
theorem exists_dice_exact_polynomial :
    ∃ C : ℕ → ℕ, ∀ n r : ℕ, 1 ≤ n → 2 ≤ r → ∃ F : ℕ, 0 < F ∧ F ≤ C r * n ^ r ∧
      ∀ ρ : Finset (Fin n) → Fin n → ℕ, ∃ lab : Fin n → Fin F → ℕ,
        (∀ v (a : Fin F), n * (a : ℕ) + 1 ≤ lab v a ∧ lab v a ≤ n * (a : ℕ) + n) ∧
        (∀ v (a : Fin F) w b, lab v a = lab w b → v = w ∧ a = b) ∧
        ∀ S : Finset (Fin n), 2 ≤ S.card → S.card ≤ r → ∀ i ∈ S,
          (wins lab S i : ℤ) * S.card
            = (F : ℤ) ^ S.card
              + S.card * (((S.filter (fun j => ρ S j < ρ S i)).card : ℤ)
                - (S.filter (fun j => ρ S i < ρ S j)).card)
```

`jeffries_conjecture_6_27_polynomial` is the form of the conjecture with total and transitive relations, again with $F$ chosen before the relations.

**Lean excerpt**

```lean
theorem jeffries_conjecture_6_27_polynomial :
    ∃ C : ℕ → ℕ, ∀ n r : ℕ, 1 ≤ n → 2 ≤ r → ∃ F : ℕ, 0 < F ∧ F ≤ C r * n ^ r ∧
      ∀ R : Finset (Fin n) → Fin n → Fin n → Prop,
        (∀ S : Finset (Fin n), 2 ≤ S.card → S.card ≤ r →
          (∀ i ∈ S, ∀ j ∈ S, R S i j ∨ R S j i) ∧
          (∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, R S i j → R S j k → R S i k)) →
        ∃ lab : Fin n → Fin F → ℕ,
          (∀ v a, 0 < lab v a) ∧
          (∀ v a w b, lab v a = lab w b → v = w ∧ a = b) ∧
          ∀ S : Finset (Fin n), 2 ≤ S.card → S.card ≤ r → ∀ i ∈ S, ∀ j ∈ S,
            (wins lab S i ≤ wins lab S j ↔ R S i j)
```

The face count and the constant used in the proof are

```math
F=(L+1)\,L\,r^2\,(r!)^{r-1}\,q^r,\qquad C(r)=(L+1)\,L\,r^2\,(r!)^{r-1}\,(2(r+1))^r,
```

where $L=2^{r-1}-1$ and $q=2^a$ with $a=\lfloor\log_2(n+r)\rfloor+1$. Hence $n+r\lt q\le 2(r+1)n$ for $n\ge 1$.

The theorems named in this section and the previous one, including `core_exact` in both modules, depend only on `propext`, `Classical.choice` and `Quot.sound`.

## The formalized constructions

### The module with $g(r) n!$ faces

The Lean proof follows the written argument: balanced layers, then signed switches that move one win inside one group, then inclusion–exclusion over prefix sets. Several details differ from the written construction.

* The balanced blocks are indexed by pairs consisting of a monic polynomial of degree $r$ over the field, given by its coefficients, and a permutation of $r$ slots. Players are ordered by the field value of the polynomial at their point, with ties broken by the permuted slot. The Prouhet digit-sum classes run over this whole index set, which has $q^r r!$ elements, rather than over slot permutations alone. Exact min-wise independence then follows from Lagrange interpolation and uniform fibres.
* Players are embedded injectively as distinct nonzero field elements (the field has more than $n$ elements, so not every nonzero element is a player), and $0$ is the single auxiliary point. The switch polynomial for a group of size $s$ is $X^{r-s}\prod_{v\in S}(X-\iota v)$.
* The switches use $r^2$ intervals indexed by ordered slot pairs and $L=2^{r-1}-1$ scales. Each scale is a region of $N$ consecutive layers. The signs of the dilations follow the Thue–Morse sequence.

### The module with polynomially many faces

This module imports the first one and reuses its games, polynomial family, uniformity lemmas, switch polynomials and slot orders. The layout, the placement and effect of the switches, and the scores are proved again for an abstract balanced block (`Block`). The new part is the block of Section 2 of the written proof (`shortBlock`), which has $q^r (r!)^{r-1}$ layers.

* A local index is $b+q^r e$. The $r$ base-$`q`$ digits of $b$ give the values of the polynomial at $r$ auxiliary points outside the players. The digit-sum class of $e$ modulo $r!$ gives the permutation of the slots.
* `short_balance` is the balance claim on every arithmetic progression. For fixed $b$ the Prouhet classes replace the indicator that player $i$ is last by the share of $i$ in the maximum (`sum_perm`). For fixed $e$ the power of the layer index is expanded in the digits of $b$. Each monomial involves at most $k$ auxiliary points, so the values there and on $A$ are uniform by interpolation (`monomial_symm`, `sum_coeff`).
* The players and the auxiliary points are $n+r$ distinct nonzero field elements. The switch polynomial is again $X^{r-s}\prod_{v\in S}(X-\iota v)$, with $0$ in place of the auxiliary point $d_1$ of the written proof. The layout with $r^2$ intervals and $L$ scales is that of the first module.

## Coverage

The two modules together cover the full written theorem, for every $r\ge 2$. Both give distinct positive labels with one label per die in each block of $n$ consecutive integers, and the exact score formula, so ties in a prescription give exactly equal win counts.

* The count of exactly $g(r) n!$ faces is proved for every $n$, including $n\lt r$ and $n=0$.
* The bound $F=O_r(n^r)$ is proved for every $n\ge 1$, including $n\lt r$. For $n=0$ the bound would force $F=0$.

Not covered:

* The written proof does not determine the minimum number of faces, and neither does the formalization.
* The Lean statements use counts of winning face tuples. The step from these counts to probabilities for fair, independent dice is the elementary identity above. It is not restated in measure-theoretic language.
