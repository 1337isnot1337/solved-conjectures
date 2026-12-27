# D1 — English reading of the definitions

All names below belong to `Prove2MeErdosHajnalCountableCliques`. Ordinal parameters and indices have type `Ordinal.{0}`. Every set can be arbitrary unless a condition is stated. The file defines notation and predicates.

## Ordinals and markings

- `omegaOne` abbreviates the first uncountable ordinal, ω₁ (the ordinal indexed by 1 in the sequence of infinite initial ordinals). The abbreviation is noncomputable.
- For any ordinal α, `Below α` consists of the ordinals i strictly less than α, ordered by their inherited ordinal order. The endpoint α is excluded.
- For every natural number k, including zero, and every ordinal α, a `PairMarking k α` is a function taking any i and j in `Below α` and a proof that i < j to a value in `Option (Fin k)`. Its possible values are `none` (unmarked) and `some c` for a single c with 0 ≤ c < k. For k = 0 the only possible value is `none`. Each distinct pair is presented once, smaller endpoint first. Equal or reversed endpoints require no value. The proof of the inequality adds no choice of mark.

## Predicates

**HasClique.** Fix any natural k, ordinal β, marking G on β with k colours, subset S of `Below β`, ordinal α and predicate accept on the possible marking values. Then `HasClique G S α accept` means there exists a function f from `Below α` to `Below β` with a proof of strict increase, satisfying both conditions below.

1. For every i below α, f(i) belongs to S.
2. For every i and j below α and every proof of i < j, accept holds of G's value on f(i) < f(j). Strict increase supplies the required inequality.

Thus the image has order type exactly α and may be any such subset of S. There is no requirement that it exhaust S or be consecutive. The predicate determines which values qualify, including whether `none` qualifies. For α equal to 0 or 1 the pair condition is vacuous.

**AvoidsOmegaPlusTwo.** For any ordinal β and two-colour marking G on β, `AvoidsOmegaPlusTwo G` means that for each c in {0, 1} there is no strictly increasing map from the ordinals below ω + 2 into the whole of `Below β` for which every increasing pair of image points has value `some c` in G. Here ω is the first infinite ordinal and addition is ordinal addition. The indices are the natural numbers followed by ω and ω + 1. The pair condition includes each natural index paired with either final index and the two final indices paired together. For each fixed c, an unmarked pair fails the condition of having value `some c`.

**ContainsInduced.** For arbitrary ordinals α and β, two-colour markings G on β and H on α, and any subset S of `Below β`, `ContainsInduced G S H` means there is a strictly increasing function f from `Below α` to `Below β` such that every f(i) lies in S and, for every i and j below α and every proof of i < j, G on f(i) < f(j) equals H on i < j. The inequality for G follows from strict increase. Equality preserves all three possibilities exactly, including unmarked pairs and the individual colour labels. Pairs involving points outside the image are unrestricted.
