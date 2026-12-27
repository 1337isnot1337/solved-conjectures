# Weak Δ-triples and admissible families

For each $`n\in\mathbb N=\{0,1,2,\ldots\}`$, take $`X_n=\{i\in\mathbb N:i<n\}`$. Both predicates have $`n`$ as an implicit parameter. Subsets of $`X_n`$ and families of such subsets are finite sets, so order and multiplicities play no role. Cardinalities are natural numbers.

## Weak Δ-triple

For any $`A,B,C\subseteq X_n`$, $`\mathop{\mathrm{IsWeakDeltaTriple}}(A,B,C)`$ holds exactly when
```math
 A\ne B,\quad A\ne C,\quad B\ne C,\qquad
 |A\cap B|=|A\cap C|=|B\cap C|.
```
Only the sizes of the three pairwise intersections must coincide. The intersections themselves may differ. The common size may be zero. There is no separate condition on the triple intersection or on the sizes of $`A,B,C`$.

## Admissibility

For every $`k\in\mathbb N`$ and every $`\mathcal F\subseteq\mathcal P(X_n)`$, $`\mathop{\mathrm{IsAdmissible}}(k,\mathcal F)`$ means
```math
 \bigl(\forall A\in\mathcal F,\ |A|=k\bigr)
 \ \land
 \ \bigl(\forall A\in\mathcal F\ \forall B\in\mathcal F\ \forall C\in\mathcal F,
 \ \neg\mathop{\mathrm{IsWeakDeltaTriple}}(A,B,C)\bigr).
```
The three choices range independently over the same family. Repetitions automatically satisfy the negation. Equivalently, among every three distinct members at least two of the three intersection sizes differ. Two sizes may coincide.

Neither $`n`$ nor $`k`$ is required to be positive. The empty family is admissible for every $`n,k`$, and is the only possibility if $`k>n`$. For $`k=0`$ the family may also consist of the empty set alone. For families of fewer than three members only uniformity needs to be checked. There is no requirement that the union cover $`X_n`$.
