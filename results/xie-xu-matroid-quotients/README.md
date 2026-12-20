# Xie–Xu for two successive matroid quotients

**Partial theorem, December 12, 2026.** [Proof](proof.md) · [Sources and checks](audit.md) · [Exact examples](check.py) · [Issue 206](https://github.com/1337isnot1337/solved-conjectures/issues/206)

[Xie and Xu, Conjecture 17](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p9/pdf#page=18), ask for ultra-log-concavity of the size counts of every additive 2-matroid. These are downsets where one can augment a feasible set towards another whenever the size gap is at least two.

Consider an ordinary matroid. Group two specified independent elements into one item. Allow either both or neither, and count the pair as one when selected. Give the items arbitrary positive weights and each set the product of its item weights. **The weighted counts divided by the corresponding binomial coefficients are log-concave.**

The same proof works for several mutually exclusive choices of a marker. On $n$ ordinary points let $`M\to H\to N_i`$ be matroid quotients dropping at most one rank at each step, with $H$ shared. Without a marker require independence in $M$. With marker $i$ require independence in $N_i$. For the weighted totals $I_j$ the theorem gives
```math
 k(n+1-k)I_k^2\ge (k+1)(n+2-k)I_{k-1}I_{k+1}.
```
This uses only $n+1$ in the binomial normalization regardless of the number of markers. The inequality survives an additional ordinary matroid constraint. The proof compares both sides of each quotient with the same ratio from $H$ via two quadratic Hessians.

The class has unbounded rank and includes systems outside both the two-matroid intersection theorem and the conditional antipodal-pairs criterion. The [examples](audit.md#examples-separating-the-statements) also explain why the proof leaves the unrestricted question open.

The [common comparison criterion](proof.md#what-would-suffice-for-the-whole-conjecture) works in both directions for arbitrary deletions and links. Finding the comparison from additive augmentation alone is the open step.

Written proof with author checks. The supplementary calculations use integer arithmetic. No independent mathematical review or external refereeing.

**Lean status:** partial. [`XieXuMatroidQuotients.lean`](../../lean/Conjectures/XieXuMatroidQuotients.lean) proves the theorem without the extra ordinary matroid constraint, including the grouped-pair case, using only the standard axioms. Two published facts about Lorentzian polynomials enter as explicit hypotheses. See the [formalization scope](FORMALIZATION.md).
