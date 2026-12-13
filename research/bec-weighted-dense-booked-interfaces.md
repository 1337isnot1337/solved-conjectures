# Interface-specific thresholds for dense booked-clique edges

**Status:** Structural partial at Bollobás–Eldridge–Catlin equality. Direct written self-audit only; no independent review, Lean certification, unrestricted resolution, or priority claim.

Use the [mixed sparse–dense theorem](https://github.com/1337isnot1337/solved-conjectures/blob/312131bb5a6acd2add065745550c069ba1855465/research/bec-mixed-sparse-dense-booked-interfaces.md) except replace its uniform dense-interface conditions and its pruning charge by the following weighted conditions. Give each nonempty dense interface e its own threshold $0<\delta_e\le1$. Let $M_e$ be its unmarked edge count and $d_e(y)$ its unmarked degree at blue slot y. Require:

- Each booked clique A has $\sum_{e\ni A}1/\delta_e\le s/256$, summing only over dense interfaces.
- At every unmarked slot y, $\sum_e\delta_e d_e(y)\le1/4096$, summing only over dense interfaces through y.
- The capacity inequality is $|A|+H_A+F_A\le s+1$, with
```math
F_A=\left\lceil2048\left(\sum_{e\ni A}\sqrt{\delta_e M_e}\right)^2\right\rceil
```
  for its dense interfaces. Empty sums give zero.

There is no separate maximum dense quotient degree. The remaining structural hypotheses, including the sparse-interface ones, are unchanged. The graphs pack against every red graph of maximum degree at most s.

## Place the prospective filler pools

As before, an interface e may not receive a red prospective pool pair with at least $\delta_e s^2$ red edges. The heavy graph at this threshold has maximum degree at most $2/\delta_e$. Let $W=\max_A\sum_{e\ni A}1/\delta_e$. For a fixed red row in the layout, each dense interface contributes at most $4/\delta_e$ canonical events (two directions and at most $2/\delta_e$ heavy partners). The sum over interfaces is at most $2sW$ because each interface is incident at two quotient vertices. For a fixed blue column, the dense interfaces incident there contribute at most $2s/\delta_e$ events each, by counting oriented heavy edges, so the same bound $2sW$ holds. The probabilities have denominator $s(s-1)$. Their sum at either endpoint is therefore at most $2W/(s-1)$, no more than the dense allowance in the mixed theorem. Combine with the same sparse event family, then condition on avoiding both; the total load is below $1/64$ and the previous sparse simultaneous-moment bound still applies. The same layout thus gives all sparse column bounds while ensuring each dense pair has fewer than its own $\delta_e s^2$ red edges.

## Spend row budgets in proportion to the interface scale

If A has dense interfaces, allocate a row allowance
```math
\beta_{A,e}=\frac{\sqrt{\delta_e M_e}}
 {2048\sum_{f\ni A}\sqrt{\delta_f M_f}}
```
to each dense interface e through A. In A's prospective pool, forbid any red row whose number of red neighbors in the *whole* prospective pool for the other end of e exceeds $\beta_{A,e}s^2/M_e$. Fewer than $\delta_e M_e/\beta_{A,e}$ rows are excluded by this interface. The sum of those bounds is exactly the expression inside the ceiling for $F_A$. The capacity inequality therefore pays for all pruning alongside the old charges for marked endpoints. The chosen fillers in each pool still satisfy all row tests after any later thinning of the others.

The dense contribution to an unmarked red endpoint's bad-event probability sum is at most $9\sum_{e\ni A}\beta_{A,e}=9/2048$, by the unmarked size bound $s/3$. Its dense contribution at a blue slot y is at most $9\sum_e\delta_e d_e(y)\le9/4096$. Both fit the previous mixed-interface budget. The filler permutations now pack the interfaces and preserve the light rows by the same conditional canonical lemma; the marked, core, and buffer steps are unchanged.

## Exact equality with a growing dense quotient

Start with the [growing sparse-star example](https://github.com/1337isnot1337/solved-conjectures/blob/9d186ea56737748c56affdd5c81887c275673f6a/research/bec-growing-unmarked-booked-degree.md#equality-with-growing-unmarked-degree), using its $h\sim s/8$, but use the smaller sparse cap from the mixed theorem (its one edge per pair already fits). Take additional booked cliques from the buffer: one center and one large leaf of order $s-t+1$, where $t=\lfloor s/2^{24}\rfloor$, and $j=\lfloor s^{1/4}\rfloor$ smaller leaves of order $s-v+1$, where $v=\lfloor s^{3/5}\rfloor$. Give them no marks. Join the center to the large leaf by a complete bipartite interface with t slots on each side. For each smaller leaf, join a fresh v-slot set in the center to v slots of that leaf, also completely. All these center sets are disjoint, since $t+jv<s-t+1$ for large s. These are the only dense interfaces.

Take $\delta_e=512/s$ for the large interface and $\delta_e=512j/s$ for each medium interface. The center has reciprocal sum exactly $s/256$; each leaf fits this bound as well. Each blue slot in the dense region participates in at most one dense interface. Its weighted degree is at most $512t/s$ or $512jv/s$, both below $1/4096$ for large s. At the center the large interface contributes $`\sqrt{512/s}\,t`$ to the square-root sum and the others contribute $`j\sqrt{512j/s}\,v=O(s^{19/40})=o(\sqrt{s})`$. Therefore $F_A/t$ at the center tends to $1/16$, below its slack relative to $s+1$. The large leaf has the same or smaller charge, and each smaller leaf has charge $O(s^{9/20})=o(v)$. The new bookings use $O(s^{5/4})=o(s^2)$ of the existing buffer, which preserves its width and load bounds and the overall cap on booked cliques.

Each selected slot on the large interface has blue degree s. Slots on the medium interfaces in the center have degree at most s because $v<t$ for large s, and selected leaf slots have degree s. The old marked slots also retain degree s. With red maximum degree s this gives product $Ls+1$. The new dense quotient has degree of order $s^{1/4}$, contains an interface with quadratically many edges, and also contains medium interfaces of order $s^{6/5}$ edges, too many to move them into the sparse family. The previous uniform dense threshold tied to the maximum dense degree cannot accommodate the large interface in this prescribed booking. This is not a nonpacking example.

## Audit and source limits

Checked the nonuniform canonical event counts at both layout endpoints, the per-clique choice of row allowances, and the exact-threshold family with disjoint center sets. [Kim–Liu v1](https://arxiv.org/abs/2612.10346v1) and [Lin–Yang v1](https://arxiv.org/abs/2612.05794v1) handle fixed actual degree; Kim–Liu also give general fixed slack. A written proof of Kun's large-order exact announcement was not verified. The supplied smooth core and quantitative weighted budgets remain real restrictions. No priority claim is made.
