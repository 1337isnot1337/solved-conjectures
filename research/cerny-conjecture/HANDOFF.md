# Černý conjecture handoff, 14 December 2026 UTC

Worker 8, batch afeee1e96e, [issue 2484](https://github.com/1337isnot1337/solved-conjectures/issues/2484), [ProofAtlas rank 270](https://www.proofatlas.ai/open-problems/#problem-cerny-conjecture-on-shortest-reset-words-of-synchronizing-automata). **Partial work. Claim released.** For every complete deterministic $n$-state automaton admitting a word of rank one, is there such a word of length at most $(n-1)^2$? See [Volkov](https://arxiv.org/html/2508.15655) and the source screen in the issue.

The [two-position proof](TWO-POSITIONS.md) gives the bound for a connected system of single transpositions and directed three-cycles with any singular letter. Commit 39c936d3f passed scoped Markdown, GitHub math rendering and whitespace checks. The path example there also obstructs a proposed short averaging step. Longer cycles can preserve the cyclic separation of two tokens.

Below is the additional **unreviewed argument** at shutdown. It concerns a cycle $a$ of length $m=n-1\ge 2$ on residues modulo $m$, fixing $\infty$, a transposition $b$ exchanging $\infty$ and 0, and a singular letter $c$. Other letters may be ignored. This configuration is relevant to [obstructions to a uniform directed extension radius](https://mathematics.distributed.systems/problems/open-cerny-synchronizing-automata.html). No independent review, computational proof check, Lean or separate novelty determination for this subcase.

## Preimage calculation

For a nonempty proper set $S$, let $T=S$ if $\infty\notin S$ and $T=Q\setminus S$ otherwise. Use the imbalance vector of $c$ (indegree minus one), negated in the latter case. Write $U$ for its entry at $\infty$ and $v_i$ for the entry at residue $-i$. Thus $\sum_i v_i=-U$. For a permutation word $w$, the gain $|S(cw)^{-1}|-|S|$ is the sum of signed entries carried into $T$ by $w$. Words act from left to right. Put $k=|T|$ and $j_0=\min T$ in the representatives from 0 through $m-1$.

For $w=a^s$ the gain is $g_s=\sum_{j\in T}v_{s-j}$ with indices modulo $m$. Its sum over a period is $-kU$. A positive gain here costs at most $m$ letters including $c$. Otherwise put $h_s=-g_s\ge 0$, so $U\ge 0$.

If $U>0$, a gain is available within $m+1$ letters. Otherwise, inserting $b$ after $i$ rotations and before $j$ rotations, where $j\in T$ and $i+j\le m-1$, gives

```math
h_{i+j}\ge U-v_i.
```

Take $`I=\{m-1-j:j\in T\}`$. Summing for $i\in I$ with the fixed suffix $j_0$ gives

```math
kU\ge\sum_{i\in I} h_{i+j_0}\ge kU+h_{m-1}.
```

Thus $h_{m-1}=0$. But taking each $i\in I$ with suffix $m-1-i$ forces $v_i\ge U$ throughout $I$, contrary to $\sum_{i\in I}v_i=0$.

If $U=0$, all $g_s=0$. A gain is available within $m+2$ letters. Indeed, absence of a single-swap gain with suffix $j_0$ gives $v_i\ge0$ for $0\le i\le M=m-1-j_0$. All entries on $I$ therefore vanish, including $v_M$. For any $i\le M$ outside $I$, use

```math
w=a^i b a^{M-i} b a^{j_0}.
```

The entry $v_i$ previously ending outside $T$ now ends at $j_0$, and the entry $v_M=0$ is displaced to $\infty$. Its gain is $v_i$. If all these gains vanish then $v$ is supported in the last $j_0$ indices. This is impossible since the product of the two polynomials with coefficients $v_i$ and $\mathbf 1_T(j)$ has all exponents between $m$ and $2m-2$, so its zero cyclic convolution implies the product itself vanishes. Both factors are nonzero as $c$ is singular and $T$ is nonempty.

## Paying for the extra letter when c has rank n minus one

Start with a singleton at the duplicated image of $c$ and take its preimage under $c$ at cost one. Each extension then adds exactly one state. We have budget $m+1$ at each size from 2 through $m$, since $1+(m-1)(m+1)=m^2$.

Only $U=0$ with all $g_s=0$ needs attention. In this case $v$ has one positive entry at index $x$ and one negative entry at $y$. The set $T$ is periodic modulo $g=\gcd(m,x-y)$, since the two entries always arrive together in $T$ or together outside. The two indices exchange roles according to whether $S$ contains $\infty$. The unordered pair and $g$ are fixed by $c$.

If $T$ is the whole cycle then $ca^y b$ works within budget. Otherwise $j_0\le g-1$. If $y\le m-1-g$ then $ca^y b a^{j_0}$ gives a gain at cost at most $m$, saving one. At most one of the two indices lies in the last $g$ positions since they are distinct and congruent modulo $g$. Hence only one choice of membership of $\infty$ can need the extra letter.

Write $L=m/g\ge 2$. For a proper nonempty periodic $T$, its size is a positive multiple of $L$ below $m$. For each fixed choice of membership of $\infty$ there are at most $g-1$ such sizes of $S$. Among the $m-2$ sizes from 2 through $m-1$, at most $g-1$ can incur the extra letter. Every other size in that range saves at least one, either by a pure rotation or the preceding single swap. Since $2(g-1)\le m-2$, the budget holds.

## Remaining gap

For arbitrary rank the one-step bound can cost $n+1$ and there is no established count of how often this happens. The two-entry periodicity argument no longer applies. The next step would be to bound the exceptional sizes for a general zero-sum signed vector with zero cyclic convolution, accounting also for gains larger than one. Even a complete treatment of that step would still require removing the cycle and transposition hypotheses to resolve rank 270. No general solution or main publication claimed.
