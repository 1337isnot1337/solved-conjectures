# Slotwise reverse peeling for exceptional blue buffer sets

**Status:** Written structural partial for Bollobás–Eldridge–Catlin at the exact degree-product threshold. Direct author-side audit only. No independent mathematical review, formal verification, priority claim, or unrestricted resolution.

## The replacement condition

Retain the uniform-reserve smooth-core and width hypotheses and all the ordinary-block hypotheses in the [exceptional support booking theorem](https://github.com/1337isnot1337/solved-conjectures/blob/2f9058abd163b2f6fc0011d2b304668c57db24f9/research/bec-buffer-exceptional-support-booking.md). Let $E$ be the union of the designated exceptional slots, $N=Lh$ the full reserve order, and $T$ the uniform reserve-neighbor bound. No partition of $E$ is needed. For $x\in E$ write $r(x)=|N_B(x)\cap U|$ for its blue degree into the core.

Replace the exceptional-block support inequalities by the following condition: every nonempty subset $X$ of $E$ has an $x\in X$ for which
~~~math
|X|+T\bigl(r(x)+d_{B[X]}(x)\bigr)\le N.
~~~
Then the graphs pack. The ordinary bounds $`e_*`$ and $d_E$ still measure edges out of individual exceptional slots and into the full exceptional set, respectively. In particular, it suffices that $|E|+Tk\le N$ if the graph on $E$, with the weight $r(x)$ on each vertex, admits a peeling order in which each deleted vertex has its current degree plus its weight at most $k$.

## Proof

Choose the reserve $Z$ and freeze the core packing as in the support booking theorem. Keep the simultaneous row bound into the ordinary blocks. All red vertices, including red preimages of the core slots, have at most $T$ red neighbors in $Z$.

Peel $E$ by the displayed test, using the current set $X$ at each deletion. Assign the red preimages in reverse peeling order. When the recorded $x$ is reached, precisely the other $|X|-1$ slots of its recorded set have been assigned. Exclude their preimages to preserve injectivity. To avoid conflicts, also exclude the reserve-neighbors of the preimages of the $r(x)$ adjacent core slots and of the $d_{B[X]}(x)$ already assigned adjacent exceptional slots. There are at most $|X|-1+T(r(x)+d_{B[X]}(x))$ forbidden preimages. This is at most $N-1$, even if all the exclusions are disjoint. Choose any remaining red vertex. Each edge incident entirely to assigned slots is handled when its last endpoint is placed.

Apply the ordinary reserve coloring and block permutation argument to $Z$ minus the booked preimages. It uses only the inherited reserve-degree bound, the size of the remainder, and the same row and column counts. Specifically, an ordinary red vertex has at most $T$ neighbors among the exceptional preimages. All their fixed images have at most $`e_*`$ neighbors in any particular ordinary block. Regardless of their choice, the ordinary partition ensures that every preimage of a fixed slot has at most $t$ red neighbors in an ordinary class. Thus the counts remain $`C+Te_*`$ and $t(b+d_E)$ for the two directions, with no change to ordinary-to-ordinary events. This completes the packing.

## Separation at exact BEC equality

Take $L=s+2$ and an admissible width $h$ of order $\sqrt{s}\log s$ with a sufficiently large fixed multiplier. Hence $T/h$ tends to one and $T=o(s)$. Partition the blue reserve into $M=\lceil8T\rceil$ blocks with sizes $q$ or $q+1$, differing by at most one, so $q/s$ tends to $1/8$. Mark $T$ blocks exceptional and make each of them a clique. For each exceptional block use two fresh core clusters; this is possible since $2T=o(L)$. Choose three mutually disjoint sets of $\lfloor s/2\rfloor$ core slots from their union. This fits since $2(s-h)>3\lfloor s/2\rfloor$ for large $s$. Split the exceptional block into three nonempty groups and attach each group completely to just its own set. Put no blue edges between buffer blocks and no core edges into ordinary blocks.

Each exceptional slot has core degree $\lfloor s/2\rfloor$ and exceptional degree at most $q$. Thus $|E|+T(\lfloor s/2\rfloor+q)$ is at most $(3/4+o(1))N$. In contrast, using the designated blocks in the preceding theorem fails its support condition even for the first one, since its core support has order $3\lfloor s/2\rfloor$ and the corresponding support charge alone exceeds $N$. This is a separation of the two stated certificates for this designation, not a claim that the prior theorem fails for every possible partition.

The ordinary load is zero. For the ordinary partition condition take $K=\lfloor T/(12\log s)\rfloor$ groups of counts differing by at most one and $t=\lceil3T/K\rceil$. Their counts are at least $7T/K-1$, and their capacity fractions are at most $1.1/K$ for large $s$ because the block sizes and group counts are balanced. The required expression is at most $(1.1(e-1)+1/2)T/K$, which is less than $3T/K$. No adjustment to the ordinary proof is needed.

Omit core-interior edges at the support slots. Elsewhere one can give a single vertex of a full core clique $h+1$ additional neighbors in distinct other core clusters, using unmarked slots. This sets its degree to $s$, leaves the per-pair core cap at one, and satisfies the smooth core bound for any fixed positive admissible $\eta$ at large $s$. Every exceptional slot has blue degree below $s$, as do the support slots. For red maximum degree $s$, the product is exactly $(s+1)^2=Ls+1$. In particular, the example is not in the fixed-slack or fixed-one-degree regimes proved by [Kim–Liu v1](https://arxiv.org/abs/2612.10346v1); compare also the fixed-degree result of [Lin–Yang v1](https://arxiv.org/abs/2612.05794v1). The prior campaign found Kun's large-order announcement but no checkable full written proof.

## Audit and next gate

The new count charges red exclusions per assigned slot, and charges blue edges inside the exceptional set only when the later endpoint is booked. No red adjacency assumption on the booked set is needed. The audit checked the reverse-order convention, the single unit of capacity left at equality in the peeling test, the unchanged ordinary event bounds after deleting arbitrary booked vertices, and the actual degree product in the separation. This is a structural partial with an externally given smooth core; unrestricted BEC and the problem of finding such a core in general remain open. Priority for the scoped lemma is not claimed.
