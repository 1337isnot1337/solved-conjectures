# Quadratically many unmarked edges in a booked-clique interface

**Status:** Structural partial at Bollobás–Eldridge–Catlin equality. Direct written self-audit only; no independent review, Lean certification, unrestricted resolution, or priority claim.

Keep the setup of the [unmarked-interface theorem](https://github.com/1337isnot1337/solved-conjectures/blob/71db76b14ba3254b21543679a7315a11f7770575/research/bec-unmarked-booked-interfaces.md), including its lower bound $s/3$ on each unmarked part and its light conditions. Modify its unmarked quotient, edge-count and degree tests as follows. Let q and k be positive integers with $2^{22}q^3k<s$. Require that the quotient of blue unmarked interfaces have maximum degree at most q, and that any unmarked slot have at most k unmarked neighbors in any particular other booked clique. There is no cap on interface edge count besides these conditions. If booked clique A touches another clique in this quotient, require the enlarged filler-capacity inequality
~~~math
|A|+H_A+\lceil s/1024\rceil\le s+1,
~~~
where $H_A$ is the foreign-mark charge from the connected-clique theorem. For quotient isolates use its old capacity inequality. All marked, remaining core, and buffer hypotheses are unchanged. The two graphs then pack against any red graph of maximum degree at most s.

## Select pools and prune only after the layout

Use s independent prospective filler pools of size $s+1$ from the large equitable color classes. Call a red pool pair heavy when it has at least $\delta s^2$ red edges, where $\delta=1/(2^{20}q^2k)$. The maximum heavy degree is at most $2/\delta$. Pad the blue unmarked quotient to s vertices. [Sauer–Spencer](https://doi.org/10.1016/0095-8956(78)90006-0) gives a pool layout with no heavy pair on an unmarked quotient edge: twice the product of maximum degrees is at most $4q/\delta=2^{22}q^3k<s$.

Fix the marked preimages exactly as in the connected-clique theorem. When choosing the fillers inside each fixed pool, exclude its old marked constraints, and also exclude any candidate red row x whose number of red neighbors in the **full prospective pool** of any neighboring quotient clique exceeds $s/(1024qk)$. For each one of at most q neighboring pools, the red pair is nonheavy, so fewer than $\delta s^2/(s/(1024qk))$ rows can exceed that degree bound. Taking the union excludes at most
~~~math
q\delta s^2\frac{1024qk}{s}=s/1024
~~~
additional rows. The increased capacity allowance pays for them. Every marked- and filler-based conflict already eliminated in the connected-clique theorem remains eliminated. The pruning is to the entire prospective pool, so the row property is valid regardless of which fillers its neighbors choose or what order they choose them in.

## Pack the interfaces and preserve the light rows

Use independent uniform filler permutations. At an unmarked red row, each adjacent quotient clique contributes at most $s/(1024qk)$ red neighbors. Its blue interface has at most $(s+1)k$ edges because blue degree into that clique is at most k. Each two-assignment event has denominator at least $(s/3)^2$. The row probability sum is at most
~~~math
q\frac{s}{1024qk}\frac{(s+1)k}{(s/3)^2}
=\frac{9(1+1/s)}{1024}<1/64
~~~
for large s. At an unmarked blue column, each neighboring clique contributes at most k blue neighbors and the red edge count between the selected sets is at most $\delta s^2$. Its probability sum is at most $9qk\delta<1/64$. These are the same endpoint budgets used in the [conditional light-row lemma](https://github.com/1337isnot1337/solved-conjectures/blob/71db76b14ba3254b21543679a7315a11f7770575/research/bec-unmarked-booked-interfaces.md#preserve-the-light-row-bound-after-conditioning). It produces filler bijections that avoid every unmarked collision and still give simultaneous light row bounds for the core. Its proof applies because conditioning on avoidance was controlled solely through canonical endpoint loads; no cardinality bound on a particular unmarked interface was used there. The row-specific core and full buffer arguments are unchanged.

## Exact equality with a complete bipartite interface

In the [multiple-marks equality example](https://github.com/1337isnot1337/solved-conjectures/blob/965d3725dccf305f2c32b9781fdb3072e9a275b2/research/bec-multiple-marked-slots-per-clique.md#equality-with-two-marks-in-the-same-clique), put a complete bipartite graph between two sets of $t=\lfloor s/2^{24}\rfloor$ unmarked slots in two different booked cliques. Keep the original complementary marked half-neighborhoods, and add no other cross-clique edges. Here $q=1$ and $k=t$, and $2^{22}t<s$. The two affected cliques have size asymptotic to $s/2$, so have enough slack for the pruning. Unmarked slots have total degree at most $c-1+t<s$, and marked slots still attain s. All reserve, light and buffer calculations are unchanged. For red maximum degree s the product is exactly $Ls+1$, while the new interface has $t^2$ edges, a fixed positive multiple of $s^2$ asymptotically. This rules out the earlier sparse-interface test for this prescribed decomposition, not other decompositions or packings.

## Audit and sources

The direct audit checked both endpoint sums, the fact that pruning uses neighbor pools before any other trimming, and the unchanged hypergeometric and conditional concentration steps. [Kim–Liu v1](https://arxiv.org/abs/2612.10346v1) and [Lin–Yang v1](https://arxiv.org/abs/2612.05794v1) treat fixed actual degree; Kim–Liu also give the fixed general slack result. The conjecture's full exact large-order announcement by Kun still lacks a verified written proof in this search. A supplied smooth core, local filler slack and explicit quotient and marked budgets remain. No priority claim is made.
