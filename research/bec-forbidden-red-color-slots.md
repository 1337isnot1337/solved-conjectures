# Red-side forbidden slots remove the blue pinning-column condition

**Status:** Proved structural partial of Bollobás–Eldridge–Catlin (BEC). Direct written audit only; no independent review, Lean certification, or priority claim. The unrestricted conjecture remains open.

Use the [pinned unequal-superblock diagram](https://github.com/1337isnot1337/solved-conjectures/blob/256e00c219d52b4f361fb6400715b83ccefae445/research/bec-pinned-narrow-palette-strata.md), allowing unequal blue pieces. Every blue piece uses its own full independent permutation, with sizes between $p\ge2$ and $B$; in particular there is no condition on any blue interior. Retain the red definitions $L,K,H,P,a,r,f,g$, and blue internal and external degree bounds $b,d$ from that argument. Let $t$ bound the number of pinned neighbors in other columns at each pinned red vertex. Assume pinned red vertices sharing a column are independent in red; there is no such restriction between columns.

For each mobile palette stratum, make a forbidden-position matrix. A position consisting of one local color and one available target column is forbidden precisely when some vertex of that mobile color has a red neighbor pinned in that column. Suppose each row and each column of every such matrix contains at most $F$ forbidden entries. With $T=ad+rb+rd$, the following condition suffices:
```math
\frac{16(K+1)LBT}{P^2p^2}
+\frac{8(\max\{Kf,Hg\}+Hg)Bd}{Pp^2}
+\frac{8Btd}{p^2}
+\frac{8F}P\le\frac12.
```
This replaces a blue sparse cut or independent blue pinning column by a two-sided sparsity condition on red color slots. It permits the blue pinning columns to be complete graphs, where a method requiring two internally anticomplete nonempty pools would not apply.

## Proof

Work in the original unconditioned product of all mobile red permutations and full blue permutations. Do not condition on satisfying a forbidden-position matrix and then continue to use unconditioned collision probabilities. Instead, combine the following two kinds of events in one lopsided local lemma:

1. For every forbidden entry, the singleton event that its assignment occurs.
2. All compatible red–blue collisions with no pin, and all compatible collisions touching a pin whose blue edge is external.

If all singleton events are avoided, a red edge with one pinned endpoint cannot have both red endpoints in the pinned endpoint's column. If it has two pinned endpoints, the independence condition in each column already gives the same exclusion. Therefore a collision involving a pin has an external blue edge, and avoiding the listed events suffices for packing.

The [canonical product coupling](https://github.com/1337isnot1337/solved-conjectures/blob/536b2046a69aae390d7481f5e45ec2df8692d24a/research/bec-orthogonal-two-sided-clusters.md#local-lemma) applies simultaneously to singleton events and the events specifying multiple assignments, with adjacency by a shared permutation endpoint. Give each event weight twice its probability. The weight of all singletons at a red domain or range endpoint is at most $2F/P$; there are no blue endpoint contributions from them.

The no-pin collision endpoint bounds are $4KLBT/(P^2p^2)$ for red and $4LBT/(P^2p^2)$ for blue, as in the unequal-piece count. For mixed collisions the blue edge is external, so the probability is at most $1/(Pp^2)$ and one uses external degree $d$ throughout. The respective red and blue endpoint weights are at most $`2\max\{Kf,Hg\}Bd/(Pp^2)`$ and $2HgBd/(Pp^2)$: a fixed red domain endpoint gives at most $Kf$ choices of mobile vertex and pinned neighbor, followed by at most $Bd$ blue edges incident to the pinned column; a fixed red range endpoint gives at most $Bd$ oriented blue edges out of the target column and at most $Hg$ pin-and-neighbor choices in the other column. For a blue domain endpoint the same two orientations cost at most $2dHg\le BdHg$. At a blue range endpoint the slot either fixes one pin, or allows at most $Hg$ pin-and-neighbor choices after choosing the oriented blue edge. With two pins, the columns differ, the events specify only their blue assignments, and the blue endpoint weight is at most $2Btd/p^2$. There are at most four red and four blue endpoints per event. The displayed gate bounds its total neighboring weight by one half; the product of one minus the neighboring weights is at least one half. The lopsided local lemma proves the claim.

## Exact-threshold regime and why the row and column conditions differ

Take $L=s+2$, both actual maximum degrees at most $s$, $K,H$ bounded, and $P,p,B$ within fixed positive constant factors of $s$. For sufficiently small linear $r,d$ and sufficiently small $F/P$, the gate is satisfied using the full bound $s$ for $f,g,t$. In particular a pin may have $s$ mobile neighbors: its influence in any one stratum can be small if those neighbors are spread across many red blocks. Independently, one mobile color must not meet pins in too many distinct columns. For instance, if each mobile vertex has at most one pinned neighbor, the forbidden count for a mobile color is at most $K$, while the forbidden count per column still depends on how many colors in the given stratum its pins reach. The hypotheses track both directions, not just average degree. Equality in BEC's degree product is allowed when both degree maxima are attained.

The equal-color Hall obstruction from the [superblock note](https://github.com/1337isnot1337/solved-conjectures/blob/a1dea7c772c21062047ec692175e0c225f49911d/research/bec-equitable-superblocks-and-grid-obstruction.md#three-hubs-rule-out-the-original-transversal-requirement) warns against assuming a general bounded-density palette certificate. This theorem assumes one rather than obtaining it from the BEC degree-product gate. The local lemma follows [Lu–Székely](https://people.math.sc.edu/lu/papers/randinj.pdf); the prior-resolution scope remains [Kim–Liu](https://arxiv.org/abs/2612.10346v1), [Lin–Yang](https://arxiv.org/abs/2612.05794v1), and the [recorded Kun announcement qualification](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7649945044).
