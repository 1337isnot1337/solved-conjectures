# Thick seams in the first five-port module and its ordinary continuations

**Erdős–Gyárfás ([#296](https://github.com/1337isnot1337/solved-conjectures/issues/296)).** Self-audited structural partial with exact local path replay. No independent review, priority claim, or conjecture resolution.

For the first nonordinary five-port module and all four [ordinary-ended continuations](TWO-ONE-ONE-ONE-ONE-NONORDINARY-CONTINUATIONS.md), a triple to a remaining short star is impossible under absence of physical 4-, 8-, and 16-cycles. This removes the thick-seam assumption from those cases.

Four copies cannot join a five-port module to a degree-four short root: after simplifying, that short root would have degree one. A connected matching-covered graph with a degree-one vertex is just its forced edge (all other incidences at the mate would be unmatchable), whereas here at least the exceptional and both remaining short roots are distinct. A genuine thick seam is thus a triple. It uses three of five module ports and the two leaf capacities at the target short star, so its assignments consist of a two-to-one leaf choice. A repeated literal physical incidence is not permitted. The [local replay](../../verify_21111_nonordinary_triples.py) tries every distinct assignment, stopping on a physical square, 8-cycle or 16-cycle inside the sewn module when one is present.

For AW, BT, AW+TX and BT+WX, respectively 15, 7, 15 and 15 distinct assignments are possible and all are excluded inside the sewn module. For the original five-port module with A,B,T,W,W, 15 assignments are possible, of which just two survive. Number the target short leaves so that the two-tag leaf is 0 in each survivor:

1. A,W go to leaf 0 and T to leaf 1; remaining old sites B,W.
2. B,T go to leaf 0 and W to leaf 1; remaining old sites A,W.

In each, simplify the triple to one copy (the effective tags agree), and bicontract the now degree-two target short root into the original module and its next neighbor Z, which is ordinary. To see ordinariness, the two genuine short-root colors are opposite the module's color by degree balance (excess two at the module and one at each short root). The last external spoke of the sewn short star ends in the same color as the module, so cannot go to the remaining short star's leaf; it cannot go to that star's center, which has no spare incidence. It also cannot return to the module, as a fourth tag was excluded. After absorbing Z the new root has two remaining old ports and two at Z. All other incidences and signs are literal except the local labels at this root and the last short root. The same color reasoning shows that any secondary ordinary double at a five-port module, before or after either ordinary continuation, has an ordinary third neighbor: its color is the module's and both real short leaves are opposite. Thus these ordinary-ended continuations exhaust subsequent ordinary doubles of the first five-port family.

The replay gives the following physical returns at the new four-port root, also checking internal complements for the signing:

| Survivor | Old sites | Old pair lengths | First site to Z | W to Z |
| --- | --- | --- | --- | --- |
| 1 | B,W | 4,6,8,10 | 6,8,10 | 4,6,8,10,12 |
| 2 | A,W | 4,6,8,10 | 6,8,10 | 2,6,10 |

The same-site Z,Z return is zero. Every distinct-site pair offers length two or six, so none can double an ordinary neighbor. The old-site pair in each case has both four and six, so cannot be a legal pair of tags to the last short star (same leaf uses six to give eight, opposite leaf uses four to give eight). Thus any possible triple to that star contains the forbidden old-site pair or Z,Z, the latter forbidden by a repeated literal edge or a physical square. The [two-root avoidance theorem](https://github.com/1337isnot1337/solved-conjectures/blob/6fafc8cffba4c58f61183da7628eb85e0f1ea8d2/research/erdos-gyarfas-conjecture/SIX-DEFECT-THREE-PLUS-THREE.md) applies, giving an unchanged 4- or 8-cycle avoiding both root modules.

Together with the [clean terminal proof](TWO-ONE-ONE-ONE-ONE-NONORDINARY-TERMINALS.md), this fully excludes the first nonordinary stem (where the first shared ordinary neighbor reaches a remaining real short leaf). It does not yet treat an initial ordinary stem whose **next** shared neighbor reaches a remaining short leaf; that produces a different five-port module.
