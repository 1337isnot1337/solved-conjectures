# Exterior-return cycle intervals with short-ear collision budget

Erdős–Gyárfás research follow-up to [the defect-charged interval](NEAR-SATURATED-ARM-DEFECT-INTERVALS.md). Exact conditional transfer lemma; no solution, independent review, or priority claim. As there, take a finite simple cubic bipartite graph and a minimum conformal odd K₃,₃ subdivision H with a fixed perfect matching M outside it. Work in a graph without 4- or 8-cycles. A short ear is an alternating three-edge path through one edge of M. By the near-saturation lemma, all short same-arm ears of any one arm are mutually disjoint, have span three, and their start gaps are two or at least four.

## A bound for an actual exterior return

Let P be the segment between positions u<v of one arm, of length p=v−u. Let W be any simple u–v path of length t whose internal vertices are outside H, and require W and P to have no common edge (so P together with W is a simple cycle). Do not assume W alternates, can be extended to a matching, or is disjoint from the short ears. Count only short same-arm ears whose endpoints are strictly inside P. Let m be their number and r their number of maximal gap-two runs, with r=0 when m=0.

Every counted ear block meeting W lies wholly on W as a matching edge. In fact, a vertex of such a block has its ear's boundary edge to an internal point of P, the edge of M, and one remaining edge. W cannot use the boundary edge, because its only H vertices are u and v. Since it must use two edges at the block vertex, it uses the matching edge. The blocks are pairwise disjoint. Therefore at most B=floor((t−1)/2) eligible short ears are lost by deleting every ear meeting W.

In a run of q ears, the zigzag replaces the old segment by simple paths with every even gain through 2(q−1). Distinct maximal runs have disjoint arm intervals as well as disjoint blocks. If an ear is deleted, the total number of remaining runs increases by at most one and the ear count decreases by one. Thus the available maximum gain decreases by at most four per deletion. Once the meeting ears are deleted, the zigzag paths are disjoint from W except at u,v. The graph contains an actual simple cycle of every even length between p+t and
```text
p+t + max(0, 2(m−r)−4 floor((t−1)/2)).
```
With observed surviving counts m′,r′, use the exact constructive upper endpoint p+t+2(m′−r′). Both return types carry the same proof: in a bipartite graph p and t have the same parity. No parity, length equality, or independence of untested routes is substituted for physical disjointness.

The block budget extends verbatim to any pre-existing simple cycle C and any collection of disjoint decorated same-arm segments of C∩H, provided the counted ears in different segments have disjoint blocks and neither of their ports is an attachment of C outside those segments. Every external vertex of C meeting one of the packs then forces its matching partner onto C, and each removed ear costs at most four. The universal budget is at most half the number of exterior vertices of C, rounded down. One can keep independent per-excursion budgets when the excursions are known explicitly.

## Bound using only an arm's defect

Suppose the arm has odd length w=2k+3, total short-ear count k−d, and p≥5. Count eligible starts in [u+1,v−4]. The excluded starts on the left and right lie in [1,u] and [v−3,w−4], so their total count is at most ceil(u/2)+ceil((w−v)/2) by separation. If p is even these two arguments of the ceilings have opposite parity and the sum is (w−p+1)/2; if p is odd the sum is at most (w−p+2)/2. Consequently m is at least (p−4)/2−d for even p and (p−5)/2−d for odd p. Restriction to an interval does not increase the number of runs, which is at most d+1 for the whole arm. Thus a purely numerical lower bound on the maximum gain is
```text
max(0, p−6−(p mod 2)−4d−4 floor((t−1)/2)).
```

In particular suppose a two-edge exterior return connects two same-color ports of one arm and let p be their positive even separation. Let P₂ be the greatest power of two at most p. If there is no dyadic cycle, necessarily
```text
p ≤ P₂ + 2d.
```
For p=2 the return closes a 4-cycle; for p=4 the inequality is automatic. Otherwise p≥6 and the preceding window reaches at least 2p−4−4d. If p+2 is itself a power of two we are done. If not, then p+2<2P₂ and a dyadic-free graph must have 2p−4−4d<2P₂, which is exactly the asserted weak inequality after taking account of even p. Also neither of these same-color ports can be covered by a short same-arm ear: the common exterior neighbor would extend that ear's matching edge to the other port, creating an overlapping short same-arm ear. This contradicts span-three minimality or the all-ear disjointness lemma.

For example, on an arm of length 25 with its standard odd starts except 19, the even positions 2 and 22 have separation 20. A length-two return would make an old 22-cycle, but its interior segment contains starts 3,5,…,17, giving every gain up to 14 with no ear lost (B=0). In particular 32 is forced. The example illustrates a length gain, not a claim that the whole witness can occur in a counterexample.

## Attribution and limitation

The one-run zigzag, same-arm minimum-core comparison and defect estimate use [the earlier interval and surgery checkpoints](https://github.com/1337isnot1337/solved-conjectures/commit/387d8a2d25055e21754e0586431b3c41c4abc4bf). The broader admissible-path/changing-length method is standard in cycle-length work; see [Gao–Huo–Liu–Ma](https://par.nsf.gov/servlets/purl/10219091), [Liu–Ma](https://arxiv.org/abs/1508.07912) and [Montgomery's survey](https://ems.press/content/serial-article-files/52107). They do not by those general estimates give this exact transfer on an already specified cubic matching core and overlapping return. No priority claim. This step controls the damage from an actual return. It does not ensure a short enough return between the right ports, nor dispose of high-defect arms.

## Reproduction

Run `python3 verify_exterior_return_intervals.py`. The replay constructs cycles in 5,000 small segment-and-return graphs (2,741 with real matching-block collisions), plus the explicit 32-cycle fixture, and checks actual edge membership and vertex distinctness in the advertised intervals. The fixture graphs are subcubic local pictures, not minimum-degree-three counterexamples. The proof above is the unbounded statement; the replay is a check of its construction.
