# Excluding the two-higher-root mixed cap

Erdős–Gyárfás ([#296](https://github.com/1337isnot1337/solved-conjectures/issues/296)). This excludes the planar mixed-color three-short cap with real degree profile (3,4,4), where the first two real roots have the same bipartite color. It does not solve the conjecture. Direct self-audit and exact replay only; no independent review, formal verification, or priority claim.

Use [the mixed higher-degree interface audit](https://github.com/1337isnot1337/solved-conjectures/blob/e3dc6c0e911d1e6517481b731132d0c4994ca1a4/research/erdos-gyarfas-conjecture/SIX-SINGLETONS-SIX-SHORT-MIXED-HIGHER-CAPS.md). It excluded the five low-excess cases. The remaining switch profile at (A,B,C,K) is (2,4,4,2), so both B and C interleave, and total Euler excess Q is two. Here A and B have color 0 and C and the cubic cap K have color 1. The degree-loss rule gives the required A–K adjacency.

## Cap rim identity

Let d be the degree of K, s its number of switches, q the total four-edge excess of the faces at K, and N the number of real *radial* roots whose two K-fan turns both switch. Because the simple planar brace is 3-connected, faces intersect properly. At K their only overlaps are the common radial spokes of consecutive faces. The trimmed rim is a simple cycle avoiding K. Its physical length is
`L = 4d − 2s + 4q − 4N`.
Indeed sum the virtual face lengths, subtract twice each radial edge, and remove the virtual contributions at K (2s in all). At a real radial root, the two incident cap-face turns compose to the rim turn by taking their XOR. Two simultaneous switches therefore reduce the sum by four; one switch or neither makes no correction. A real rim root that is not radial already supplies the same turn in its cap face and on the rim. The expansion preserves simplicity, since the rim is a simple cycle and the real root modules are disjoint.

Here d=3 and s=2, so the forbidden physical lengths 4, 8 and 16, the positivity of L, and q<=2 force q−N=1. A real degree-four interleaver needs two bad (long or K-containing) sectors: two opposite short cap-free sectors give a physical 8-cycle by joining their length-four returns between its leaves. Both C and any real root nonadjacent to K can lie on at most one K face, because sharing two faces would violate proper intersection at the two nonadjacent vertices. Since C needs a bad sector outside the fan, q<=1. Thus q=1 and N=0, and B cannot neighbor K (an interleaving radial would contribute one to N). Exactly one virtual decagon lies in the fan and one outside.

Since B misses K and is opposite its color, B cannot occur on a *short* cap face: its interleaving switch needs a compressed square, in which opposite colors must be adjacent. Thus the unique long cap face switches at B. It cannot also switch both at A and K, or switch both at C and K: then it would compress to a square with the nonneighbor B. A uses its majority slot on A–K because N=0. However, its one switching flank must lie on the unique nonswitch K sector; otherwise that flank switches at A and K and must be the unique cap decagon, contradicting the preceding observation. Call the nonswitch K face P. If P is the long cap face, it already switches at A and B and cannot also switch at C, for that would force a compressed square with B. The other cap faces then switch at K and cannot switch at C because they are short. If P is short, it switches at A and cannot also switch at C, and the unique long cap face switches at K and B and again cannot switch at C. Either way C has no K sector and only one long sector outside, contradiction.

## Separate replay and one-higher checkpoint

The [driver](../../verify_three_short_mixed_shared.py), with [fan source](../../three_short_mixed_shared_fan.cpp), independently filters cap fans by remaining bad-sector demand. Given a K-fan, each real degree-four root still needs at least one bad sector if noninterleaving, or two if interleaving, less the switched sectors already in the K-fan. Enumerate every way to assign those remaining incidences to no more than the unused number of long faces. A pair of roots can share at most one face if nonadjacent, or two if adjacent; count shared fan faces against that capacity. No global realization is inferred from passing this necessary test. It rejects all 1,640 two-higher interfaces.

For the one-higher profile (3,4,3), the same replay leaves 15 of the earlier 23 local signatures (755 total), all with (2,4,2,4). The rim identity again gives q−N=1. If B meets K it contributes one to N, q=2, and A cannot also contribute. If B misses K, q=2 would leave no long face outside the cap fan, which would contradict B's two bad sectors; hence q=1 and N=0. In this last subcase B is on the unique long fan face, and A cannot meet K: its switched K flank would also switch at K and force that long face to be a square containing the nonneighbor B. These 15 signatures and the all-three-higher case are not closed here.

Reproduce from this directory:
```sh
g++ -std=c++17 -O3 three_short_mixed_shared_fan.cpp -o fan
python3 verify_three_short_mixed_shared.py 010
python3 verify_three_short_mixed_shared.py 011
```
