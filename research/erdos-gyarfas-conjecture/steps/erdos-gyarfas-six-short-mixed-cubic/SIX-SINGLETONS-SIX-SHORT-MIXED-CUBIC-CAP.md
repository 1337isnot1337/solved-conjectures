# Mixed-color cubic minimal caps

Erdős–Gyárfás ([#296](https://github.com/1337isnot1337/solved-conjectures/issues/296)). Scoped local planar exclusion under the marked-free six-short tight-leaf setup. Direct self-audit only; no independent review, formal verification, general conjecture resolution, or priority claim.

Apply the setup and degree-loss rule of [the three-short cap analysis](https://github.com/1337isnot1337/solved-conjectures/blob/6d2212b6a9c3b2435a09ab3e070cfcbe3fad0e11/research/erdos-gyarfas-conjecture/SIX-SINGLETONS-SIX-SHORT-NONPLANAR-CAPS.md). With two true cubic roots A,B on one color and C opposite, an internal double A–C is required, because not all three cubic roots can neighbor K. Relabel A,B if necessary. B must neighbor K, so K is on the color of C. Each real star expands to a length-two path with leaves a and b. In the original short star each leaf has two boundary incidences. When simplifying the internal double, the omitted member occupies the minority leaf b at each endpoint in the retained interface a,a,b. The retained member consequently uses a at both endpoints: any two physical edges sharing a leaf at exactly one end would form a physical four-cycle, and sharing at both ends would give a repeated edge. Both physical tags are restored for cycle checking. The crossed replay is an auxiliary enlarged slot test, not an additional physical interface required by the proof.

In the compressed simple 3-connected planar brace, facial boundaries are simple and meet at vertex or edge only. Each face has virtual length 2 modulo 4, computed by adding two for each switch, including virtual turns at K. Each compressed cubic star contributes two switches; K contributes zero or two. Relative to the planar cubic demand of six switches, the available four-edge excess Q is therefore zero or one. For each compatible cap signing and physical interface, the verifier considers all remaining special adjacencies and their port assignments, then the face fan centered at each special, one fan at a time, always using the same interface. The fan consists of three radial edges and even rim paths. It enumerates all plausible locations of the other special vertices and all rotations on available slots. Each fan face satisfies the local virtual length/congruence bound, and the total excess in the fan cannot exceed Q. Physical cycle checking never traverses K, but includes both physical edges of the internal double. Formal cap sectors enter only the parity and excess computations. This local test may accept unrealizable patches; rejection of every patch at one center is sufficient to reject the interface.

The extra check is the opposite side of the internal double's retained edge: if the fan already uses the whole one-unit excess, and one of its faces uses a nonswitch at **both** true cubic endpoints of that edge, then its other face switches at both. The latter has compressed length at least four, virtual length at least eight, and, by residue, at least ten. If it is outside the fan, this needs an unavailable second excess unit. If already in the fan, its excess is accounted for in the usual way. The check uses named face indices, not an independent choice of switches at the two endpoints.

The code rejects all 176 aligned and 110 crossed tested interfaces. In the aligned replay, before this extra check there were two interchangeable interface signatures, and for one up to swapping A and B the K-fan had only two shapes. With arbitrary distinct ordinary symbols u,v,w,x, and allowing renamed ordinary vertices in each row, the compressed faces are:

| Shape | Virtual 10 face | Other K-faces |
| --- | --- | --- |
| I | K-A-u-B-K | K-B-v-x-K; K-x-w-z-C-A-K |
| II | K-A-C-w-z-B-K | K-B-v-x-K; K-x-u-A-K |

In each shape the indicated face containing A–C uses nonswitches at both true endpoints. Its other incident face is outside the cap fan, and cannot fit the remaining budget. The crossed run is an additional robustness test, not a separate theorem or priority claim.

Reproduce:
```sh
g++ -std=c++17 -O3 three_short_mixed_cubic_fan.cpp -o fan
python3 verify_three_short_mixed_cubic.py 0
python3 verify_three_short_mixed_cubic.py 1
```

Mixed-color caps with degree-four real roots are not excluded by this result.
