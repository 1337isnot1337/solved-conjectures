# Mixed-color minimal caps: low-excess higher-degree interface check

Erdős–Gyárfás ([#296](https://github.com/1337isnot1337/solved-conjectures/issues/296)). Partial structural profile reduction only. No independent review or priority claim.

Using the same face fan verifier as [the mixed cubic cap](SIX-SINGLETONS-SIX-SHORT-MIXED-CUBIC-CAP.md), with A,B on one color and C opposite, the two degree-four patterns (0,1,0) and (0,1,1) give 755 and 1,640 tested interfaces respectively. The all-degree-four pattern has not been certified. The first leaves 23 local signatures with only switch profile (2,4,2,4). The second initially leaves 57 local signatures: five with (2,2,4,2) and 52 with (2,4,4,2); the former five are excluded below. Signatures are local requests to the planar fans, not examples of graphs.

For (0,1,1) and (2,2,4,2), the capped bipartite colors are (0,0,1,1) for A,B,C,K and there is a unique virtual decagon (Q=1). In the five local signatures, A's majority spoke connects to the minority slot of cubic K; B does not neighbor K. The degree-four interleaver C needs two distinct bad sectors, where bad means long or through K: otherwise two opposite short cap-free squares make a physical 8-cycle. At most one face meets both C and K, since they have the same bipartite color and proper face intersection forbids two faces sharing two nonadjacent vertices. Hence the unique virtual decagon switches at C. The degree-four noninterleaver B needs at least one of its opposite switching sectors bad by the same short-cycle argument. Since B is not adjacent to K, a compressed square through B and K is impossible (their colors are opposite); a common short hexagon has no switch at B. Hence the unique virtual decagon switches at B. Finally one side of A–K switches at both A and K (the spoke is at A's majority leaf but K's minority slot). This side must also be the unique decagon. Thus that face would have four switches A,B,C,K, whereas even a four-edge compressed face with four switches has virtual length twelve, contradiction.

What remains: the 23 and 52 high-switch signatures above and the all-degree-four case. Reproduce the interface checks from this directory with the cubic-cap C++ source:
```sh
g++ -std=c++17 -O3 three_short_mixed_cubic_fan.cpp -o fan
python3 verify_three_short_mixed_higher.py 010
python3 verify_three_short_mixed_higher.py 011
```
