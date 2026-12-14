# Audit: the port-free Pfaffian barrier and theta crossing

**Status:** Written structural partial for [Erdős–Gyárfás](https://www.erdosproblems.com/64), tracked in [#296](https://github.com/1337isnot1337/solved-conjectures/issues/296). No independent review, Lean verification, priority claim, or resolution.

The [Pfaffian barrier](PORT-FREE-PFAFFIAN-BARRIER.md) is for suppressions that are simple and have at most three marks in the cubic bipartite vertex-minimum framework. Failure of port-free conformality forces a non-Pfaffian suppression. With two contacts on two chains it forces a 3-connected suppression and two marks on independent paths of every conformal odd subdivision of $K_{3,3}$. The resulting theta has a common odd residue. The [theta crossing gate](UNMARKED-THETA-CROSS-EARS.md) identifies an unmarked ear configuration sufficient for a port-free conformal four-divisible cycle, but the actual ear configuration is not proved to exist. Neither statement forces a power of two.

Prior inputs: [Funk, Jackson, Labbate and Sheehan](https://webspace.maths.qmul.ac.uk/b.jackson/detext.pdf) for sign switching, the decomposition cactus, and the restriction on cubic Pfaffian signs; [Little's characterization](https://www.kurims.kyoto-u.ac.jp/EMIS/journals/Annals/150_3/seymour.pdf#page=3) for the conformal odd subdivision. They are not presented as new discoveries. Comparison with [Ducoffe–Dumitru](https://arxiv.org/abs/2609.28594), [Tranquilli](https://arxiv.org/abs/2608.02675), and [MathLab/Fang](https://hexagonmath.org/pdf/2612.01080v1) did not establish an exact prior general resolution or priority for these reductions.

Direct self-audit checks the marked cut transfer, SCC sign potentials, terminal replacement, and matching in the crossed theta. The finite basal-graph replay is:

```sh
python3 results/erdos-gyarfas-abelian-covers/verify_port_free_pfaffian_barrier.py
```

It verifies that the 21 Heawood 8-cycles include one avoiding any three specified edges, and checks the parity pattern of the theta after two marked branches. It is supplemental, not a search over orders of the original problem. Research sources: [`468ae73`](https://github.com/1337isnot1337/solved-conjectures/commit/468ae7371a7190e0a976f4ea365d87a55651723e) and [`8d15921`](https://github.com/1337isnot1337/solved-conjectures/commit/8d159215e18e5d726fac1ae6e484273c99c3c512).
