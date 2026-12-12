# An in-band obstruction to the August Erdős 23 certificate

**Source check, 12 December 2026.** A particular row of the [August order-ten draft](https://github.com/khanukov/erdos23/blob/e35fca0daf5fc9ab1e289fe36262c73edb27cd15/paper/erdos23_full_solution_draft.tex#L129-L153) fails on a triangle-free step graphon strictly inside the claimed density band. This concerns the use of a rooted inequality in the exact certificate. It does not refute the Horn inequality, imply an arithmetic error in the linear combination, or decide [Erdős Problem 23](https://www.erdosproblems.com/23). This is a follow-up to the [initial consistency test](CERTIFICATE-CHECK.md).

## The test point

Take independent parts of masses $x=3/8$, $x=3/8$ and $z=1/4$. Put in all edges from the first to the second part and no other edges. The ordered edge density is
```math
 2x^2=9/32\in(0.2486,0.3197).
```
There is no issue of feasibility or limiting realizability. This is the graphon of an eight-vertex complete bipartite graph on two triples with two more isolated vertices.

A profile records which of eight fixed, labelled roots a sampled vertex sees. For the conditional masses $p_i$ of five distinct profiles, the Horn expression is
```math
 \left(\sum_{i=0}^4 p_i\right)^2-4\sum_{i=0}^4 p_i p_{i+1}\ \ge\ 0
```
with indices modulo five. This follows from Motzkin–Straus on the pentagon. Thus averaging over embeddings of the **same** labelled root type must give a nonnegative answer. The two profiles in the product must be sampled independently conditional on those roots with a common labelling.

## A negative row

Use zero-based indices throughout. Descriptor 1722 of the JSON certificate has kind `horn`, root 1, multiplier numerator 2258465378555 and the following cycle of profiles.
```text
[]  [0,6]  [5]  [0,1,2,3,4,6]  [7]
```

Use the [verifier's row construction](https://github.com/khanukov/erdos23/blob/e35fca0daf5fc9ab1e289fe36262c73edb27cd15/verifier/verify_exact_fixed_gram_dual.py#L253-L270) and its [pair counts](https://github.com/khanukov/erdos23/blob/e35fca0daf5fc9ab1e289fe36262c73edb27cd15/verifier/verify_exact_fixed_gram_dual.py#L52-L78). The row coefficient of a ten-vertex state is a sum over 90 ordered choices of the two nonroots, divided by 90. At root 1 give a pair of cycle profiles value one, subtracting four if the second follows the first on the cycle. Give every other term zero.

Independently sample ten graphon vertices. There are 26 possible unlabelled graphs, an empty graph and the possible complete bipartite graphs with extra isolates. The following are all states contributing at root 1. Write `e` for the empty profile and `s` for `[7]`.

| State | Nontrivial part | Recorded pairs at root 1 | Row numerator | Probability times $8^{10}$ |
| --- | --- | --- | ---: | ---: |
| 1 | $K_{1,1}$ | 56 of `ee` | 56 | 207360 |
| 2 | $K_{1,2}$ | 14 each of `es` and `se` | −28 | 2488320 |
| 3 | $K_{1,3}$ | 6 of `ss` | 6 | 8709120 |
| 24 | $K_{2,2}$ | 4 each of `[6],[7]` and `[7],[6]` | 0 | 6531840 |

For example the second numerator is $14(1-3)$ since `e` follows `s`. For part counts $a,b,h$ with sum ten the sampling probability before combining is $10!x^{a+b}z^h/(a!b!h!)$. The resulting value of the purported nonnegative row is
```math
 \frac{56\cdot207360-28\cdot2488320+6\cdot8709120}{90\cdot8^{10}}
 =-\frac{63}{1048576}.
```
The asymmetry is visible already on the stars. With one edge and six isolates in the roots, a further leaf joined to one endpoint is always recorded against label 7 in the star rows. The two possible endpoint labellings are not averaged there. A correct conditional-product inequality cannot have this value.

## Reproduction

The [checker](check_horn.py) uses just the ordinary Python standard library and two digest-pinned files. It reads data only and imports no code from the draft. From the root of this repository with the [external repository at the indicated revision](https://github.com/khanukov/erdos23/tree/e35fca0daf5fc9ab1e289fe36262c73edb27cd15) checked out at `$EXT`, use

```sh
work=$(mktemp -d)
cat "$EXT"/certificate/erdos23_global_exact_dual.json.part-* > "$work/cert.json"
cat "$EXT"/release/erdos23_full_replay_bundle_2026-08-23.tar.gz.part-* |
  tar -xzOf - erdos23_full_replay_bundle/public_flagsdp_data/u8_decomp_all.pkl > "$work/pairs.pkl"
python3 research/erdos-23-bipartization/check_horn.py "$work/cert.json" "$work/pairs.pkl"
```

To identify the states without needing the draft's graph enumeration, count the sizes of the first profile. A vertex of degree $d$ contributes $d$ occurrences of size $d-1$ and $9-d$ of size $d$. Each required size histogram identifies just one state in the table, verified by the checker. The histogram also determines the degree counts $n_j$. Indeed its entry at $j$ equals $(9-j)n_j+(j+1)n_{j+1}$. Changing $n_0$ by one would change $n_2$ by 36, impossible on ten vertices.

The checker returned the three nonzero rows shown above and the stated negative rational on homelab. A separate author check identified the 26 states by their decks of nine-vertex induced subgraphs and obtained the same value. There is no independent review or Lean verification. Neither check requires accepting the numerical solver, running the external verifier or claiming that every other inequality fails.
