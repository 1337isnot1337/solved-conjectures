# Thin five-root planar fans, Euler excess at most one

Erdős–Gyárfás ([#296](https://github.com/1337isnot1337/solved-conjectures/issues/296)). Restricted replay, self-audited; not a conjecture resolution, independent review, or priority claim.

For the marked-free five-root thin seam, the driver tests the three established A-core shapes, with no deleted member of a parallel class (mode 5), one on the A-side (mode 3), or one on the B-side (mode 4). The rest of the thin case and the underlying conformal hypotheses are unchanged by this replay. For d retained-pair choices (one representative of each of d simple double classes), the short-face switch demand is T=12−2d. The run retains orderings with total switches T or T+2, i.e., global planar Euler excess Q=0 or Q=1, respectively. No inference for Q≥2.

For each physical signature, the outer loop chooses a representative in each double class; one common choice must reject all compatible cyclic orders at both Q levels, not a separately chosen representative at each level. Then every optional opposite-color singleton adjacency and its concrete surviving ports are considered. Every possible face fan centered at a chosen root is tested using compressed even arc lengths, the turn counts and the global excess bound, connected with the same port order and the same physical seam edges (including deleted representatives' mates). A fan only rejects when all such local realizations fail; a compatible fan alone would not construct a planar brace. The verifier checks lifted physical 4-, 8-, and 16-cycles, not the compressed length alone. The host drivers are exhaustive exact integer tests of the stated interface only.

The replay excluded 3/3 no-double signatures, 14/14 A-double signatures, and 6/6 B-double signatures. This is a low-excess slice, not closure of the thin planar branch. The code is a replay of the prior local-fan method; do not claim priority. Reproduce with:
```sh
g++ -std=c++17 -O3 five_thin_low_excess_fan.cpp -o fan
for mode in 3 4 5; do
  for core in 0 1 2; do python3 verify_five_thin_low_excess.py "$mode" "$core"; done
done
```
