# Zero-deletion five-interleaver frame: five decagons

Erdős–Gyárfás ([#296](https://github.com/1337isnot1337/solved-conjectures/issues/296)). Scoped result: zero deletions and exactly five interleaving true roots are excluded in the simple planar marked-free six-short conformal block. Self-audit only; no independent review, formal verification, priority claim or conjecture resolution.

By [the four-face exclusion](SIX-SINGLETONS-SIX-SHORT-PLANAR-FIVE-FOUR.md), the remaining five-interleaver case has five virtual decagons. Five interleavers each need two long switched turns and the noninterleaver needs at least one, for at least eleven switches. Each decagon has at most three. The nonincreasing count words are 32222, 33221, 33222, 33311, 33320, 33321, 33322, 33330, 33331, 33332, 33333. A zero-switch face (the trailing zero in two words) can be omitted for a necessary-condition test: it contains no true switched root and removing its layout constraints only enlarges the search. The remaining word is printed as 3332 or 3333 respectively. Both enlarged cases are excluded.

The [layout replay](verify_six_short_planar_five_decagons.js) assigns common vertex labels and exact rotations across all the positive-switch decagons. It uses the same degree, proper face intersection, and physical cycle checks as the four-face test. Quotienting by permutations within each root color and switch type is valid: the block at zero deletions has no prescribed special adjacencies or physical leaf labels. Two additional necessary filters are used during the search: an edge between interleavers needs both incident faces in the long list; and for an interleaver whose two long faces are specified, those two faces must already share a spoke. The latter applies only when it has exactly two long switched sectors. The only surviving long-face records are 72 in word 32222. The [extension replay](verify_six_short_planar_five_decagons_extension.js) enumerates the remaining obligatory short switched squares, keeping a shared labeled patch and exact slots. All 72 are eliminated; no normalization or capped search is accepted.

Reproduce:
```sh
for profile in 32222 33221 33222 33311 3332 33321 33322 3333 33331 33332 33333; do
  node verify_six_short_planar_five_decagons.js 2 "$profile"
done
node verify_six_short_planar_five_decagons.js 2 32222 --stream > layouts.jsonl
node verify_six_short_planar_five_decagons_extension.js layouts.jsonl
```

Together with the other verified scoped reductions, a simple planar zero-deletion frame in this branch has **all six** true roots interleaving and at least four long faces. The six-interleaver and positive-deletion branches are not resolved here.
