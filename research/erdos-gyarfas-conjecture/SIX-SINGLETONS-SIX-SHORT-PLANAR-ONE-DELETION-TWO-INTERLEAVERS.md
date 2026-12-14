# One deletion and exactly two interleavers: three decagons

Erdős–Gyárfás ([#296](https://github.com/1337isnot1337/solved-conjectures/issues/296)). Scoped exclusion in the simple planar marked-free six-short conformal block. No independent review, priority claim, formal verification or overall conjecture resolution.

The [stable excess and two-face exclusion](SIX-SINGLETONS-SIX-SHORT-PLANAR-STABLE-EXCESS.md) leaves three virtual decagons when there is one deleted doubled tag and exactly two interleavers. Each interleaver requires two long switched sectors, each other real degree-four root requires one. The two cubic roots need not witness any long face. At least six long-face switches are required, and at most three occur on any decagon. Thus the nonincreasing words of switch counts are 222, 321, 322, 330, 331, 332, 333; for 330 omit the zero-switch face, giving a necessary-condition relaxation with the displayed word 33. Up to relabeling, the cubic pair is 2,5, and the two true interleavers are either 0,1 (same color) or 0,3 (opposite colors).

The [common layout verifier](verify_six_short_planar_positive_layout.js) runs all fourteen batches and fixes the double in the simple compressed geometry and both physical tags in cycle checks. The stable-excess inequality is enforced without assuming synchronization or a split tag at the outset. Face boundaries are oriented, intersect properly, and use the same phase assignments and root rotations. At the extension stage every still-unmatched switching sector is necessarily short because all positive-switch long faces are already in the patch; the omitted zero-switch face cannot contribute to one of those sectors. The [extension driver](verify_six_short_planar_one_deletion_two_extension.js) branches over compatible root rotations and shared ordinary or special vertices as before. All 5,061 surviving signed layouts fail the short-square extension, with no capped state or normalization failure.

Run from this directory:
```sh
for roots in 01 03; do
  for word in 222 321 322 33 331 332 333; do
    node verify_six_short_planar_positive_layout.js 1 "$word" 10,10,10 "$roots" --stream
  done
done > layouts.jsonl
node verify_six_short_planar_one_deletion_two_extension.js layouts.jsonl
```

Together with earlier exclusions, the simple planar one-deletion branch now needs three or four interleavers. Proofs for other deletion counts are separate.
