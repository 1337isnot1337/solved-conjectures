# Zero-deletion four-interleaver planar frame: four decagons

Erdős–Gyárfás ([#296](https://github.com/1337isnot1337/solved-conjectures/issues/296)). Together with [the three-long-face exclusion](SIX-SINGLETONS-SIX-SHORT-PLANAR-FOUR-THREE.md), this excludes four interleaving genuine true roots at zero deletions in the stated simple planar six-short conformal block. It does not resolve the full conjecture. No independent review, formal verification, or priority claim.

At four interleavers the Euler excess is four, and the only remaining distribution has four virtual decagons. Every interleaver needs at least two switched long sectors (adjacent if exactly two), every noninterleaver at least one. At least ten switches are allocated in total, and a virtual decagon has at most three. The descending switch-count words are therefore 3331, 3322, 3332 and 3333, with compressed lengths 10−2s in a face with s switches. Up to color exchange, exactly one or two of the interleavers are on the first color.

The [long-face driver](verify_six_short_planar_four_decagons.js) covers these eight batches. It lists all switched-root sets subject to the switch capacities (two to four for an interleaver, one or two for a noninterleaver); the remaining corners are silent true roots, if noninterleaving, or ordinary vertices. At each position an ordinary vertex may reuse any earlier vertex of its color or be fresh. Face orientation, proper intersections and a compatible four-spoke port rotation are checked. An edge joining two interleavers must appear in two long faces, and an exact physical power-of-two cycle in the union already closes the record. The only local survivors are 212 signed records in the two-and-two color split with word 3322. The four interleavers each occur twice and the two noninterleavers each switch once in those records, since the total capacity is exactly ten.

The [short-face extension replay](verify_six_short_planar_four_decagons_extension.js) retains each record's long-face order and exact port assignments. It reconstructs the cyclic slots, with named known neighbors and empty slots. A switched sector unused in the long patch must be a short compressed square, switching only at its specified root. The extension branches over every choice of its remaining three vertices of correct color, including all previously named vertices and each feasible fresh vertex, remembers the common names for later squares, and checks the degree bound and proper oriented facial intersections. A true root encountered silently must fit the common cyclic port slots with no switch. Every prescribed switch sector is accounted for exactly once. After each addition the physical graph includes the length-two paths inside all genuine roots and an exact visited-vertex search for a simple physical 4-, 8-, or 16-cycle; a record can also die for degree, rotation or face incompatibility. None of the 212 signed records admits a surviving extension, and the assertions require no capped search and no omitted normalization.

Reproduce in this directory:
```sh
for count in 1 2; do
  for profile in 3331 3322 3332 3333; do
    node verify_six_short_planar_four_decagons.js "$count" "$profile"
  done
done
node verify_six_short_planar_four_decagons.js 2 3322 --stream > layouts.jsonl
node verify_six_short_planar_four_decagons_extension.js layouts.jsonl
```

Consequently a zero-deletion simple planar frame now needs **five or six** interleaving true roots. Positive-deletion profiles are also not excluded by this note.
