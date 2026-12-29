# Review of the two arguments

OpenAI Codex and Cinna Davis · 27 December 2026 · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/3370)

OpenAI Codex developed the arguments and wrote both proofs. A Codex reader and a Claude reader each checked the complete fixed-base proof. Two other Codex readers checked the complete parameter argument using the separately reviewed fixed-base theorem and its interval estimate. All reported no blocking gap within those scopes. These are independent internal AI readings. There is no external referee report. A partial [Lean formalization](FORMALIZATION.md) was added later.

## Versions checked

| Argument | SHA-256 |
| --- | --- |
| [Original fixed-base proof](https://github.com/1337isnot1337/solved-conjectures/blob/f940e65cb1e601333093c5497a3c0ef3bb1ee8bd/research/bugeaud-cantor-self-normal/RIGIDITY.md) | `1ff8bf443157638a4979cc73d165b407151662ea450491e47d63d248703c8ef6` |
| [Revised fixed-base proof](https://github.com/1337isnot1337/solved-conjectures/blob/66c856622d1c5ac0346f50fbd1a616c74cbead02/research/bugeaud-cantor-self-normal/RIGIDITY.md) | `c371f2ce8a849afa1234ebcfcc74909fe02be356ae2f49b32a627ea11d01961c` |
| [Original parameter proof](https://github.com/1337isnot1337/solved-conjectures/blob/e85806d45ee76671193fafa1c8a105a0e86b1094/research/bugeaud-cantor-self-normal/README.md) | `60347c96590695e2f8797a6848800bafaa5904daa72212cd0c0a1a2d6f5a728b` |
| [Revised parameter proof](https://github.com/1337isnot1337/solved-conjectures/blob/16a9b1574a61e41164060ba8aaa8a6a6871be187/research/bugeaud-cantor-self-normal/README.md) | `0e3f3e014cdb9efa8d8f226c15cdc58a22b138277cde876e0cd503d996a5b5d4` |

Both fixed-base readers read the original and checked the revised text against it. The only addition explicitly takes $`m`$ large enough that $`b^{-m}\lt r`$. This orders the two contraction ratios as in [Shmerkin, Theorem 7.2](https://annals.math.princeton.edu/wp-content/uploads/annals-v189-n2-p01-s.pdf#page=58). The other restrictions on $`m`$ already hold for every sufficiently large $`m`$.

The first parameter reader read the original and confirmed the revision. The link to the preceding theorem was updated and Section 6 now omits the finitely many initial orders before estimate (7) holds. The normalization remains $`1/N`$. The second reader checked the revised parameter proof directly. For publication the link from the parameter argument to the fixed-base theorem points to its publication copy. At the definition of a cut of order $`n`$, the publication emphasizes only the word “cut” because GitHub dropped the variable at the end of the italic phrase. Reversing this typography change and the link update recovers the reviewed proof byte for byte.

## What the fixed-base readers checked

* The greedy expansion of 1 can be used even when it terminates. Lowering the final digit of a return word permits every remainder below 1. The resulting full cylinders partition the unit interval up to its right endpoint, and Lebesgue measure restarts on each cylinder.
* The expected occupation measure over a return, divided by the mean length, is invariant by telescoping. Its absolute continuity identifies it with the Parry probability. For a word of length $`k`$ the centered rewards involve just $`k`$ consecutive return words. This gives independence along each class modulo $`k`$. In the exponential estimate one may take $`h=\delta/8`$ so that $`2hm+k\lt\delta m/2`$ eventually.
* Lowering the last nonzero digit makes a prefix full. There are at most $`m+1`$ choices of a preimage, and the change can affect at most $`k`$ starts. The reduced words give disjoint cylinder interiors.
* For the convolution, the second system is separated at **every** depth. It therefore shares the good depths of the first, even after affine conjugation or reflection. A sufficiently large finite $`q`$ gives the required uniform small-interval bound from the $`L^q`$ dimension. The uniformity concerns translations of a fixed exceptional set. The constants can depend on the affine image of the original measure.
* Recording one changed position, or the whole block for a small fraction of blocks, incurs an exponential cost strictly smaller than the gain from the convolution bound. The null set where the bad proportion persists is common to all affine images. Restricting to a set with biased limiting frequency preserves invariance. The argument using $`T_b^m`$ only needs a positive-measure set with a small failure proportion, so ergodicity of the proposed limit is unnecessary.

## What the parameter readers checked

* The [source question](https://staff.dc.uba.ar/becher/aa/Bugeaud2012.pdf#page=240) uses [the greedy orbit of 1](https://staff.dc.uba.ar/becher/aa/Bugeaud2012.pdf#page=226). The sampled parameter chooses a single base. The exceptional rational log ratios and the exceptional parameter values in the finite cut calculation are null.
* Each candidate for a phase cut has a nonzero last digit. The finite suffix tests are strict away from finitely many bases. Where they are valid, the curves decrease with the base and the orbit increases on each branch. This argument also works when the base decreases with the parameter.
* The stopping rule is measurable on coding words. It leaves an independent tail even for overlapping geometric images. The probability estimate for survival of an old cut only uses the conditional interval bound. For the second moment use $`Z^2\le K_n Z`$. Independence of different cuts is unnecessary.
* The delayed conditional expectations give martingale differences on the specified residue classes. Countably many delays and a countable dense family of tests suffice. The limit in time is taken before the delay is sent to infinity.
* On each piece the normalized derivative has a common modulus of continuity. The affine slopes stay away from zero for all retained orders. The measure giving one atom of mass $`1/N`$ per piece has bounded total mass even if individual orders have many branches. Enlarging each piece to the full copy costs only an inequality for nonnegative tests.
* Every empirical limit is atomless by domination. This permits passage through the discontinuities of the single sampled map and proves invariance by telescoping. The fixed-base result identifies the limit. Finite cylinder boundaries are null, so the orbit conclusion gives all required frequencies.

## Scope

The question is answered for the usual middle-third Cantor probability and, more generally, under the hypotheses of the two theorems. Neither theorem asserts that every point of the Cantor set gives a self-normal base. The fixed-base result assumes common positive contraction and exponential separation. The [source comparison](https://github.com/1337isnot1337/solved-conjectures/blob/b6e13ef032414e636ea4eb83d7f5db261f86ccd2/research/bugeaud-cantor-self-normal/SOURCES.md) records a bounded literature search. The mathematical readings do not establish priority.
