# Review and reproducible checks

## Status

Self-review on 11 December 2026. I have no independent mathematical review, Lean verification or referee report for this result. The [time-limited owner instruction](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) permits publication with that disclosure. The [proof](proof.md) is independent of the code.

## Correction to the progression count, 12 December

[Publication review in #1695](https://github.com/1337isnot1337/solved-conjectures/commit/d51ee295b22956b97577ed504698a04a243e261a) identified an omission in the original account of the zero residue class of $y$ modulo $l$. The designated portion has only $CD$ indices. Since $l$ divides $H$, the rest of this class splits into $((H/l)-1)C$ blocks of length $D$. The other classes contribute $(l-1)(H/l)C$ such blocks. Including the designated $C$ blocks gives $HC$ for the residue, as required. The [corrected proof](proof.md#3-progressions-and-signs) includes the missing tail. I checked this count for $r=2$ through $6$ and repeated the executable checks below on homelab. The full example already used the tail via the quotient and reduction modulo $3D$.

## Checks on the proof

* **Quantifiers.** I checked the [source definitions and statement](prior-art.md). The dice are fixed before the game is chosen. Every group plays with just its own members. An ordered class of any size receives equal scores within the class. The proof also works with different class sizes in different groups.
* **Balance.** The class assignment uses only $e$. With $b$ fixed we can average over tie orders because the weights have degree at most $r-2$ in $e$. After this step, the share of the maximum depends only on $b$. At most $k$ auxiliary coordinates occur in a monomial of degree $k$, leaving at least $t$ degrees of freedom. Auxiliary points and players are disjoint. Tie breaking inside a fiber remains uniform when restricted to the members of the game. Slot assignments can vary with the polynomial, never with $e$.
* **No collision.** The selected residue modulo $M$, the pair interval, the zero fiber and the prefix before the pair identify a switch uniquely. The negative copies interchange slots throughout a fiber for all $e$ before selecting any switches. Changing only a selected baseline order would invalidate the balance argument.
* **Locality.** The signs over dilations eliminate outsiders before inclusion-exclusion eliminates strict subgames. Omitting the dilation step would allow a transfer for a pair to affect a triple. Adjacency ensures that no third player's score changes. A game missing one of the swapped players still sees the same relative order.
* **Endpoints.** For $r=2$ there is one designated scale, one slot-pair interval and just the empty prefix. When $s=r$ the exponent $r-s$ in the auxiliary factor is zero. For factorial padding $q$ is specifically a power of two. Replacing it by an arbitrary prime near $n$ would compromise the divisibility argument. Every added block is balanced at its actual absolute indices.

## Executable checks

Run `python3 verify.py` in this directory with assertions enabled. Python 3.12.3 on homelab produced

```text
n=4 r=3: 1327104 layers, 54 swaps, 10 games
n=6 r=5: 720 individual score changes checked
```

The first test implements the full construction with four players over the eight-element field. It enumerates the monic cubics by coefficients, checks unique indexing by their three auxiliary evaluations, and visits all layers including the unused progressions. It groups the resulting orders by their counts and first two index moments to count every winning tuple exactly. It compares all six pair games and all four triples with the prescribed scores. The prescriptions include an all-tied triple, tied pairs, unequal groups of tied players and a strict triple.

During development, the first run failed when unused progressions used the raw residue-class index in place of the quotient indexing each progression. I corrected the enumeration to use that quotient for every nonzero residue, including unused subprogressions. The full check then passed.

The second test uses six players, game sizes through five and nonconsecutive position choices. For each target size from two through five it recomputes winning counts before and after each adjacent switch and checks every player's net change on every game. It tests the transfer identity alone at those sizes. It does not enumerate a complete five-player layer construction.

SHA-256 of the [checked program](verify.py) is `876f5fcf5739edb93db0e5fd47c71a3ae3000e363da7154b66a066e462946617`.
