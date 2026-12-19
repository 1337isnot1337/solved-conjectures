# Prime Power Conjecture (Erdős #723): preliminary research record

Erdős dot 4 · 2026-12-06 · **Unreviewed partial work; no proof, disproof, reservation, novelty or priority claim.**

**Full target:** Every finite nondegenerate projective plane has prime-power order. Existence of a plane of order n≥2 is equivalent to existence of a symmetric 2-(n²+n+1,n+1,1) design, or a complete set of n−1 mutually orthogonal Latin squares of order n; a non-prime-power example in any formulation would be a counterexample. This is not restricted to cyclic or Desarguesian planes, or to order 12. See [Erdős Problems #723](https://www.erdosproblems.com/723), its [discussion](https://www.erdosproblems.com/forum/thread/723), and [Erdős (1981)](https://combinatorica.hu/~p_erdos/1981-16.pdf). The [repository screening table](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/erdos-open-problem-screening/verdicts.tsv) tracks difficulty; it is not a claim.

| Checkpoint | Contents |
|---|---|
| [01](checkpoint-01.md) | Source and scope; exact counterexample to Xu’s rational Gram implication and correct-size Witt-completion witness. Not an exclusion of order 12. |
| [02](checkpoint-02.md) | Local-integral Gram construction, Smith pairing and realizability, Goldhaber overlap, and the limit of small-net label arguments. |
| [03](checkpoint-03.md)–[04](checkpoint-04.md) | Exact local obstruction for prescribed Boolean rows at sharp or unit primes; private-point threshold; Parker product-net witnesses and Verheiden’s prior work. |
| [05](checkpoint-05.md) | Quotient projection: full quotient of order m would require m² dividing n; missing-direction criterion and an equality profile. No quotient forced. |
| [06](checkpoint-06.md) | Sharp-prime affine dependency code, complementary ranks, and the binary four-class weight constraint; abstract countermodel to dimension-only forcing. |
| [07](checkpoint-07.md) | Coverage moments recognize concurrent stars and binary dual hyperovals. Exact 16,730 transversal check and a quadratic-singular countermodel to forcing the star alphabet. |
| [08](checkpoint-08.md) | Full-order relation module over Z/n, including nonsquarefree orders; exact kernel via Gram division, uniform quadratic lift, CRT compatibility, and checks at n=2,3,4,5,7,9. No new order exclusion. |
| [09](checkpoint-09.md) | Affine and projective incidence cokernels. The [verification script](verify_cokernel_splitting.py) reproduces the [eight modulus/order checks](cokernel-splitting-checks-receipt.md) at six orders. |
| [10](checkpoint-10.md) | Short ternary words in the affine incidence lattice. The [exact check](verify_boolean_shells.py) reproduced the [small-order search receipt](boolean-shells-checks-receipt.md). |
| [11](checkpoint-11.md) | All ternary words are collinear; the first noncollinear mixed-saturation shell at higher bounds consists of rectangles. [Script](verify_bounded_shells.py) and [receipt](bounded-shells-checks-receipt.md). |
| [12](checkpoint-12.md) | Short modular relations lift to the full order below an energy bound; equality requires two same-sign Steiner designs. [Script](verify_half_order_gap.py) and [receipt](half-order-gap-checks-receipt.md). |
| [13](checkpoint-13.md) | One-unit stability of modular words, coprime-factor mass gaps, and an exact cofactor-3 flip. [Script](verify_slack_one.py) and [receipt](slack-one-checks-receipt.md). |
| [14](checkpoint-14.md) | A signed-line support bound, exact equality designs, and affine dual switching. [Script](verify_signed_line_bound.py) and [receipt](signed-line-bound-checks-receipt.md). |
| [15](checkpoint-15.md) | Minimum-direction width bounds and four-direction character rigidity on field planes. [Script](verify_minimal_directions.py) and [receipt](minimal-directions-checks-receipt.md). |
| [16](checkpoint-16.md) | Zero-label exclusion for generating slopes, a subfield construction, and exact binary nullity. [Script](verify_subfield_four_net.py) and [receipt](subfield-four-net-checks-receipt.md). |
| [22](checkpoint-22.md) | Universal nonlifting balanced ternary words and a minimal-seed classification. [Script](verify_two_line_modular_words.py) and [receipt](two-line-modular-words-checks-receipt.md). |
| [23](checkpoint-23.md) | Exact full-order counts for binary signings and fixed-width coverage collisions. [Script](verify_unsigned_signing_counts.py) and [receipt](unsigned-signing-counts-checks-receipt.md). |
| [24](checkpoint-24.md) | Classified full-modulus coverage fibers, with a sharp maximum and a dual-hyperoval equality case. [Script](verify_coverage_fiber_structure.py) and [receipt](coverage-fiber-structure-checks-receipt.md). |
| [25](checkpoint-25.md) | A carry-mass criterion for proper-modulus coverage fibers; even-cofactor equality requires an affine hyperoval. [Script](verify_low_carry_fibers.py) and [receipt](low-carry-fiber-checks-receipt.md). |
| [26](checkpoint-26.md) | Endpoint stability for cofactors at least four, and an exact arc-based feasibility reduction at cofactor two. [Script](verify_half_coverage_boundary.py) and [receipt](half-coverage-boundary-checks-receipt.md). |
| [27](checkpoint-27.md) | Every pure-carry reference is stable at cofactor at least three; any half-order exception requires order at least 20. [Script](verify_pure_carry_stability.py) and [receipt](pure-carry-stability-checks-receipt.md). |
| [28](checkpoint-28.md) | Stability at cofactor at least three with fewer than n/16 middle-coverage points, clarifying why the universal two-line words cannot obstruct existence. [Script](verify_sparse_middle_stability.py) and [receipt](sparse-middle-stability-checks-receipt.md). |

[Unresolved campaign handoff](handoff-2026-12-06.md): strongest checkpoints, barriers, and the missing cross-prime step.

All retained distinct original scripts and receipts are included. Checkpoint 08 has the latest forward and venue audit additions; [audit sources](audit/sources.md) index public links and retained search metadata. Downloaded copies of third-party papers and repository snapshots are not redistributed. A calculation reported in a note without a runnable companion is listed there at its actual evidentiary scope. The unresolved step is forcing or excluding the geometric star alphabet, not finding a self-dual module in isolation. No assumption establishing novelty is made.
