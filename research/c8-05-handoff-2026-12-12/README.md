# Continuation notes and exploratory code, 12 December 2026

This branch preserves unfinished work. None of the items here claims
a solution of the unrestricted problem, independent review or Lean
verification. The linked result packages contain the authoritative
theorem statements and checks. The exploratory scripts have weaker
status and should be read with the limits below.

## Erdős 389

The [four drafts](../bounty-continuation-2026-11-21/erdos389/marked-model.md)
concern a possible route to [issue 232](https://github.com/1337isnot1337/solved-conjectures/issues/232).
The [stable sets](../bounty-continuation-2026-11-21/erdos389/stable-blocks.md)
have affine independence up to any prescribed finite order and miss
a run at the next order. The [signed product](../bounty-continuation-2026-11-21/erdos389/partition-tilt.md)
lets a model keep the independent answers to many tests at additional
sites while still missing an entire smooth run. The [divisor obstruction](../bounty-continuation-2026-11-21/erdos389/divisor-obstruction.md)
concerns a dense set of genuine integers.

The missing input is positive logarithmic mass for sufficiently deep
smooth blocks of each fixed length. If this holds, use the earlier
[relative carry estimate](../erdos-727-factorial-divisibility/relative-carries.md).
A sparse polynomial construction alone does not supply that mass.
The model does not impose arithmetic consistency of the labels with
large prime divisors of their indexing integers. The integer example
does not control nonzero residue classes for growing moduli. These
are potential places to seek a new input. The outstanding proof
checks include the uniformity estimates at changes of scale, the
conditional measures after reading several sites, and the uniform
divisor estimate when a multiplier contains a prime at the cutoff.
The equations and their novelty still require review.

## Other work left on research

- [Erdős 25](../erdos-25-delayed-congruences/prime-tail.md).
  The first-exclusion argument covers varying ranges of quotients
  with a uniform harmonic bound. Summing a growing number of such
  ranges without a uniform tail bound remains unjustified. A separate
  obstacle for arbitrary residues is that the rules can encode
  dependence on primes well beyond any fixed cut.
- [Erdős 168](../erdos-168-density/digit-windows.md).
  The continued-fraction condition on every long window has no
  known contradiction for the proposed algebraic case here.
  [cutexp.py](erdos168/cutexp.py) is an experimental comparison of
  candidate cuts at particular convergents. The working proof uses
  the checks in the linked research directory.
- [Erdős 195](../erdos-195-signed-monotone-progressions/CONCENTRATION.md)
  and [the ray-order restriction](../erdos-195-signed-monotone-progressions/TAIL-ORDER.md).
  A fixed first ray, arbitrarily large gaps between certified prefixes
  and more general interleavings are still possible under these tests.
  The [enumeration probes](erdos195/) test finite extensions,
  signed recursions and forced predecessor graphs. Several searches
  impose bounds on visits or on integer size. Exhaustion of those
  bounds is inconclusive. The support and cardinality SAT probes
  use Python SAT with CaDiCaL 1.9.5 and include sample outputs.
  They are experimental encodings without proof certificates.
  Use the [counting checker](../erdos-195-signed-monotone-progressions/check_concentration.py)
  for the rigorous finite diagnostic.
- [Erdős 813](../erdos-813-local-triangle/SPHERICAL-LINES.md).
  Simultaneous control of minimum degree and each neighborhood
  leaves the global independence problem. A large subset may be
  too sparse on every individual line for the local bound to apply.
- [Stochastic Collatz](../althofer-stochastic-collatz/phase-budget.md).
  A bound for a bounded number of long phases leaves the aggregate
  contribution of many shorter excursions open. No absorption
  theorem follows here.

## Published partial results

The following links point to the published versions. Consult each
package for its actual verification level and attribution.

- [Erdős 295](https://github.com/1337isnot1337/solved-conjectures/tree/c9f447dff4917b018e1f9896022dec2c262e1362/results/erdos-295-unit-fraction-length).
  The exceptional-start bound leaves individual large starts open.
- [Erdős 467](https://github.com/1337isnot1337/solved-conjectures/tree/c9f447dff4917b018e1f9896022dec2c262e1362/results/erdos-467-two-prime-covers).
  Restricting the two ends or imposing balance does not cover
  arbitrary choices.
- [Erdős 301](https://github.com/1337isnot1337/solved-conjectures/tree/bd07b9b4fe2de6206647ad88f21bf68e1c621fa9/results/erdos-301-density).
  The upper bound and the [compatible-splits argument](../erdos-301-density/tree-removal.md)
  leave the unrestricted density question open.
- [Shallit 14](https://github.com/1337isnot1337/solved-conjectures/tree/bd07b9b4fe2de6206647ad88f21bf68e1c621fa9/results/shallit-divisibility).
  The classification for regular divisor languages leaves the
  general decision problem open.
- [Erdős 312](https://github.com/1337isnot1337/solved-conjectures/tree/08e8ec0a4e18329e25ace69de8565327fa0d9f26/results/erdos-312-unit-fractions).
  The prime threshold in the exponential estimate still leaves
  multisets using many distinct smaller primes.

## Working files

The two plain-text archives preserve the [literature queries](source/literature.txt)
and [assembly and check scripts](source/assembly.txt). Sections are
separated by lines naming the original working files. Identical
sections have a common heading. The fragments reflect different
historical checkouts, some of which have since been removed. They are
records of the work, unsuitable for running as a batch. In particular,
the former index edits would be stale on a current checkout. Use the
current project checks when preparing a new publication. No external
article copies, package environments or account data are included.
