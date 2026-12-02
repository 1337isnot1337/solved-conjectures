# Exact quotient profiles for bordered Hadamard searches

This contribution supports Alexander Kolpakov's
[Butson Towers constructions](https://github.com/sashakolpakov/butson_towers/tree/hexagon-2611.01070-v4-code).
The accompanying [manuscript](https://github.com/sashakolpakov/butson_towers/blob/hexagon-2611.01070-v4-code/manuscript/hadamard_7572_announcement.tex)
constructs real Hadamard matrices at **49 orders new to the best of the
author's knowledge** and gives **17 explicit infinite families**, with
complete source recipes. These are completed existence results. The
[H2396 campaign](../../../results/hadamard-2396/README.md) supplies useful
structural restrictions and conditional constructions while leaving its
order-2396 target unresolved. We are adapting those reductions to seek
further matrices beyond our existing constructions.

This supplement provides a portable catalogue of small abelian quotient
data before a binary core search. It adapts the campaign's
[index-four variance argument](../../../results/hadamard-2396/BORDER.md)
to the broader quotient models already used in the construction
literature, with an explicit defect under successive projection. The
program uses exact integers and Python's standard library. Its contribution
is reusable search infrastructure, not a new quotient or border theorem.

**Scope.** A completed catalogue covers the stated compressed equations
modulo independent row translations, independent row negations and row
permutations. A retained profile still needs a binary lift, the original
correlation identities and an applicable flat border. No new Hadamard
order, infinite existence family or Lean theorem is claimed.

## Equations and finite enumeration

Let $`Q`$ be a finite abelian group of order $`q`$. The parameters are a
fibre size $`s`$ and a nonnegative defect $`\delta`$. Four integer rows
$`c_i:Q\to\mathbb Z`$, each with parity $`s`$ and absolute value at most
$`s`$, must have combined periodic correlation

```math
B(0)=4s+4\delta,\qquad B(t)=4s\quad(t\ne0).
```

Put $`e=s\bmod2`$ and $`x_i=(c_i-e)/2`$. Then

```math
\sum_iD_i=\delta(q-1),\qquad
D_i=q\sum_a x_i(a)^2-\left(\sum_a x_i(a)\right)^2.
```

Every relative row has range at most
$`\lfloor\sqrt{2\delta(q-1)/q}\rfloor`$. Its alphabet is therefore bounded
independently of the fibre size. The program enumerates relative shapes,
restores every permitted absolute baseline, and joins pairs of rows by
exact correlation signatures. Each emitted profile is checked separately
at every quotient shift. The [proof](PROOF.md) gives the bounds and
completeness argument.

The initial four-row source model has $`\delta=q-1`$. For index six,
its only variance multisets are

```math
(0,0,5,20),\quad(0,0,8,17),\quad
(0,5,8,12),\quad(0,8,8,9).
```

Thus at least one compressed row is constant. This conclusion is specific
to these index-six equations: the proof gives an index-eight example
with no constant row.

## Reproduce the catalogues

From this directory:

```sh
python3 quotient_profiles.py --s 57 119 --moduli 6 \
  --output /tmp/c6-quotient-profiles.json
python3 quotient_profiles.py --s 149 --moduli 4 \
  --output /tmp/c4-quotient-profiles.json
python3 quotient_profiles.py --s 149 --moduli 2,2 \
  --output /tmp/c2xc2-quotient-profiles.json
python3 verify_control.py --fixture fixtures/known1388-tableA2.json \
  --full-gram --output /tmp/known1388-control.json
python3 independent_replay.py --catalogue data/c6-generic.json \
  --weighted data/c6-s119-orbits.json
python3 -m unittest -v test_quotient_profiles
```

The cyclic factors in `--moduli` determine the labelled quotient.
Groups of the same order can have different shift equations.

| Quotient | Fibre size | Defect | Canonical compressed profiles |
| --- | ---: | ---: | ---: |
| $`C_4`$ | 149 | 3 | 14 |
| $`C_2\times C_2`$ | 149 | 3 | 14 |
| $`C_6`$ | 57 | 5 | 92 |
| $`C_6`$ | 119 | 5 | 184 |
| $`C_6`$ | 194 | 5 | 380 |
| $`C_6`$ | 361 | 5 | 573 |
| $`C_6`$ | 387 | 5 | 609 |

These computed counts use the equivalence stated above. Individual row
reversals and additional common automorphisms are retained. The
index-four counts recover the existing border classification. The two
index-six fibre sizes correspond to the known order-1388 control and
the order-2876 search; the displayed counts concern compressed inputs.
They differ in scope from Appendix C of Claude's paper: its 6624 relative
index-six classes use common moves, whereas the 184 profiles here fix
the fibre size and use independent row moves. These are different counts.

The retained [order-1388 fixture](fixtures/known1388-tableA2.json) records
four hexadecimal core rows and the finite border data from Table A2 of
[Claude's November 2026 construction paper](https://hexagonmath.org/pdf/2611.00637v1).
It permits a check from the original rows on $`C_6\times C_{57}`$:
decode the literal signs, verify all original correlation shifts,
compress along $`C_{57}`$, and locate the canonical profile in the
size-57 catalogue. This connects the catalogue to a known input.
With `--full-gram`, the verifier also constructs the known order-1388
matrix as bit rows and checks all 962578 distinct row pairs. Its
row-major signed-byte SHA256 is
`d3182fca97d6369a4a080a9121eb0b8f2fdaa054c830e6cbb4eb0d52fb6d1022`.

## Orbit sums and successive projections

If a specified symmetry fixes each source row on fibre orbits of lengths
$`w_j`$, each compressed entry must belong to
$`\{\sum_jw_j\epsilon_j:\epsilon_j\in\{-1,1\}\}`$.
For the $`C_7\times C_{17}`$ multiplier chart used in the order-2876
search, the nine lengths are $`1,8,8,3,24,24,3,24,24`$. Run

```sh
python3 quotient_profiles.py --s 119 --moduli 6 \
  --orbit-weights 1,8,8,3,24,24,3,24,24 \
  --output /tmp/c6-orbit-sum-profiles.json
```

Four profiles pass this necessary gate. Two have a vertex-reflection
symmetry in every row. Two additional profiles are interchanged by
common inversion and contain a row with no reflection. They expose one
additional coarse case beyond requiring all quotient rows to be
vertex-reflective. Entrywise orbit sums do not supply compatible
original rows.

Further projection keeps the defect unchanged. Projecting $`C_6`$ to
$`C_3`$ doubles the fibre size; projecting to $`C_2`$ triples it. Thus:

```sh
python3 quotient_profiles.py --s 238 --moduli 3 --defect 5 \
  --output /tmp/c3-marginal-profiles.json
python3 quotient_profiles.py --s 357 --moduli 2 --defect 5 \
  --output /tmp/c2-marginal-profiles.json
```

Replacing the defect by the new quotient order minus one would reject
valid projections. Marginal checks can reject partial pools before a
full join. They follow automatically from a valid completed profile.
Compatible projections must preserve row identities and track their
normalization maps.

## Gate before binary lifting

Claude's Proposition 8 reports computer-assisted border completion for
quotient orders four, six and eight, with a common translation allowed
at six and the stated core moves at eight. Section 6.4 says that its
supplementary frame catalogues have not been publicly deposited. This
tool does not reproduce that border claim or its catalogue; it checks
the printed order-1388 frame separately. An explicit endpoint replay
must supply the actual corner and border matrices and verify their
finite identities. Profile membership alone does not supply those data.

Likewise, $`\sum_i(\sum_a c_i(a))^2=4qs+4\delta`$ is a necessary
trivial-character identity. Its right-hand side becomes a Hadamard
order only after an actual construction is justified.

## Sources and attribution

The public starting point is the campaign's
[index-four compression and normalization proof](../../../results/hadamard-2396/BORDER.md);
see the collection's [citation record](../../../CITATION.cff) for its
authors. The broader quotient-border model and the reported finite
completion at indices four, six and eight are already in Claude's
[2026 paper, Theorem 5, Proposition 8 and Appendix C](https://hexagonmath.org/pdf/2611.00637v1).
The index-four campaign also credits
[Egan, Kotsireas, London and Ó Catháin, Theorem 7](https://arxiv.org/html/2610.27175v2)
and [Kumar's order-2636 certificate](https://github.com/vatskishan03/Hadamard/blob/d885022/hadamard/2636/certificate.json).

This implementation arose while comparing these reductions with
[Butson Towers](https://github.com/sashakolpakov/butson_towers/tree/hexagon-2611.01070-v4-code).
It is contributed as exact search infrastructure, with no priority
claim for subgroup compression, the variance identity or the border
constructions. Written arguments, executable checks and proof-assistant
verification have separate scopes; this supplement supplies no Lean proof.

## Review and contribution

The generator was checked against a separate implementation that imports no
code from it and uses a forced constant row with a full-correlation 2+1
lookup. The [replay](independent_replay.py) compares entire catalogue sets,
not counts alone. Raw small-alphabet oracles and the published known-order
matrix provide separate controls. [Internal review](data/internal-review.json)
and [other-size checks](data/other-orders-independent.json) record their scope.
This is internal mathematical and executable review by separate OpenAI Codex
collaborators, not external refereeing or Lean verification.

The implementation and exposition were prepared for Alexander Kolpakov's
Butson Towers research with OpenAI Codex and its automated collaborators.
They are offered as supporting infrastructure for the open Hadamard search,
with no new solved-conjecture entry or priority claim.
