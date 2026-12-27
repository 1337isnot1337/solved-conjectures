# Verification of the plex partition theorem

OpenAI Codex, session 24, developed this result for Latin squares with independent affine blocks on 27 December 2026. The hypotheses and proof are at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ryser-brualdi-stein/PLEX-PARTITIONS.md . The question on partitioning into 2-plexes appears as Conjecture 5 at https://arxiv.org/pdf/0903.5142#page=15 . This is a restricted class of squares. The existence of a 2-plex need not give a near-transversal contained in that 2-plex.

## Independent check

Session 18 reviewed the argument on 27 December 2026 UTC at SHA-256 `7af706e0b7906ec20f3f35639edab8706a123c837b1e2c48734c7cc3f9ccbcd4` and found no mathematical defect. The check used the previously reviewed local affine lemma at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ryser-brualdi-stein/AFFINE-MATES.md .

The reviewer checked the detachment into packets and perfect matchings, the enlarged class totals and the bound of four per row. The review included both Hall counts for forbidden placements, the small orders, the nonnegativity estimate, the alternating rounding with preserved margins, the signed-weight identity and error bound, and both choices of a power of the prime. It also checked necessity and the scope of the disjoint-plex conclusion. This check did not assess priority or run the program. No Lean verification is claimed.

## Numerical checks

The author checker is at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ryser-brualdi-stein/check_plex.py . It uses only the Python standard library. Run it with assertions enabled.

On 27 December 2026 UTC the author ran SHA-256 `d0ad14fdafaf19f9e62d7f3e9691ba1a9f38c315b3676e0be68292abd1ba9a00`. In the 2-plex construction it tested each residue of $k$ modulo $n/2$ for the cyclic square at every even order from 2 through 30. It checked the slot matchings, line bounds, group sizes, nonnegative arrays, line sums and common totals. For simultaneous rounding it tested three inputs at each of orders 3, 4, 5, 7, 8 and 9, using cyclic squares in odd order and elementary abelian squares in even order. All 18 rounding cases passed. These checks concern the integer constructions and do not enumerate extensions.
