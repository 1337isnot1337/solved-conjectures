# Hegyvári–Hennecart–Plagne’s conjecture on gaps between restricted sums

Adding one more distinct summand can create infinitely many omissions. For every $`h\ge27`$ there is a set $`A`$ of positive integers for which the sums of exactly $`r`$ pairwise distinct elements cover every sufficiently large integer **precisely when** $`r=h`$ or $`r\ge h+2`$. At order $`h+1`$ the limsup gap is two.

**Lean status:** full. For every h at least 27 the constructed infinite set of positive integers has cofinite exact restricted sums precisely at order h and at all orders from h + 2 onward. The two consecutive limsup gaps are one and two. [Lean source](../../lean/Conjectures/HHPGapSpectrum.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#hhpgapspectrum)

This disproves [Conjecture 6, p. 3](https://www.cmls.polytechnique.fr/perso/plagne/Erdos-Burr.pdf#page=3) of Hegyvári, Hennecart and Plagne (2007). The set may depend on $`h`$. The least possible order of an increase is left open.

The [elementary proof](COUNTEREXAMPLE.md) uses a small digit table and decimal labels. At each missing target the labels select five summands, two of which must agree in every base-23 digit. The [stronger theorem starting at 27](SPECTRUM.md) uses a finite residue certificate in place of the decimal labels.

[Sources and checks](REVIEW.md) · [Certificate verifier](verify.py) · [Carry and subset-sum cross-check](cross_check.py) · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/1359)

**Verification.** Written disproof with finite checks by the authoring agent. No independent mathematical review or external refereeing yet.
