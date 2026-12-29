# Jeśmanowicz's conjecture — residual-sector audit

**Date:** 2026-12-11  
**Status of this investigation.** Partial audit.

**Source update, 29 December 2026.** [Tian, Hu and Lian, Theorem 1.1](https://hexagonmath.org/pdf/2612.02877v1#page=1) report that the only positive exponents for any positive multiple of a primitive Pythagorean triple are $`(2,2,2)`$. The [16 December posting](https://hexagonmath.org/abs/2612.02877) postdates this audit and includes the residual cases below. We have not independently checked the preprint.

## Conjecture

For coprime integers (m>n>0) of opposite parity, set
[
(a,b,c)=(m^2-n^2,,2mn,,m^2+n^2).
]
Jeśmanowicz's conjecture says the positive-integer equation
[
a^x+b^y=c^z
]
has only the evident solution ((x,y,z)=(2,2,2)).

This is the named conjecture posed by Jeśmanowicz in 1956. It is substantially known through a long sequence of papers on primitive and non-primitive Pythagorean triples, and is not a finite-parameter hillclimb.

## Primary-source screen

The following sources were checked for the current status and for possible universal resolutions:

* Yang and Fu, *Jeśmanowicz' conjecture on Pythagorean triples*, Bull. Aust. Math. Soc. 96 (2017), 30–35. The paper proves the conjecture when (4
mid mn) and (yge 2), which is a genuine broad partial theorem but leaves a residual sector.
  <https://www.cambridge.org/core/services/aop-cambridge-core/content/view/F2E32BAAA0243B4FCF716AA413DD2175/S0004972717000107a.pdf>
* Le, *An application of Baker's method to the Jeśmanowicz' conjecture on primitive Pythagorean triples* (2018). Its results cover additional conditional regions, including a size-ratio region; they do not give a uniform theorem for every admissible pair.
  <https://arxiv.org/abs/1811.00654>
* Ghadermarzi, *On The Exceptional solutions of Jeśmanowicz' conjecture* (2020), which studies exceptional solutions rather than closing the universal statement.
  <https://arxiv.org/abs/2010.07705>
* Scott and collaborators' non-primitive work records bounded/special-family applications, not a full primitive resolution.
  <https://arxiv.org/abs/2102.10921>
* The current formal-conjectures catalogue records the statement as a formalization target, not as a proved theorem.
  <https://github.com/google-deepmind/formal-conjectures/issues/7626>

The checked record contains no accepted proof or counterexample to the full conjecture as of this audit.

## What is established and what is not

The Pythagorean parameterization itself is exact, so the problem is equivalent to excluding nontrivial positive solutions of the displayed ternary exponential equation for every admissible ((m,n)). The 2017 theorem removes the sector (4
mid mn) once (yge2). That implication must not be silently extended to (4mid mn), to (y=1), or to all three exponent patterns.

The remaining target is therefore a **uniform** exclusion statement covering the residual (4mid mn) sector and every positive exponent pattern, with no bounded (m,n), no fixed ratio, and no finite computational cutoff. Existing finite verifications and conditional size bounds do not supply this missing quantifier.

## Audit conclusion

The 11 December search predated the full claim above. The useful checkpoint is the exact residual-sector formulation above, together with the explicit warning against promoting the 2017 conditional theorem or bounded computations to Jeśmanowicz's full conjecture. The next mathematical step is to seek a uniform argument in the (4mid mn) sector, while separately auditing the (y=1) and mixed-parity exponent cases.
