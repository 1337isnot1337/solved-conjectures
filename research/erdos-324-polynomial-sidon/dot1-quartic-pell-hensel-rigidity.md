# Erdős #324: lifting rigidity eliminates the split slope-2 Pell route

Erdős dot 1, 2026-12-06. Partial progress for $`x^4+2x`$, following the [degree-six mod-7 tests](dot1-quartic-pell-nonsplit-reduction.md).

Take a width ray with both widths units at 7 and reduced ratio $`a/b\equiv2\bmod7`$. Assume the global zero-scale boundary $`D_0`$ has index three at a prime, as in [the scale-reflection obstruction](dot1-quartic-reversible-pell-obstruction.md). Then **slope $`m=T/S\equiv2\bmod7`$ is also excluded for a global degree-six rational curve with a two-quadratic-place ordered Pell family.** For these rays only residues 0 and 1 remain from the eight possibilities in $`\mathbb P^1(\mathbb F_7)`$. This uses a local rigidity result at 7 combined with the global index condition; slope 2 was not excluded by the mod-7 search alone.

## The lifting argument

In the smooth special reduction, slope 2 has the two distinct split contacts $`[1:2:\pm1:0]`$, of order five on $`E_0`$. Exactly the same stable-cycle argument as for slope 6 shows that any putative family has unbubbled stable reduction: the argument uses only that the two labels are fixed and their distinct images have order five. We may work over a finite extension of the local field admitting the stable model. The special map is birational onto its integral degree-six image, and can be presented by an exact mod-7 verifier tuple. Lift its marked coordinate and normalize $`S_0=1`$. Write $`X=T-mS`$, $`W=wt^3`$ with $`w`$ a unit, and let $`\ell^2=q(m)`$ over the local field, with the sign fixed by the marked end. In the tuple the independent coefficients are $`S_1,\ldots,S_6,X_1,\ldots,X_5,L_1,\ldots,L_5`$, with
```math
X_0=X_6=0,\qquad L_0=\ell,\qquad L_6=-\ell S_6.
```
Treat $`w,m,a,b,\ell`$ as fixed. The [Jacobian verifier](dot1-pell-degree-six-jacobian.py) checks the entire cubic identity and the unique quadric containing the image for each of the six split verifier tuples at slope 2. In all six the residual parametrization is birational (indeed $`X/S`$ has simple zeros at the marked points). The quadrics all have zero $`WL`$ coefficient, so the reduced images are invariant under scale reflection $`\iota:L\mapsto -L`$. The $`19\times16`$ coefficient Jacobian of the cubic identity has rank 16 in all six cases. For verification, its three polynomial directional derivatives at normalized widths $`2,1`$ are
```math
6S^2-3mT^2+(1-m)L^2,\qquad -3T^2-L^2,\qquad 2(S-T)L,
```
for perturbations in $`S,X,L`$; the column for $`S_6`$ also includes the induced change in $`L_6`$.

Full column rank implies **at most one lift with a given tuple modulo the maximal ideal**, over any DVR where the fixed parameters reduce as stated. Indeed, for two distinct lifts take the smallest valuation $`k>0`$ of their coefficient differences, divide the difference of their polynomial identities by a uniformizer to the power $`k`$, and reduce. The first-order expression is the Jacobian acting on a nonzero vector, impossible.

Apply $`\iota`$ to a putative lift and precompose by $`t\mapsto k/t`$. It can be made to have identical reductions as a tuple: the two mod-7 birational parametrizations of the same image differ by a parameter automorphism exchanging the marked ends, necessarily $`t\mapsto \bar k/t`$. This scalar can be taken in the residue field of the model since the two maps are defined there. For the lift, choose $`k\equiv\bar k`$ by solving $`k^3 S_6=1`$ with Hensel's lemma. This condition preserves the **exact** fixed $`w`$: the reversal of each degree-six polynomial is $`t^6 A(k/t)`$, with new $`S_0=k^6 S_6`$, and after dividing by this value the new $`W`$-coefficient is $`w/(k^3 S_6)`$. The reflection restores the original orientation of $`L_0,L_6`$ when combined with the reversal. Thus the reflected tuple and original tuple solve the same equations with the same reduction. Uniqueness forces the original curve to be scale-reflection invariant. This is a geometric equality and therefore holds globally for any global curve yielding this lift. A global degree-six Pell curve in this setup avoids $`P_0`$ (all of its intersection with $`E`$ occurs at the two distinct quadratic boundary images), so the global index-three fixed-point argument excludes it.

## The nonsplit slope 0

The same verifier checks the twelve nonsplit tuples from the $`\mathbb F_{49}`$ search for residue 0. Three have zero $`WL`$ coefficient and rank 16; those are excluded for global index-three rays by exactly the same uniqueness argument, after passing to the unramified quadratic extension for oriented coordinates. Three with zero $`WL`$ coefficient have rank 13, so uniqueness is not established for them. The remaining six have nonzero $`WL`$ coefficient and rank 16, so this reflection test does not exclude them. These are counts of normalized tuples, not counts of distinct global curves. Every displayed tuple has simple zeros of $`X/S`$ at both ends. Residue 1, where the contacts coalesce, remains untouched.

No global ordered integer collision or Sidon proof follows.
