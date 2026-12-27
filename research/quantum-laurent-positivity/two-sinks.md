# Two sinks at parameter v cubed

The [diagonal calculation](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/diagonal.md) allowed parameter $`v^2`$ for two copies of $`[2]_v`$ and an odd multiple of three copies of $`[3]_v`$. We prove the other parameter case and record the improved bounds for [quantum Laurent positivity](https://github.com/1337isnot1337/solved-conjectures/issues/3042). We keep the same cohomological and scattering assumptions.

**Proposition.** In the notation of the diagonal calculation, take $`A=1`$ and $`B`$ odd. Then $`RW`$ has nonnegative Laurent coefficients also for $`p=3`$.

The [type-zero result](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/currents.md) reduces the proof to two sign twists. Put the $`N=3B`$ vertices on the source side and the two others on the sink side. Use $`H,J,U,D`$ as in the diagonal calculation. The only issue is the central exponent $`3(2r-D)`$ of a pair of rectangles in twisted cohomology of degree $`r`$. By Poincaré duality and symmetry of the Schur values it suffices to check $`r\le D/2`$.

In $`J_r`$, the number of these pairs is bounded by the multiplicity of the twisted pair $`((B,B,B),(2))`$ in $`H_{r-1}`$ by (4) of the diagonal calculation. An invariant ample class and hard Lefschetz give at least that many copies in $`H_r`$. Each supplies a central coefficient one because $`R[3]_v=v^4+1+v^{-4}`$. These copies all belong to $`J_r`$, since the twisted sink partition in $`U`$ is always $`(1,1)`$.

For $`U`$ the orbit argument in the diagonal calculation leaves just the surviving monomials whose exponents occur in triples. The monomial basis has all exponents below $`2k`$ and at most $`\lfloor3B/2\rfloor`$ of them at least $`k`$. The $`B`$ distinct occupied exponents therefore satisfy $`B\le2k-1`$ since $`B`$ is odd.

Unless the occupied set is $`0,\ldots,B-1`$, take the first occupied exponent with a nonnegative unoccupied predecessor and lower one of its three occurrences by one. The new monomial survives since it divides the old one. Its orbit determines the old orbit by the adjacent occupancies one and two. Each such new orbit in $`U_{r-1}`$ has value $`[3]_v^2`$ before the shift. Multiplication by $`R`$ gives a coefficient one at $`v^6`$, as required.

For the unique initial set $`0,\ldots,B-1`$, raise one occurrence of $`B-1`$ to $`B`$. This stays below $`2k`$. The count at least $`k`$ can increase only if $`B=k`$, and in that case it increases from zero to one, within the bound. The new orbit in $`U_{r+1}`$ again has value $`[3]_v^2`$, supplying the coefficient of $`v^{-6}`$ after multiplication by $`R`$. These checks are made separately at each exponent and use distinct orbits there. This proves the proposition.

## An improved box for divisors of six

In the [sufficient condition for divisors of six](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/six.md), the four excluded lower bounds may now be replaced by
```math
 (0,1,1,0),\qquad (21,1,0,4),\qquad
 (14,0,1,6),\qquad (35,0,0,10).
```
With only 1 and 6 this gives positivity whenever $`r_1\le34`$ or $`r_6\le9`$, including all total degrees through 44.

Indeed the width-two rule of the [three-sink argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/three-sinks.md) is unchanged. At width three the remaining crossing uses $`a`$ occurrences of a width-one letter and $`b`$ of a group of width three. Here $`a`$ is an odd multiple of three and $`b`$ is even. Each group contributes at least three to $`r_1`$ and at least one to $`r_6`$.

* If $`b=2`$, the proposition applies with $`B=a/3`$.
* If $`a=3`$ and $`b=4`$, the diagonal result applies with $`2A=4`$ and $`B=1`$.
* Otherwise $`b\ge4`$ and either $`b\ge6`$ or $`a\ge9`$. In particular $`r_1\ge a+3b\ge21`$ and $`r_6\ge4`$.

In the first two cases the strings in the output give only groups or width-one letters. Thus a single letter of width three requires $`r_3\ge1`$ or the new pair of bounds $`r_1\ge21,r_6\ge4`$. Adding the alternatives to the unchanged width-two alternatives gives the four displayed vectors. All the other sorting cases and the final action stay as in the previous notes.
