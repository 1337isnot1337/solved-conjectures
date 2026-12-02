# Slanted apex pairs return a parallel inter-atom base

**Erdős #217, issue #1188. Partial obstruction.** In the balanced transverse binary model with a thin rectangle, there are quadratically many slanted long pins. Their two-apex transfer returns parallel inter-atom bases, forcing both transverse gaps to agree. General position alone does not forbid a cycle of such transfers.

## Many bases point to the slanted matching

Use the hypotheses of [finite-angle compatibility](transverse-axis-compatibility.md), with equal binary weights and common short scale $`r`$. Call the slanted long matching $`L_1`$. Assume its supplied pairs cannot have medium apices by that note's divergence hypothesis, and assume the two incident actual long directions at each cloud differ by an angle much larger than $`r/D`$, for comparable long center distances $`D`$. Both conditions hold for the thin rectangle at $`r=o(H^2/D)`$. After dropping $`o(m)`$ outliers, take radii $`R=r\,\ell`$ with $`\ell\to\infty`$ so slowly that both conditions persist with $`R`$ in place of $`r`$.

If the medium high fraction is zero, the earlier separated-axes argument rules the whole profile out. Otherwise high medium edges connect aligned atoms, so their total is at most $`m^2+o(m^2)`$, half of the medium edges. The low medium mass is consequently at least $`m^2-o(m^2)`$. As all low ranks together have $`2m^2+O(m)`$ edges, at least $`m^2-o(m^2)`$ slanted edges are high.

Let $`H_1`$ be the high slanted edge count divided by $`m^2`$, and $`q`$ its number of ranks divided by $`m`$. Selecting the smallest possible high ranks gives
```math
H_1\ge 2q+q^2/2-o(1).
```
The high-rank identity and negligible low pins give $`I_1/m^2=2H_1-4q+o(1)`$ for the total slanted pin count. Hence
```math
I_1/m^2\ge \bigl(\sqrt{4+2H_1}-2\bigr)^2-o(1)
\ge (\sqrt6-2)^2-o(1).
```
Almost every slanted pin is on an inter-atom base, and almost every such base that has one slanted apex has two, in the same atom of the same slanted partner. Thus $`\Omega(m^2)`$ bases have this type.

## Direction and height of a return

Take an inter-atom base $`P`$ in $`A`$ whose two apices form a pair $`Q`$ in a single atom of its slanted partner $`B`$. For all but $`o(m^2)`$ such bases, $`Q`$ itself has two apices. They must both be short, since a supplied pair of this type is not medium-eligible and its bisector is nearly transverse, ruling out long apices. By the same-atom exception estimate of the compatibility note, these apices form an inter-atom pair $`P'`$ inside $`B`$. The segments $`P`$ and $`P'`$ are exactly parallel, since both are perpendicular to $`Q`$. Both transfers are injective: a pair of apices has only one possible base in general position.

For all but $`o(m^2)`$ input bases, the pair $`P'`$ also has two long apices, given the midpoint-gap condition. The line of their pair is parallel to $`Q`$, so the center-direction separation rules out the other long partner of $`B`$: the line through any internal midpoint in $`B`$ and an opposite retained point is within $`O(R/D)`$ of that partner's actual center axis. Hence the apices of $`P'`$ form a pair $`Q'`$ in a single atom of $`A`$, again using the slanted matching. All discarded bad outputs cost only a subquadratic number of input bases, by injectivity. Repeating this argument any fixed number of times preserves all but $`o(m^2)`$ of the inputs, and the resulting inter-atom bases alternate between $`A`$ and $`B`$ at one exact direction. This statement does not require a long finite path to close into a cycle.

Project onto the unit direction of $`P`$ and $`P'`$, oriented consistently with the common transverse direction. Divide by $`r`$ and denote the atom heights by $`a_0<a_1`$ and $`b_0<b_1`$, using the same global origin. The packet radii are $`o(r)`$ after localizing around the two supported positions. Each height gap tends to its cloud's positive transverse gap, since the direction of the bases tends to the common transverse direction. The lines of $`Q`$ and $`Q'`$ are level sets of this projection. The first contains the midpoint of $`P`$, and the second contains the midpoint of $`P'`$. For some indices $`s,t\in\{0,1\}`$,
```math
 b_s=(a_0+a_1)/2+o(1),
 \qquad
 a_t=(b_0+b_1)/2+o(1).
```
Thus the positive gaps $`a_1-a_0,\ b_1-b_0`$ have the same limit, and the selected indices $`s,t`$ are opposite. This conclusion applies to any slanted pair that carries a positive fraction of the slanted pins; at least one such pair exists. Positive high medium mass aligns the gaps within each of the two coarse sides, so all four binary gaps are equal.

## Why general position does not already rule it out

The exact integer motif below realizes a four-step apex-pair cycle without three collinear or four concyclic points. List the points in pairs in the displayed order, and map each base pair to the next pair cyclically:
~~~text
(0,-200)    (0,200)
(9990,0)    (10010,0)
(10000,3)   (10000,401)
(-13,202)   (13,202)
~~~
Each next pair lies on the preceding pair's perpendicular bisector. An exhaustive check of the 56 orientation determinants and 70 circle determinants is included in [the standard-library verifier](check-slanted-apex-motif.py). This is a local incidence witness, not a crescent and not a realization of all the rank budgets. It shows that forbidding even a short cycle using general position alone cannot complete the argument.

The synchronized-gap constraint and the cyclic transfer leave the full [Erdős #217](https://www.erdosproblems.com/217) open.
