# Alon–Tarsi conjecture: signed autotopism strata and cyclic quotient counts

**Restricted calculations only.** The original written self-audit covers signs and lift counts on selected symmetry strata. A later [partial Lean formalization](FORMALIZATION.md) checks results from Sections 1 to 3. The calculation leaves open whether the remaining squares cancel this contribution. The unrestricted even-order conjecture remains open. No independent review or priority claim.

## 1. Sign on a fixed autotopism stratum

Write $`\rho_i`$ for the column-to-symbol permutation of row $`i`$, and $`\kappa_j`$ for the row-to-symbol permutation of column $`j`$. If $`(\alpha,\beta,\gamma)`$ fixes the Latin square, then

```math
\rho_{\alpha i}=\gamma\circ\rho_i\circ\beta^{-1},\qquad \kappa_{\beta j}=\gamma\circ\kappa_j\circ\alpha^{-1}.
```

Put $`f=\mathop{\mathrm{sgn}}(\beta)\mathop{\mathrm{sgn}}(\gamma)`$ and $`g=\mathop{\mathrm{sgn}}(\alpha)\mathop{\mathrm{sgn}}(\gamma)`$. On an $`\alpha`$-cycle of length $`q`$, multiplying all row signs gives
$`(\mathop{\mathrm{sgn}}\rho_i)^q f^{q(q-1)/2}`$ for a cycle representative $`i`$. The analogous column factor uses $`g`$. Thus only odd-length row and column cycles require a representative sign; all other factors are explicit from the cycle lengths. If an odd $`\alpha`$-cycle exists then $`f=1`$ by following its sign recurrence around the orbit, and similarly an odd $`\beta`$-cycle forces $`g=1`$.

In particular, if every row cycle of $`\alpha`$ and every column cycle of $`\beta`$ is even, the Alon–Tarsi sign is constant on the entire nonempty fixed stratum:
```math
\epsilon(L)=(\mathop{\mathrm{sgn}}\alpha\,\mathop{\mathrm{sgn}}\beta)^{n/2}.
```
Indeed $`q(q-1)/2\equiv q/2\bmod2`$ for every even $`q`$, and the two sums of $`q/2`$ are each $`n/2`$. No restrictions on the cycle lengths of $`\gamma`$ are required for this sign calculation. In particular if the two outer permutations have the same cycle type, the stratum is even. Thus the signed contribution of one such fixed stratum has no internal cancellation, but strata generally overlap and this does not give a sign for the total.

## 2. A uniform cyclic quotient skeleton

Fix all three permutations by choosing labels $`(i,x)`$ with $`i\in[m]`$, $`x\in\mathbb Z/d\mathbb Z`$ in each of the three roles and taking the common shift $`x\mapsto x+1`$. Here $`n=md`$. Equivariance is equivalent to specifying entries on representatives with row phase zero:
```math
L((i,x),(j,x+a))=(K_{ij a},x+z_{ij a}).
```
The quotient skeleton records only the symbol orbit $`K_{ij a}`$ for every $`(i,j,a)`$. Regard slot $`(i,j,a)`$ as an edge between row orbit $`i`$ and column orbit $`j`$, labeled $`a`$, and colored by $`K_{ij a}`$. A legal lift assigns an edge phase $`z`$. Within every color, the graph is $`d`$-regular on the two orbit sets, and the phases meeting each row orbit are precisely all residues $`z`$ while those meeting each column orbit are precisely all residues $`z-a`$. Conversely, those conditions are sufficient: in a specified row the symbol phases differ by a fixed row phase from the stated row condition, and in a specified column they differ by its phase from the stated column condition. Hence the edges of each color can be lifted independently.

For each color, summing all row phases and subtracting summed column phases shows $`\sum_{\rm color} a=0\bmod d`$. Summing colors gives $`m^2d(d-1)/2=0\bmod d`$. For even $`d`$ this forces $`m`$ even. This last existence obstruction is known from Stones–Vojtěchovský–Wanless, Theorem 5.2; the skeleton argument also gives it color by color.

Within any connected component of one color, add the same constant to all its phases. The action is free and preserves legality, independently in all components. Thus for a given skeleton, the number of lifts is divisible by $`d^C`$, where $`C`$ is the total component count over all colors. In particular every nonempty skeleton stratum has this divisibility. For even $`d`$ all lifts are even by Section 1.

## 3. Exact count for the involution

For $`d=2`$ every color graph is a union of cycles, allowing a double edge as a cycle. Any component may be solved by starting with one binary phase and propagating the constraints. At a row the edge phases must differ, and at a column the values of $`z-a`$ must differ. Going once around a cycle is consistent precisely when its sum of labels $`a`$ is even: the constant flips from the row and column constraints contribute an even number, and the remaining correction is the sum of edge labels. The two possible starting phases then give exactly two assignments, without any further constraints. Therefore the exact contribution of a skeleton is zero if **one component** has odd label sum, otherwise $`2^C`$ (all even signs). The component test is stronger than testing only the total for its color.

One explicit valid skeleton for every even $`m`$ uses $`K_{ij0}=i+j`$, $`K_{ij1}=i+j+1`$ modulo $`m`$. In each color the two perfect matchings differ by a cyclic shift of one, forming one cycle with exactly $`m`$ edges of label one. Thus this skeleton gives exactly $`2^m`$ fixed even squares. The same construction makes the component exponent $`C=m`$ possible, so the per-skeleton divisibility cannot be strengthened universally, regardless of additional divisibility after summing over skeletons.

## 4. An exact positive subclass count for every even quotient size

Let $`m`$ be even, let $`P`$ be any labeled Latin square of order $`m`$, and let $`\tau`$ permute its rows. Take $`K_{ij0}=P_{ij}`$ and $`K_{ij1}=P_{\tau(i),j}`$. For a fixed color, its label-zero edges define a bijection $`f`$ from row orbits to column orbits. The label-one edges use $`f\circ\tau`$, so alternating a one-edge and a zero-edge traverses $`\tau`$ (or $`\tau^{-1}`$ in the other direction). The colored components therefore have exactly the cycle lengths of $`\tau`$, counted in label-one edges. The skeleton is viable exactly when all cycles of $`\tau`$ are even, and contributes $`2^{m c(\tau)}`$ squares, with $`c(\tau)`$ its cycle count. Distinct $`(P,\tau)`$ give distinct skeletons: recover $`P`$ from the zero layer and match the distinct ordered rows of $`P`$ to the one layer to recover $`\tau`$.

Writing $`\mathcal L_m`$ for all labeled Latin squares of order $`m`$, the exact positive contribution of this particular subclass is
```math
|\mathcal L_m|\, m!\,\binom{2^{m-1}+m/2-1}{m/2}.
```
The permutation cycle enumerator is $`\sum_{\tau\,:\,\text{all cycles even}}x^{c(\tau)}=m![z^m](1-z^2)^{-x/2}`$ by the ordinary cycle-index exponential formula for labeled permutations. Take $`x=2^m`$. This counts only the explicitly aligned pairs of layers, not every viable quotient skeleton or every Latin square of order $`2m`$, and supplies no upper bound on cancellation outside the stratum.

## Prior work and remaining obstruction

- [Janssen, On even and odd Latin squares](https://doi.org/10.1016/0097-3165(95)90115-9) studies parity under isotopy and coordinate permutations. Equations in Section 1 apply the elementary sign transformations within each fixed orbit.
- [Stones, Vojtěchovský and Wanless](https://arxiv.org/abs/1509.05655) study compulsory cycles, contours and existence, including the even $`m`$ condition above. Our counts concern fixed, labeled quotient skeletons, not counts of isotopy classes.
- [Stones and Wanless, How not to prove the Alon–Tarsi conjecture](https://users.monash.edu.au/~iwanless/papers/AlonTarsiNMJ.pdf) is a caution about drawing an unrestricted conclusion from parity/isotopy strata. [Bérczi](https://arxiv.org/abs/2603.06692) examines sign-reversing involutions and residual bias. Recent [Jünemann prime-offset](https://hexagonmath.org/2611.01286v1) and [twice-prime](https://aixiv.online/abs/2612.02953) work concerns arithmetic families rather than the all-even-orders statement. [Recent congruence limitations](https://hexagonmath.org/2611.01164v1) also distinguish a modular test from general nonvanishing.
- A direct sign-preserving involution on labeled squares gives a congruence modulo two between the unrestricted signed sum and the fixed-stratum sum. This is too weak: every nonzero involution-skeleton contribution above is already even. Neither a stronger congruence on the **normalized** signed count nor a bound on the opposite-sign strata is proved. No priority claim.

Audit: $`a`$ is column phase minus row phase, so the column condition is $`z-a`$; changing all phases of one component changes no residues' distinctness. A parallel-edge two-cycle obeys the same consistency condition. The sign exponent $`n/2`$ comes from each of the two outer permutations separately, not from the number of quotient colors.
