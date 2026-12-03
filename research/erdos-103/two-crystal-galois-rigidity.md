# Two-crystal resonances give a common conjugate framework

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. The [two-crystal angle-gap note](two-crystal-angle-gap.md) established a bounded-height resonance for finite multiplicity. This note describes the simultaneous constraints it imposes on **all** active contacts and diameters, and gives a direct norm count for their possible displacement vectors.

Keep the notation of that note: $`K=\mathbb Q(\sqrt{-3})`$, $`L=\mathbb Z[\zeta]`$, $`t=e^{i\theta}`$, and each displacement in the spanning tree coordinates is $`z+tw`$, $`z,w\in L`$. Let $`C=|z|^2+|w|^2`$ and $`B=w\bar z`$. At a finite-multiplicity optimizer there are $`A\ne0`$ in $`L`$ and $`k\in\mathbb Z`$ such that
```math
                 A t^2-kt+\bar A=0.
```
The coefficient may be taken with $`|A|\le2q(D+q)`$, for the path bound $`q`$ from the preceding note.

## Commensuration or a common mirror

If $`t\in K`$, then $`At\in L`$: it lies in $`K`$ and satisfies the monic integer equation $`X^2-kX+|A|^2=0`$. Hence $`tL\subset A^{-1}L`$, and the packing is in a single explicitly bounded-denominator triangular lattice after translation.

If $`t\notin K`$, the equation is irreducible over $`K`$. Every relation $`2\Re(tB)=j`$, with $`B\in K,\ j\in\mathbb Q`$, is a rational multiple of the first one. Indeed the polynomial $`BX^2-jX+\bar B`$ vanishes at $`t`$. If $`B\ne0`$ it is proportional to the minimal quadratic, and the ratio $`B/A=\bar B/\bar A`$ is fixed by conjugation, hence rational. The zero case is immediate. In particular:

1. All $`B`$ for active unit contacts lie on the same rational line $`\mathbb Q A`$, since $`2\Re(tB)=1-C`$.
2. All $`B`$ for active diameters lie on a single translate of that rational line, by subtracting the reference diameter equation.
3. The other root $`t^\star=\bar A/(At)`$ is also on the unit circle. Replacing $`t`$ by $`t^\star`$ in every formal site placement preserves every active unit length and preserves equality of all active diameter lengths. Their common squared length is the algebraic conjugate of $`D^2`$ under the embedding fixing $`K`$.

The conjugate placement is **not** automatically an optimizer or even a packing: previously slack unit inequalities can fail, and the conjugate diameter value need not equal $`D^2`$. A useful certificate for a proposed conjugate twin, besides slack checks and inequivalence, is $`B_0\in\mathbb QA`$ for the reference diameter, so that $`D^2=C_0+2\Re(tB_0)`$ is fixed under the conjugation. There is no inference of a second optimizer from the quadratic equation alone.

## Norm bound with no unit-log loss

For either case put $`E=K(t)`$, of degree $`d\le4`$ over $`\mathbb Q`$. In the noncommensurate case $`E=K(\sqrt{k^2-4|A|^2})`$, a biquadratic field, because the discriminant is a negative rational integer (zero would put $`t`$ in $`K`$). In either case complex conjugation commutes with every embedding after identifying its image in $`\mathbb C`$. This is immediate for $`K`$ and for the two imaginary square roots that generate the biquadratic case.

For each diameter displacement put $`\gamma=A(z+tw)`$. This is integral: $`At`$ satisfies the monic equation above. All such $`\gamma`$ have the same value of $`\gamma\bar\gamma=|A|^2D^2`$. Hence they have the same positive absolute field norm $`M`$. At every embedding $`|\sigma(A)|=|A|`$, $`|\sigma(t)|=1`$, and $`|\sigma(z)|=|z|`$, $`|\sigma(w)|=|w|`$. Consequently
```math
                          M\le[|A|(D+2q)]^d.
```
Prime-ideal factorization gives at most $`\tau(M)^d`$ ideals of norm $`M`$: for each rational prime $`p`$, there are at most $`d`$ exponents to choose, each at most $`v_p(M)`$. If two of these $`\gamma`$'s generate the same ideal, their ratio is a unit $`\eta`$ with $`\eta\bar\eta=1`$. Since conjugation commutes with all embeddings, all conjugates of $`\eta`$ have modulus one. Such a unit is a root of unity: the integer minimal polynomials of its powers have bounded degree and bounded coefficients, so there are only finitely many possible powers. The root-of-unity group has order at most 12 in degree at most four (use $`\varphi(m)\le4`$). Therefore the number of distinct oriented diameter displacements is at most $`12\tau(M)^d`$, with no auxiliary logarithmic bound for units.

Since $`q\le n-1`$, $`|A|\le2q(D+q)`$, and $`D=O(\sqrt n)`$, this bound is $`n^{o(1)}`$, again excluding sufficiently large finite-multiplicity orders of this particular two-orientation tree type via the [hull endpoint lower bound](hull-endpoint-density.md). The asymptotic exclusion was already available from the general bounded-rank result; the new information here is the common conjugate framework, the simultaneous line constraints, and the direct low-degree norm bound. The model does not cover arbitrary optimizing contact graphs.
