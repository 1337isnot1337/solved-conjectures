# Klotz’s question on avoiding a linear equation

Choose a fixed homogeneous linear equation with integer coefficients. Use positive integers and allow variables to repeat. Call a set free if no choice of its members solves the equation. How much of the harmonic series can one free set retain?

For example, to avoid $`x+y=z`$ one may take all odd numbers. They retain half the harmonic series in the limit. For a general equation the optimal proportion is harder to determine.

## Result

Let $`H_A(N)=\sum_{n\le N,\ n\in A}1/n`$. Write $`L(N)`$ for the largest possible value of $`H_A(N)`$ over free sets. The [written proof](proof.md) gives

```math
 \boxed{
 \sup_{A\ \mathrm{free}}\liminf_{N\to\infty}\frac{H_A(N)}{\log N}
 =
 \sup_{A\ \mathrm{free}}\limsup_{N\to\infty}\frac{H_A(N)}{\log N}
 =
 \lim_{N\to\infty}\frac{L(N)}{\log N}
 } .
```

The first equality answers [Klotz’s question on p. 23](https://matwbn.icm.edu.pl/ksiazki/aa/aa32/aa3213.pdf#page=5) for a single Diophantine equation. The last expression lets one choose a new set for every cutoff. Its limit exists, and a single free set with a logarithmic density can get arbitrarily close to it. The common value can be computed to any prescribed accuracy in principle. The proof gives no practical running time or guarantee that a single set attains the supremum.

## Why repeating a finite set is difficult

Separate copies can introduce solutions involving several different scales. The [limit argument](scale-limit.md) tracks all frequencies needed to count solutions and identifies those that persist in logarithmic averages. The proof then uses the two largest terms of a potential solution to control interactions with earlier copies. After this step the construction needs just a finite list of rational intervals for each residue class, repeated at a fixed geometric scale.

[Proof](proof.md) · [Limit argument](scale-limit.md) · [Source and prior work](prior-art.md) · [Verification and scope](audit.md)

Written result with a self-check. No independent review or external refereeing has been completed.

**Lean status:** partial. [`KlotzLinearEquation.lean`](../../lean/Conjectures/KlotzLinearEquation.lean) proves for every equation that the limit exists and bounds both suprema by it, and proves the full equality when the coefficients sum to zero, have one sign, or include at most two nonzero entries. The main mixed-sign case is not formalized. See the [formalization scope](FORMALIZATION.md).
