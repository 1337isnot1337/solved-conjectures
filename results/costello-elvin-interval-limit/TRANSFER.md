# Transferring finite lists of pattern counts

[Main theorem](PROOF.md) · [Orbit lemma](ORBITS.md)

This proves the lemma of [Section 2 of the main proof](PROOF.md#2-the-step-for-nonproportional-forms). The input is a sequence of colorings $`c_N`$ with alphabet $`[a]`$, and a finite list of tests. For one test write $`z\in\mathbb Z^d`$, $`R`$ for the bounded convex polytope, $`E`$ for the permitted residues modulo $`b`$, and $`\psi_1,\ldots,\psi_m`$ for its pairwise nonproportional nonzero integral linear forms, taking values in $`(0,1]`$ on $`R`$.

For a map $`f`$ from $`[N]`$ to the probability simplex in $`\mathbb R^a`$ and a word $`w\in[a]^m`$, the test value is

```math
 T_N(f)=N^{-d}
 \sum_{\substack{z/N\in R\\ z\bmod b\in E}}
 \prod_{j=1}^m f_{w_j}(\psi_j(z)).
 \tag{1}
```

A coloring is identified with its vector of indicator functions. The same product convention defines test values for simplex-valued tables, by replacing the sum in (1) by the residue average and integral of [the orbit lemma, (2)](ORBITS.md), retaining the residue restriction and using a period divisible by $`b`$. For deterministic tables these are exactly the limits by Riemann summation. The normalization here is by $`N^d`$, without division by the volume.

## 1. Uniformity controls the tests

Take $`k\ge4`$ with $`k\ge m-1`$ for every test. Use the interval $`U^k[N]`$ norm, namely the cyclic $`U^k`$ norm of the extension by zero divided by that of $`\mathbf{1}_{[N]}`$ in a cyclic group of prime order $`p`$ sufficiently large compared to $`N`$. For definiteness take $`CN<p<2CN`$, with a fixed sufficiently large $`C`$, using Bertrand's postulate. The normalization is independent of such $`p`$, since cubes supported on the interval lift uniquely from their vertices at the origin and the $`k`$ unit directions. Taking $`C>2^{k+2}`$ more than suffices. The cyclic norm to power $`2^k`$ is the mean over $`x,h_1,\ldots,h_k`$ of the product at $`x+\omega\cdot h`$ for $`\omega\in\{0,1\}^k`$, conjugating factors of odd weight.

For every tolerance there is a $`\delta>0`$ such that replacing $`f`$ by $`f'`$ with

```math
 \max_j\|f_j-f'_j\|_{U^k[N]}\le\delta
```

changes every test value by less than the tolerance for large $`N`$. Here is a proof including the region and congruence conditions.

Telescope the product in (1). Extend the functions by zero and view $`z`$ in $`\mathbb F_p^d`$, using centered representatives. Take $`C`$ large enough that the region and all its form values fit without wraparound. The normalizing ratio $`(p/N)^d`$ is bounded. The weight for the region and residue restriction is approximable to any fixed mean absolute error on the group by a linear combination of characters with bounded sum of absolute coefficients, uniformly in large $`N`$.

Indeed, expand the residue restriction in its finite Fourier series. For each frequency $`u/b`$ round $`pu/b`$ to a nearest integer vector $`h`$. Its phase on centered representatives factors into the group character of frequency $`h`$ and $`\exp(2\pi i(pu/b-h)\cdot z/p)`$, with bounded remaining frequency in the variable $`z/p`$. The region in that variable is $`(N/p)R`$, inside the open centered cube with a fixed margin. Smooth its indicator across a sufficiently thin fixed boundary layer. The grid mass in such a layer is $`O_R(\text{thickness}+1/p)`$ by covering the faces by slabs. The resulting products with the remaining phases are uniformly bounded and equicontinuous on the torus. They have uniform trigonometric approximations of bounded degree, for instance by a common Fejér convolution. This proves the weight assertion, also for omitted faces. Lower-dimensional regions contribute $`o(1)`$ directly.

For each group character the normalized cyclic average of the product times this character is bounded by the cyclic $`U^k`$ norm of the difference factor, say at form $`\psi_i`$. For every other form $`\psi_j`$ choose a direction $`v_j`$ with $`\psi_j(v_j)=0`$ and $`\psi_i(v_j)=1`$ modulo $`p`$. This is possible for large $`p`$ by pairwise independence. Pad to $`k`$ directions with any vectors on which $`\psi_i`$ equals 1. In each step average along the direction, drop the invariant factor of modulus at most one by Cauchy–Schwarz, and square, giving a product of translates and their conjugates with a new uniform increment along that direction. More explicitly, for a bounded invariant factor $`B`$ of modulus at most one and the remaining product $`D`$, one uses

```math
 |\mathbb E_z B(z)D(z)|^2
 \le \mathbb E_z|\mathbb E_u D(z+uv)|^2
 =\mathbb E_{z,h}D(z+hv)\overline{D(z)} .
```

Previous increments may be averaged outside by the same inequality. All translates of the next factor are still invariant in its direction. Padding uses $`B=1`$. The character disappears after two differences. The surviving cube average is exactly the one defining the cyclic norm to power $`2^k`$ since $`\psi_i(z)`$ and the scalar increments are independent uniform variables. The cyclic norm of the zero extension is at most the interval norm. Choosing the weight error first and then $`\delta`$ proves the assertion.

## 2. A joint simplex approximation

Fix this $`\delta`$. We use the [Green–Tao–Ziegler inverse theorem, Conjecture 1.2 proved in Theorem 1.3](https://arxiv.org/pdf/1009.3998#page=3), with $`s=k-1\ge3`$. A real function bounded by one with interval $`U^k`$ norm at least $`\delta`$ has correlation at least some $`\rho=\rho(k,\delta)>0`$ with a real function

```math
 u(n)=F(g^n x),\qquad |F|\le1,
```

where $`G/\Gamma`$ belongs to a fixed finite collection of connected simply connected nilpotent groups modulo cocompact lattices, $`g\in G`$, $`x\in G/\Gamma`$, and the Lipschitz norm of $`F`$ is bounded in terms of $`k,\delta`$. We take a phase and real part to make the correlation real and positive.

Start with the uniform probability vector at every $`n`$ and call the current map $`p_N`$. If some coordinate of $`c_N-p_N`$ has interval norm above $`\delta`$, use its correlating function $`u`$ and replace $`p_N(n)`$ by the Euclidean projection onto the simplex of

```math
 p_N(n)+\rho u(n)e_j
```

in that coordinate. The mean squared Euclidean error decreases by at least $`\rho^2`$, by expansion before projection and the nonexpansiveness of projection fixing the target. The initial error is at most one, so a bounded number of updates suffices. This keeps all output coordinates nonnegative and summing to one without any separate estimates on their sum.

Pass to a subsequence with the same number and choices of nilmanifolds and updated coordinates. A product nilmanifold realizes the entire output as

```math
 p_N(n)=F_N(a_N^n\Gamma).
 \tag{2}
```

Indeed take representatives of the starting points in fixed compact sets and use $`g^n h=h(h^{-1}gh)^n`$ to absorb each initial translate in its observable. Left translation by this compact set has uniformly bounded Lipschitz constants. The finitely many updates and projections give uniformly Lipschitz, simplex-valued $`F_N`$. If there are no updates use the trivial group. By compactness take $`F_N\to F`$ uniformly along a further subsequence. Section 1 already bounds the error in (1). No uniformity estimate for the later periodic approximations is needed.

## 3. Finite deterministic tables

Apply the [orbit lemma](ORBITS.md) to (2) and every test. It gives, on a further common subsequence, continuous-in-$`t`$ simplex tables

```math
 P_N(c,t)=F_N(U_N(c,t)),\qquad c\in\mathbb Z/Q_N\mathbb Z,\quad 0\le t\le1 ,
```

whose test values by residue averaging and integration differ from $`T_N(p_N)`$ by $`o(1)`$. Each product in a test is a uniformly convergent sequence of continuous observables of the joint orbit. The moduli include each $`b`$.

For a **fixed** such table one may make all the test errors arbitrarily small by replacing it with a deterministic table. First approximate uniformly by step probabilities on $`L`$ equal intervals, taking $`L`$ sufficiently large for the finitely many residues. Then choose a single independent color for each residue and interval pair with those probabilities.

In the first moment of a test, the product formula is exact unless two queries use the same cell. This requires $`|\psi_i(y)-\psi_j(y)|\le1/L`$ for some $`i\ne j`$, a set of volume $`O(1/L)`$ in $`R`$ since the difference is nonzero. For the variance, two copies of the test are independent for fixed integration variables and residues whenever their sets of queried cells are disjoint. Overlap requires $`|\psi_i(y)-\psi_j(y')|\le1/L`$, with volume $`O(1/L)`$ in $`R^2`$ since each form is nonzero. The integrands are bounded by one. Thus the bias from rounding and the variance are $`O(1/L)`$ even after averaging over residues. Chebyshev and the finite union bound give a single deterministic table with the desired errors.

Finally pass to a subsequence on which the original finite vector of test values converges. In Section 1 use less than a quarter of the desired tolerance. Pick one sufficiently late member so that the periodic approximation error and the variation of the original test vector on the remaining tail are each less than a quarter. Round this one table with errors below a quarter. Its limiting values then approximate the original tests on that entire tail. This proves the transfer lemma.
