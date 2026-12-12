# A limit on fixed finite-field tests for admissible matchings

[Problem and sources](README.md) · [Matching criterion](matchings.md) · [Mixed-field construction](mixed-fields.md)

The earlier [alternating construction](matchings.md) and the mixed-field construction both assign intercell pairs using a fixed list of tests with zero diagonal. An edge must be nonzero in some test. Padding the points with extra coordinates and using more tests of the same kind has an intrinsic limitation, even if the fields have different characteristics.

**Proposition.** Fix a finite list of finite fields, allowing repetitions. On $n$ indices consider one zero-diagonal matrix over each field, each of rank at most $d\ge 2$. Join distinct indices if the entry is nonzero in some matrix, assuming the matrices are symmetric. The clique number is at most
```math
 \exp\left(O\left(\frac{d}{\log(2+d)}\right)\right)
```
with the constant depending only on the list. If all characteristics are equal the bound is polynomial in $d$. In particular, when $d=O(\log n)$ there are at least $n^{2-o(1)}$ uncovered unordered pairs.

For a bilinear test the rank is at most the vector dimension. For $Q(X_i-X_j)$ with $Q$ quadratic it is at most the dimension plus two, by polarization. Taking any fixed linear coordinate over the prime field costs at most a constant factor in rank. This includes the projections from the four-element field in the [45-color proof](mixed-fields.md). Thus these tests cannot cover all pairs at logarithmic dimension, regardless of how the points are labeled. The argument needs the rank condition. An arbitrary admissible matching partition need not come with such a representation.

## One characteristic

Expand the matrices into prime-field coordinates. A matrix of rank $d$ over an extension of degree $e$ factors as $UV$ with inner dimension $d$. For each coordinate functional, each summand of the product has coordinate matrix of rank at most $e$, by expanding the first factor in a field basis. This gives a fixed list of prime-field matrices of rank at most $O(d)$.

Suppose there are $t$ such matrices $A_j$ over the same field of prime order $p$. On a clique the matrix with entries
```math
 \prod_{j=1}^t(1-A_j(x,y)^{p-1})
```
is the identity. Its rank is at most $\prod_j(1+\mathrm{rank}(A_j)^{p-1})$, since entrywise multiplication tensors the row and column factors. This proves the polynomial bound.

## More than one characteristic

This is an application of the biased-matrix argument of [Bhowmick, Dvir and Lovett, Lemma 6.3](https://www.cs.princeton.edu/~zdvir/papers/BDL12.pdf#page=21). Their proof concerns matching vector families modulo integers. We give the reduction for a list of tests to account for several independent tests in the same characteristic. The polynomial Freiman–Ruzsa assumption of that lemma follows from [Gowers, Green, Manners and Tao](https://arxiv.org/abs/2404.02244) for bounded torsion. For its difference-set formulation, $|A-A|\le K|A|$ implies $|A+A|\le K^2|A|$ by the Plünnecke–Ruzsa inequality.

Restrict to a clique, retaining the property that all distinct indices are separated. For each prime $p$, group the prime-field entries into a vector $a_p(x,y)$ of fixed length $t_p$. Track the rank of **every** matrix
```math
 R_{p,\ell}(x,y)=\ell(a_p(x,y))
```
for a linear functional $\ell$ on $\mathbb F_p^{t_p}$. These are finitely many ranks, initially $O(d)$, which never increase when we restrict the index set.

At any stage let $s$ be the number of remaining indices and $V_p$ the span of all current $a_p(x,y)$. Set $G=\prod_p V_p$ and $H=\prod_p p^{t_p}$. Stop if $s\le 2H$. Otherwise for independent uniform indices $x,y$ the probability of the zero tuple is $1/s$. By character orthogonality there is a nontrivial character of $G$ whose expectation at the tuple has absolute value at least
```math
 \frac{1-|G|/s}{|G|-1}\ge \frac1{2H}.
```
The nontrivial components of this character have the form $\exp(2\pi i\ell_p/p)$, extending each functional to the ambient coordinate space. Each corresponding matrix $R_{p,\ell_p}$ is nonzero by the definition of $V_p$.

Let $h$ be the product of the primes of these nontrivial components. Over the integers modulo $h$ form
```math
 W=\sum_{p\mid h}(h/p)R_{p,\ell_p}.
```
The biased character is now $\exp(2\pi i W/h)$. The factorization rank of $W$ is exactly $r=\max_{p\mid h}\mathrm{rank}(R_{p,\ell_p})$. Reduce any factorization modulo each $p$ for one inequality. For the other, pad field factorizations to inner dimension $r$ and lift both factors by the Chinese remainder theorem, absorbing the nonzero scalars in the factors.

If $r=1$, for a selected prime there are at most $p$ different rows in its rank-one matrix. Keep a largest equal-row class. Its principal submatrix is zero because the diagonal is zero.

For $r\ge2$ apply the submatrix lemma above, taking its primitive root of order $h$ and its ambient modulus $m=4H$. Thus $h\mid m$ and the bias exceeds $2/(3m^{3/2})$. The factor lists can be made repetition-free by padding row factors and column factors with distinct identifiers in two disjoint sets of new coordinates, with zeros in the opposite factors. This changes neither the product nor its factorization rank. We obtain a constant rectangle $I\times J$ for $W$ with
```math
 \min(|I|,|J|)\ge s\exp(-O(r/\log(2+r))).
```
Here the implicit constant is uniform because the moduli are bounded in terms of the fixed list.

Choose a prime attaining $r$. Its matrix is constant on this rectangle. In a rank-$`r`$ factorization the span of the row factors on $I$ annihilates every difference of two column factors on $J$. Consequently the dimensions of the row span on $I$ and column span on $J$ sum to at most $r+1$. Keep either $I$ or $J$ as the new **common** index set, taking the smaller dimension. The selected rank on the new principal submatrix is at most $(r+1)/2$.

Each step reduces one tracked positive rank by a factor at most $3/4$ or makes it zero. Charge its logarithmic size loss to that rank. The charges per functional sum to $O(d/\log(2+d))$. Indeed the selected ranks decrease geometrically, and those below $\sqrt d$ contribute only $O(\sqrt d)$. Summing over the fixed list of functionals and using the stopping size proves the clique bound. Finally, Turán's theorem with clique bound $K$ leaves at least $n^2/(2K)-n/2$ pairs uncovered.

This is a restriction on a method for [issue 852](https://github.com/1337isnot1337/solved-conjectures/issues/852). It leaves the general Ramsey question open. Written research note, 12 December 2026. No independent review or Lean verification.
