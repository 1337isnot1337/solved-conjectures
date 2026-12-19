# The gluing test is complete at sufficiently large good primes, including nonsplit primes

Partial checkpoint for Erdős #324, issue #1202. This extends the [split-prime result](dot1-pure-quintic-tangent-square-classes.md) to **all** sufficiently large good primes. It also identifies why extending the parity sieve indefinitely need not help.

Use a nonempty selection of the quotient morphisms $`F_i:C\to E_i`$, and let $`Q_i\in E_i(\mathbb Q)`$ represent target cosets modulo $`2E_i(\mathbb Q)`$. Assume their zero-root classes match the expected $`[q],[q],[(q+4)/5]`$, as every genuine lift requires. Then the following are equivalent:

1. Their normalized nonzero-root classes in the [tangent comparison](dot1-pure-quintic-tangent-square-classes.md) coincide in $`K^*/K^{*2}`$, where $`K=\mathbb Q(\sqrt d,\sqrt{-q})`$, $`d=4(1-q)/5`$.
2. The tuple is attained modulo doubles by a point of $`C(\mathbb F_p)`$ for every sufficiently large good rational prime, including nonsplit primes.

If the comparison fails, a positive density of good primes reject the tuple, already among the split primes.

## Proof

On $`E_i:y^2=x(x^2+b_ix+B_i)`$ write $`\Delta_i=b_i^2-4B_i`$. In $`\mathbb Q(C)`$, $`x(F_i-Q_i)=M_i`$ is a square by the rational 2-isogeny descent homomorphism: its class is the product of the matching classes of $`F_i`$ and $`Q_i`$. Let $`w_i^2=M_i`$ and $`N_i=y(F_i-Q_i)`$. The two preimages under the [dual 2-isogeny](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf#page=350) have x-coordinates
```math
 R_i^\pm=b_i+2M_i\pm2N_i/w_i,\qquad R_i^+R_i^-=\Delta_i .
```
For instance this follows by solving $`4M_i=X-2b_i+\Delta_i/X`$. Halving under multiplication by 2 means taking one of these two preimages, then lifting under the forward 2-isogeny. Its two degree-two branches are therefore the quadratic extensions defined by $`\sqrt{R_i^\pm}`$.

If $`e_i=-b_i/2+\beta_i`$ and $`4\beta_i^2=\Delta_i`$, direct substitution gives
```math
 M_i-e_i=\frac{(R_i^+-2\beta_i)^2}{4R_i^+}.
```
Consequently over $`K(C)`$ the class of $`R_i^+`$ is the class of $`x(F_i-Q_i)-e_i`$. The tangent comparison computes exactly when all these classes agree there: the function-valued part cancels and the remaining ratio is the normalized class ratio in $`K^*/K^{*2}`$. A constant is square in $`K(C)`$ exactly when square in $`K`$, by geometric integrality.

Over $`\overline{\mathbb Q}(C)`$, all the $`R_i^+`$ define the same nontrivial quadratic cover. Thus $`R_i^+/R_j^+=c_{ij} f_{ij}^2`$ for some $`c_{ij}\in\mathbb Q^*`$ and $`f_{ij}\in\mathbb Q(C)^*`$: a geometric square root is multiplied by signs under Galois, and division by a constant square root with that character makes it rational. Choose coherent constants $`c_i`$ relative to one reference branch, so $`c_{ij}=c_i/c_j`$ modulo squares. The three discriminant classes are $`[d],[-d/q],[-q]`$; their product is 1, and **each pair** generates the field $`K`$. Therefore equality of the normalized classes in $`K^*/K^{*2}`$ means precisely that each $`[c_i/c_j]`$ belongs to the span of $`[\Delta_i],[\Delta_j]`$ in $`\mathbb Q^*/\mathbb Q^{*2}`$.

At a good prime away from the finitely many places needed to reduce these identities, the rational points on the tuple's cover can come from any sign choices. Switching $`R_i^+`$ to $`R_i^-`$ multiplies its class by $`\Delta_i`$. Let $`\chi_p`$ be the Legendre character in additive notation. The simultaneous branches have a geometrically connected degree-two component defined over $`\mathbb F_p`$ if and only if one can choose bits $`\varepsilon_i`$ making
```math
 \chi_p(c_i)+\varepsilon_i\chi_p(\Delta_i)
```
the same for all $`i`$. This is always possible under the pairwise span condition: entries with $`\chi_p(\Delta_i)=1`$ are freely adjustable, and any two fixed entries agree since their ratio lies in the span of their two discriminants. The resulting component has genus five and hence points for $`p>100`$ by Hasse–Weil. This proves the nonsplit direction. If the pairwise span criterion fails, the earlier split-prime Chebotarev argument provides a positive density of rejections. No assertion is made for the finite exceptional set or primes of bad reduction.

## Consequence for the surviving cases

Checked the rational zero-root classes in PARI/GP for all 16 corrected masks at 81/11 and all four at 81/41 remaining after the tangent comparison. All match. Thus those masks survive **every sufficiently large good prime** by the theorem, not only the previously tested split primes. More tests of the same mod-2 type cannot be relied on to finish these ratios. One needs genuinely new constraints such as bad-place tests or higher descent; no rational point or full Sidon result is claimed.
