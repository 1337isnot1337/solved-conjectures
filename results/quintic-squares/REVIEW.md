# Review and checks for the even-discriminant theorem

An independent OpenAI Codex reader checked the [complete written proof](https://github.com/1337isnot1337/solved-conjectures/blob/21f361e5758b22ef7fcc98141d75d6bc52b433ae/research/quintic-squares/EVEN.md) on 27 December 2026 at SHA-256 `11376455f826e688d1d93a28bec7dd725371fd68dfc198c16583fc7180adfbf2` and reported no mathematical gap. The review covered [Elgamal’s statement](https://arxiv.org/pdf/2612.22046v2#page=9) and [Elkies’ theorem](https://arxiv.org/pdf/math/9906019#page=1).

The reader checked the ramification and narrow class field argument, invertibility over the order at the chosen prime, the real and imaginary trace coordinates in the duality calculation, and the two ways a repeated factor gives a totally isotropic subspace. The local checks included independence of the lifts, the coset count, self-duality, the action of the polynomial root, retention of both units and the change of characteristic congruence. The last step uses that a characteristic vector of squared length two must spend its entire squared length on those two units. The reading covers even discriminants only.

## Checks by hand

### Ramification

For any positive integer $`a`$ take
```math
 f_a(X)=X(X^2-4a^2)(X^2-16a^2)-2 .
```
This is Eisenstein at two. At $`X=ja`$ for $`j=-5,-3,-1,1,3,5`$, the signs alternate starting with a negative sign. Indeed the values before subtracting two are $`a^5`$ times $`-945,105,-45,45,-105,945`$, respectively. The five real roots are distinct and the reduction is $`X^5`$. The theorem gives multiplicity two throughout this family.

### Even index in an odd-discriminant field

Let $`\beta=2\cos(2\pi/11)`$. The ten primitive eleventh roots of unity pair by inversion, giving five distinct conjugates. Dividing the eleventh cyclotomic equation by its middle power and grouping inverse pairs gives
```math
 g(X)=X^5+X^4-4X^3-3X^2+3X+1 .
```
Its derivative modulo two is $`(X+1)^4`$ and $`g(1)`$ is odd. Thus the field and the power basis of $`\beta`$ have odd discriminants. But $`2\beta`$ has polynomial $`2^5g(X/2)`$, of discriminant $`2^{20}\mathop{\mathrm{disc}}(g)`$. Multiplication by $`2\beta`$ is zero modulo two on the ring of integers, so Section 2 uses its semisimple case even though the polynomial has a repeated factor.

### Odd discriminant

In the square-free case the distinct simple summands are pairwise orthogonal by self-adjointness and Bézout’s identity. Each is nondegenerate because their direct sum is. Every invariant subspace is a sum of some of these summands, so no nonzero one is totally isotropic. This identifies the precise limitation of the argument. It is no obstruction to the existence of a realizing matrix by other means.

The proof and these checks require no computational certificate. The [Lean formalization](FORMALIZATION.md) came later.
