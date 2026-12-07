# When a modular binary collision is already an algebraic collision

Let $`n=\lceil C\ln p\rceil`$ with fixed $`C>0`$, and let $`x\in\mathbb F_p^\times`$ have order at least $`\kappa n`$ for fixed $`\kappa>0`$. Let $`un`$ be the negative logarithm of the largest atom of the sum of independent fair bits on $`1,x,\ldots,x^{n-1}`$. If $`u\le u_0(C,\kappa)`$ and $`p`$ is sufficiently large, there is a nontorsion algebraic unit $`\alpha`$ of degree $`d\le n`$ with a reduction $`\mathbb Z[\alpha]\to\mathbb F_p`$ sending $`\alpha`$ to $`x`$. The same unit compares the collision probabilities for **every** subset of the original positions, including the complete ordinary binary word.

In fact the single modular endpoint of a random ordinary word determines its native endpoint with error tending to zero as soon as $`u\le c'_C/\ln\ln n`$ for a sufficiently small constant $`c'_C>0`$. This applies to all independent bit biases, including deterministic masks. At that threshold the modular and native Shannon entropies differ by $`o(1)`$ total nats. The decoder chooses the lattice point nearest to the mean in a projected fiber, as proved below.

More generally take independent integer differences $`D_i`$, with $`\Pr(D_i=1)=\Pr(D_i=-1)=\theta_i/4`$ and $`\Pr(D_i=0)=1-\theta_i/2`$, where $`0\le\theta_i\le1`$ are arbitrary. Write $`D(T)=\sum_{i<n}D_iT^i`$ and $`J_z=\Pr(D(z)=0)`$. The choice $`\theta_i=1`$ gives differences of two independent fair binary words. Values zero or one give prescribed masks. Intermediate values also give differences of independent Bernoulli bits of parameter $`a_i`$ with $`4a_i(1-a_i)=\theta_i`$. At every eligible prime,
```math
  1\le\frac{J_x}{J_\alpha}
  \le\left(1-\exp\!\left[-\frac{e^{2w}}{4\pi\mathrm e}\right]\right)^{-b},
  \qquad w=\frac{(\ln2)\ln p}{8un},\qquad b\le 2n.                    \tag{1}
```
Consequently the logarithm of this ratio is $`O(n\exp[-c\exp(c_C/u)])`$ for absolute $`c>0`$ and a positive $`c_C`$ depending only on the width constant. Whenever this expression tends to zero, the probability that a modular collision is already native, **conditional on the modular collision**, tends to one, uniformly over the choices of $`\theta_i`$. In particular this holds for $`u\le c'_C/\ln\ln n`$ with a sufficiently small positive $`c'_C`$. The same conditional statement holds after excluding identical words for the full fair law: $`J_x\ge e^{-2un}`$ by the largest atom, while the identical-pair mass is $`2^{-n}`$. This comparison concerns the counting measure on pairs of words that collide. Complete equality of the two word partitions is a stronger conclusion available under a smaller entropy threshold. [Every-prime lift of the full binary partition](certifying-ordinary-binary-growth-by-digit-tests-on-the-original-powers.md#transferring-digit-tests-at-every-prime)

## The projection supplied by the lift

For some $`n\le t\lt2n`$, let $`L_t`$ be the lattice of integral coefficient vectors of length $`t`$ with zero value at $`x`$. The observed-atom lift supplies a rational subspace $`V`$, its orthogonal projection $`\Pi`$ onto $`V^\perp`$, and the lattice $`\Gamma=\Pi L_t`$ of rank $`b`$. Every rank-$`j`$ sublattice of $`\Gamma`$ has determinant at least $`e^{wj}`$. At the chosen width the vectors in $`V`$ are rational polynomial multiples of one primitive polynomial $`D_0`$, which has a marked irreducible monic unit factor vanishing at $`\alpha`$. In particular, for every integral vector $`v\in V`$, one has $`v(\alpha)=0`$. The largest native fair atom is at least $`e^{-2un}`$. A cyclotomic marked factor would instead have negative log largest atom $`\gg\min(\mathop{\mathrm{ord}}_p x,n)`$ on this width-$`n`$ fair word. Choosing $`u_0`$ small enough therefore supplies a nontorsion factor. The observed-atom construction chooses this projection using only the full ordinary fair word. [Lift and determinant bounds](binary-growth-from-the-order-or-a-moving-rational-return.md#lifting-with-the-observed-atom) · [Cyclotomic prefix exclusion](binary-growth-from-the-order-or-a-moving-rational-return.md#separating-a-power-return)

Pad $`D`$ with zeros to width $`t`$, and put $`U=\Pi D`$. Then
```math
 D(\alpha)=0\ \Longrightarrow\ D(x)=0\ \Longrightarrow\ U\in\Gamma,
 \qquad U=0\ \Longrightarrow\ D(\alpha)=0.                             \tag{2}
```
The last implication follows because the kernel of the projection is $`V`$. Thus the projected zero atom is at most the native collision probability. To sum the other projected atoms without losing that prefactor, we use the following estimate.

## Bounding each projected atom relative to the zero atom

Let $`a_1,\ldots,a_N`$ be arbitrary vectors in a real Euclidean space, and let $`U=\sum_i D_i a_i`$ with the independent differences described above. For every real vector $`v`$ and every possible value $`z`$,
```math
 \frac{\Pr(U=z)}{\Pr(U=0)}
 \le e^{-\langle v,z\rangle}
 \prod_i\left[1+\frac{\theta_i}{2-\theta_i}
                    \big(\cosh\langle v,a_i\rangle-1\big)\right].        \tag{3}
```
For a coordinate with retention $`\theta`$, write $`M_\theta(s)=1-\theta+\theta\cosh^2(s/2)`$. Then $`f_\theta(y)=M_\theta(iy)=1-\theta\sin^2(y/2)\ge0`$. The identity $`|\cosh^2((s+iy)/2)|=\cos^2(y/2)+\sinh^2(s/2)`$ gives
```math
 |M_\theta(s+iy)|\le f_\theta(y)+\tfrac{\theta}{2}(\cosh s-1).
```
Apply Fourier inversion on the compact dual of the discrete additive group generated by the $`a_i`$, with exponential tilt $`s_i=\langle v,a_i\rangle`$. After taking absolute values, expand the product of these upper bounds. In the term using the constant correction on a subset $`S`$, the integral of the remaining $`f_{\theta_i}`$ is the zero mass for the sum over $`i\notin S`$. It is at most $`\Pr(U=0)\prod_{i\in S}(1-\theta_i/2)^{-1}`$, because all omitted differences simultaneously vanish with probability $`\prod_{i\in S}(1-\theta_i/2)`$ independently of the remaining sum. Summing the expansion gives (3).

Each bracket in (3) is at most $`\cosh\langle v,a_i\rangle\le\exp(\langle v,a_i\rangle^2/2)`$. Take $`a_i=\Pi e_i`$ for the first $`n`$ standard basis vectors in $`\mathbb R^t`$. Since $`\sum_{i<n}\langle v,\Pi e_i\rangle^2\le\|v\|^2`$, choosing $`v=z`$ gives $`\Pr(U=z)\le\Pr(U=0)e^{-\|z\|^2/2}`$. By (2) this yields
```math
  J_\alpha\le J_x\le J_\alpha\sum_{z\in\Gamma}e^{-\|z\|^2/2}.          \tag{4}
```
The lattice $`e^{-w}\Gamma`$ is weakly stable, meaning every nonzero sublattice has determinant at least one. For the Gaussian sum $`\rho_s(\Gamma)=\sum_{z\in\Gamma}e^{-\pi\|z\|^2/s^2}`$, the weakly stable Gaussian-mass theorem gives $`\rho_s(\Gamma)\le(1-\exp[-e^{2w}/(2\mathrm e s^2)])^{-b}`$. Substituting $`s^2=2\pi`$ proves (1). For example, for large $`p`$ one may take $`c_C=(\ln2)/(8C)`$ in the bound following (1), since $`n\le2C\ln p`$. Any $`c'_C<c_C`$ then makes $`n\exp[-c\exp(c_C/u)]\to0`$ in the indicated range. [Letwin, Reis and Rothvoss, Corollary 4.4 and (4.6)](https://arxiv.org/pdf/2610.29238#page=19)

## Decoding the native value of an ordinary word

Let $`B`$ be the coefficient vector of independent Bernoulli bits with any chosen parameters, padded by zeros to width $`t`$. Put $`Y=B(x)`$, $`W=B(\alpha)`$, $`Z=\Pi B`$, $`m=\mathbb E Z`$ and $`T_\Gamma=\sum_{v\in\Gamma}e^{-\|v\|^2/2}`$. Then
```math
 \Pr(\widehat W(Y)\ne W)\le T_\Gamma-1,\qquad
 0\le H(W)-H(Y)=H(W\mid Y)\le \ln T_\Gamma .                          \tag{5}
```
The bound on $`T_\Gamma`$ is the right side of (1). Here $`H`$ is Shannon entropy in nats and $`H(W\mid Y)`$ is the mean entropy of the conditional native law given the observed residue. In the fair case the error estimates the proportion of all $`2^n`$ binary words.

Given $`Y=y`$, choose an integral coefficient vector of length $`t`$ evaluating to $`y`$ at $`x`$. Its projection determines a coset of $`\Gamma`$ independent of this choice. Select the point of that coset nearest to $`m`$, breaking ties by any fixed rule. If a binary word realizes that point, return its native value, which is the same for every such word by (2). Otherwise declare failure. If the selected point differs from the true $`Z`$, some $`v\in\Gamma\setminus\{0\}`$ satisfies $`\|Z-v-m\|\le\|Z-m\|`$, including ties. This implies $`\langle Z-m,v\rangle\ge\|v\|^2/2`$. The summands of this centered linear combination of independent bits have squared ranges summing to at most $`\|v\|^2`$, because $`v\in V^\perp`$ and only the first $`n`$ coordinates vary. Hoeffding's inequality bounds the probability by $`e^{-\|v\|^2/2}`$. A union bound proves the decoder estimate.

For the entropy estimate, write $`\nu(z)=\Pr(Z=z)`$ on the lattice generated by the projected coordinate vectors. For every $`v\in\Gamma`$ and real vector $`a`$, the Cauchy–Schwarz inequality and the same Bernoulli exponential moment bound give
```math
 \sum_z\sqrt{\nu(z)\nu(z+v)}
 \le e^{-\langle a,v\rangle/2}
     \sqrt{\mathbb E e^{\langle a,Z-m\rangle}\,
            \mathbb E e^{-\langle a,Z-m\rangle}}
 \le \exp[-\langle a,v\rangle/2+\|a\|^2/8].
```
Put $`a=2v`$. In each coset $`c`$ modulo $`\Gamma`$, bound its conditional Shannon entropy by the Rényi entropy of order one half. Averaging and applying Jensen's inequality to the logarithm yields
```math
 H(Z\mid Z+\Gamma)
 \le \ln\sum_c\left(\sum_{z\in c}\sqrt{\nu(z)}\right)^2
 =\ln\sum_{v\in\Gamma}\sum_z\sqrt{\nu(z)\nu(z+v)}
 \le\ln T_\Gamma .
```
The coset is determined by $`Y`$, and $`W`$ is determined by $`Z`$. Thus $`H(W\mid Y)\le H(Z\mid Z+\Gamma)`$. Reduction makes $`Y`$ a function of $`W`$, proving (5).

## Changing the digit alphabet

Let the independent bits instead multiply prescribed integral polynomial columns of width $`n`$, and let $`A`$ be their coefficient matrix. The observed unit and projection still apply. Use (3) with the projected columns and $`v=z/\|A\|_{\mathrm{op}}^2`$, where $`\|A\|_{\mathrm{op}}>0`$ is the Euclidean operator norm. This replaces the exponent $`-\|z\|^2/2`$ in (4) by $`-\|z\|^2/(2\|A\|_{\mathrm{op}}^2)`$, and divides the exponent $`e^{2w}/(4\pi\mathrm e)`$ in (1) by $`\|A\|_{\mathrm{op}}^2`$. This counts the correlations between columns even when they use overlapping powers. For uniform digits from zero to $`Q-1`$ with $`Q`$ a power of two, the ordinary binary expansion gives $`AA^{\mathsf T}=((Q^2-1)/3)I_n`$. Thus the same unit explains a fraction tending to one of all modular collisions of these words whenever $`Q^2\ln n=o(e^{2w})`$. Taking differences with any independent coordinate biases, or fixing any sites in both words to the same digits, also preserves the comparison (1) for the binary alphabet.
