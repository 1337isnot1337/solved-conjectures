# Half-turn systoles in compact arithmetic hyperbolic three-manifolds

The Salem numbers are exactly the numbers $`e^\ell`$ obtained from a systolic geodesic of length $`\ell`$ and rotational holonomy $`\pi`$ in the following family. Take a number field with one complex place and at least one real place, and a quaternion algebra ramified at every real place. Use a torsion-free finite-index subgroup of the projective norm-one group of an order. The resulting arithmetic hyperbolic three-manifolds are closed. The same set of numbers is obtained by allowing all half-turn loxodromic elements in the corresponding orbifolds, including proper powers. Here a Salem number has degree at least four.

The hyperbolic dimension is always three. For a Salem number of degree $`2d`$, the trace field of this construction has degree $`2d`$, signature $`(2d-2,1)`$, and is forced by the length and the half-turn. A uniform positive lower bound for these half-turn systoles would therefore give a uniform Salem gap. The unrestricted reciprocal Mahler problem also permits several expanding complex quartets. [Reduction of the full gap](forcing-even-degree-in-lehmers-problem.md). [Salem numbers and arithmetic hyperbolic three-orbifolds](https://doi.org/10.1007/s00574-021-00270-9).

## The eigenvalue and the quaternion order

Let $`\lambda`$ be Salem, $`t=\lambda+\lambda^{-1}`$, and $`F=\mathbb Q(t)`$. At the specified real embedding put
```math
  \gamma=i\sqrt{\lambda},\qquad s=\gamma+\gamma^{-1},\qquad
  s^2=2-t,\qquad k=\mathbb Q(s),\qquad E=\mathbb Q(\gamma).
```
The polynomial $`P_\lambda(-X^2)`$ is the minimal polynomial of $`\gamma`$. Indeed $`-\gamma^2=\lambda`$ generates a real field in which $`-\lambda`$ cannot be a square, giving degree $`4d`$. Its only expanding roots are $`\pm i\sqrt{\lambda}`$, so its Mahler measure is exactly $`\lambda`$. The radicand $`2-t`$ is negative at the expanding place of $`F`$ and lies in $`(0,4)`$ at all other places. Since $`F\subset k`$, the field $`k`$ is quadratic over $`F`$ and has the claimed signature. At each real place of $`k`$ one has $`|s|<2`$. Hence $`E/k`$, defined by $`X^2-sX+1`$, is quadratic and complex at each real place, with $`N_{E/k}\gamma=1`$.

Take the quaternion algebra $`B/k`$ ramified at the $`2d-2`$ real places and split at all finite places. Its ramification set has even cardinality, and no ramified place splits in $`E`$. The quadratic embedding criterion supplies $`E\hookrightarrow B`$. Choose a maximal order containing $`\mathcal O_E`$. For existence, write $`B=E\oplus Ej`$ with $`j`$ inducing the involution of $`E/k`$ and scale $`j`$ so that $`j^2\in\mathcal O_k`$. Then $`\mathcal O_E\oplus\mathcal O_E j`$ is a full order and lies in a maximal one. The projective norm-one group $`\Gamma`$ is a lattice in $`\mathrm{PSL}_2(\mathbb C)`$ at the complex place. It is cocompact since $`B`$ is a division algebra. The element $`g`$ supplied by $`\gamma`$ acts in upper half-space by a dilation and rotation with complex multiplier $`\gamma^2=-\lambda`$. Its translation length is $`\log\lambda`$ and its rotation angle is $`\pi`$. [Arithmetic Kleinian lattices and the quadratic embedding criterion, §§2 and 4](https://www.numdam.org/item/10.1016/j.crma.2017.07.002.pdf).

## Making this element a systole

More generally, prescribe real numbers $`T\ge\ell=\log\lambda`$ and $`R>0`$. A finite manifold cover contains the same element $`g`$ and an embedded radius-$`R`$ tube about its geodesic. The set of its positive closed-geodesic lengths through $`T`$, with iterates allowed, is exactly
```math
       \{j\ell: j\in\mathbb Z,\ 1\le j\le T/\ell\}.
```
Every geodesic giving one of these lengths projects to a traversal of the original axis geodesic in the arithmetic orbifold.

Indeed, $`\Gamma`$ acts properly and cocompactly on hyperbolic space, so is word-hyperbolic. By Selberg's lemma it is virtually a closed hyperbolic three-manifold group, hence virtually compact special by Agol's theorem. The infinite cyclic subgroup $`H=\langle g\rangle`$ is quasiconvex. Chagas and Zalesskii's Theorem 1.3 provides a finite quotient separating the image of any subgroup which is not conjugate into $`H`$ from all conjugates of the image of $`H`$, in the sense of subgroup containment. The theorem allows torsion in the ambient group and applies also when the subgroup being separated is finite. [Agol, proof of Theorem 9.2](https://arxiv.org/pdf/1204.2810). [Chagas and Zalesskii, Theorem 1.3](https://arxiv.org/pdf/1511.04607#page=3).

There are only finitely many conjugacy classes of nonidentity elliptic elements and loxodromic elements of length at most $`T`$. To see this, move a fixed point or a point on the axis into a fixed compact fundamental set. The resulting element carries that compact set within distance $`T`$ of itself, which leaves finitely many possibilities. For each of these elements $`h`$ whose cyclic group is not conjugate into $`H`$, take the finite quotient above and the preimage of the image of $`H`$. Intersect the finitely many preimages. The resulting subgroup contains $`g`$, excludes every conjugate of each such $`h`$, and is torsion-free. Its positive lengths through $`T`$ come only from elements conjugate in $`\Gamma`$ to powers of $`g`$. The powers themselves attain every displayed length. Thus $`g`$ realizes a systole and is primitive in this subgroup.

For the tube, take the closed radius-$`R`$ normal discs over a compact fundamental segment of the axis for $`H`$. Their union $`D`$ is compact and its $`H`$-translates cover the full tube. Write $`\Gamma_1`$ for the torsion-free subgroup just obtained. Only finitely many $`a\in\Gamma_1\setminus H`$ have $`aD\cap D\ne\varnothing`$. The closed three-manifold group $`\Gamma_1`$ is subgroup separable by Agol’s Theorem 9.2, so a further finite-index subgroup containing $`H`$ excludes all those $`a`$. The tube modulo $`H`$ embeds in this cover. The retained element and the length exclusions persist. The cover and its volume may depend on $`T`$ and $`R`$. [Agol, Theorem 9.2](https://arxiv.org/pdf/1204.2810#page=16).

## Recovering the Salem number

Conversely let $`g`$ be a half-turn loxodromic element in any of these projective norm-one lattices, and let $`\gamma`$ be the expanding eigenvalue of either lift to norm one. It is an algebraic unit, $`|\gamma|>1`$, and its square is negative real. Put $`\lambda=-\gamma^2=e^\ell`$ and $`s=\gamma+\gamma^{-1}\in k`$. The trace $`s`$ is nonreal. Every proper subfield of $`k`$ is totally real, since each complex place of a subfield gives as many complex places of $`k`$ as its relative degree. Hence
```math
 k=\mathbb Q(s)=\mathbb Q\!\left(\sqrt{2-\lambda-\lambda^{-1}}\right).
```
At each real place, compactness makes both eigenvalues have absolute value one. Their trace cannot be $`\pm2`$, since that would force $`s=\pm2`$ in $`k`$. Thus $`k(\gamma)/k`$ is a quadratic field. Over the two conjugate complex embeddings the eigenvalues are $`\gamma,\gamma^{-1},\overline\gamma,\overline\gamma^{-1}`$. Since $`\overline\gamma=-\gamma`$, the corresponding values of the negative square are just $`\lambda`$ and $`\lambda^{-1}`$. All other embeddings give modulus one, and at least one exists because $`k`$ has a real place. These properties show that $`\lambda`$ is Salem. In particular, choosing the two covers above realizes every Salem number, including Salem numbers that are proper powers, by a primitive systolic geodesic.
