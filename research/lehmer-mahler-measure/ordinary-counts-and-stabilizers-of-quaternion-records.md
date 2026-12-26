# Counting quaternion records with their ordinary cardinalities

Let $`B`$ be a totally definite quaternion algebra over a totally real field $`F`$ of degree $`d`$. Let $`w_i`$ be the order of the group of proper rational isometries preserving an integral quaternion norm lattice $`M_i`$. Put $`K_d=\max(60,16d^2)`$. If $`R`$ is an order in $`B`$, then
```math
             2\le w_i\le 2K_d^2,\qquad 2\le |R^1|\le 2K_d .            \tag{QRC1}
```
Here $`R^1`$ is the group of its units of reduced norm one. Hence replacing reciprocal-stabilizer weights by ordinary counts in a nonnegative statistic or squared period costs a polynomial in $`d`$, even after conditioning on any specified subset of oriented records.

## Finite rotations

The groups are finite because they preserve a definite integral lattice over the participating real embeddings. A proper isometry of the quaternion norm has the form $`z\mapsto a z b^{-1}`$ with $`a,b\in B^\times(F)`$ of equal reduced norm. For instance the reflection in $`s`$ has formula $`z\mapsto-s\bar z s/N_B(s)`$; apply the Cartan–Dieudonné theorem and compose an even number of reflections. The two factors are unique up to simultaneous central scaling. The resulting map to the two projective quaternion multiplicative groups has kernel $`\{1,-1\}`$. Each projective factor acts faithfully by conjugation on the trace-zero space, giving ordinary rotations in three-space at any fixed real embedding.

For a rotation of order $`j`$ arising in this way its three-dimensional rational trace is $`1+\zeta+\zeta^{-1}`$ for a primitive $`j`$th root of unity $`\zeta`$. Hence $`\phi(j)\le 2d`$, since $`F`$ contains the real cyclotomic trace field. Also $`\phi(j)^2/j\ge1/2`$ by multiplicativity: the factor for $`p^e`$ is $`p^{e-2}(p-1)^2`$ and only $`p^e=2`$ has factor below one. Thus $`j\le8d^2`$.

For completeness let $`P`$ be a nontrivial finite rotation group in three-space. Every nonidentity element fixes two points on the unit sphere. Group their finitely many poles into orbits with stabilizer orders $`m_j\ge2`$. Each pole stabilizer is cyclic. Counting all incidences gives $`\sum_j(1-1/m_j)=2-2/|P|`$. There must be two or three orbits. With two, both stabilizers have order $`|P|`$. With three, sort the orders increasingly. The reciprocal sum exceeds one, forcing first order two. If the second is two, $`|P|=2m_3`$. Otherwise the second is three, the third is at most five, and $`|P|\le60`$. Consequently each finite projective factor above has order at most $`K_d`$. The two factors and the kernel give the bound for $`w_i`$. The image of $`R^1`$ needs only one factor, again with kernel $`\{1,-1\}`$. Both lower bounds follow from multiplication by minus one.

## Counts on a component and the records representing one

For a nonempty set of records $`J`$ let $`\pi_J`$ be the conditional probability proportional to $`1/w_i`$ and let $`u_J`$ be uniform probability. The ratio of any two stabilizers is at most $`K_d^2`$, so
```math
 K_d^{-2}\mathbb E_{u_J} f\le\mathbb E_{\pi_J}f
                  \le K_d^2\mathbb E_{u_J}f\qquad(f\ge0).                \tag{QRC2}
```
In particular the [period covariance on a single marked spinor component](spinor-component-energy-of-the-quaternion-period.md) also recovers the full genus energy up to $`\exp(O(\log(2d)))`$ using ordinary counting on that component. This applies separately to every squared norm being compared.

Now take the finite-split proper norm genus of a maximal order used in the principal Salem packet. Write $`M=D_F^{3/2}\zeta_F(2)/(4\pi^2)^d`$ for the norm-one group mass. The exact proper-genus mass is $`m_H=2M^2`$, so the ordinary number of proper records satisfies
```math
             4M^2\le |I|\le4K_d^2 M^2.                                 \tag{QRC3}
```
There is also an ordinary count for the records representing the element one by the quaternion norm. Put $`u_i=\#\{z\in M_i:N_B(z)=1\}`$. If $`u_i>0`$ then any such $`z`$ generates $`M_i`$ locally as a right ideal of its right order $`R_i`$: its determinant is a unit and the local ideal has determinant ideal the whole integer ring. Thus $`M_i=z R_i`$ and $`u_i=|R_i^1|`$. The exact mean $`\mathbb E_\pi u_i=1/M`$ holds also on each marked spinor component, by the single-vector stabilizer argument. For any such component $`s`$ its conditional probability of representing one is therefore between $`1/(2K_dM)`$ and $`1/(2M)`$. Using its mass $`m_H/|C|`$ and QRC1 gives
```math
 \frac{2M}{K_d|C|}\le
       \#\{i:c(i)=s,\ u_i>0\}\le\frac{2K_d^2 M}{|C|}.                  \tag{QRC4}
```
Summing over components shows that, up to a factor polynomial in the trace degree, the ordinary number of records representing one is the square root of the number of all records. The counted vectors of norm one need not be a perpendicular shell for a specified Salem marking. [Norm-one right ideals and exact mean BM2](brandt-mixing-for-realized-rank-one-returns.md). [Proper quaternion genus mass QM2](quaternion-auxiliary-rallis-interface.md#14-exact-mass-of-the-proper-quaternion-genus).
