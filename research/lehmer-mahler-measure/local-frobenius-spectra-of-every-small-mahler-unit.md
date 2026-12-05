# Local Frobenius spectra of every small Mahler unit

Let $`\alpha`$ be any nontorsion algebraic unit, let $`\Omega`$ be its $`d`$ conjugates and put $`L=\log M(\alpha)`$. In the normal closure take the Galois group $`G`$ acting on $`\Omega`$. For a rational prime $`p`$ choose a place above it with inertia group $`I`$ and a lift $`s`$ of arithmetic Frobenius in its decomposition group. Let $`T_{p,j}`$ be the mean of the permutation matrices of
```math
                   g s^j i g^{-1},\qquad g\in G,\ i\in I
```
with uniform independent choices. This rational matrix is independent of the choices of place and lift. Every row and column sums to one. It is defined at every prime, including wild primes.

Write
```math
 B(x)=\inf_{J\ge2,\ J\in\mathbb Z}
       \left(\frac{\log J}{J-1}+\frac{J+1}{3}x\right).
```
For every $`j\ge1`$ and all $`u,v\in\Omega`$ we have
```math
 T_{p,j}(u,v)\log p
 \ \le\ \frac{\log|N_{K/\mathbb Q}(u^{p^j}-v)|}{[K:\mathbb Q]}
 \ \le\ B\!\left(\frac{(p^j+1)L}{d}\right),
 \qquad K=\mathbb Q(\Omega).
 \tag{1}
```
The first inequality distributes Frobenius divisibility over individual pairs of conjugates. In particular the following criterion concerns every signature. If some $`p^j\le Cd`$ satisfies
```math
              \frac{\log p}{d}\mathop{\mathrm{tr}}(T_{p,j}^*T_{p,j})
                      \ge\delta>0 ,
 \tag{2}
```
then $`L`$ is bounded below by a positive constant depending only on $`C,\delta`$. Conversely, along a sequence with $`L\to0`$, (2)'s left side tends uniformly to zero throughout this range. At every prime $`d\le p\le2d`$ the effective number of possible images of a single root, namely $`1/\sum_v T_{p,1}(u,v)^2`$, must grow faster than $`\log d`$. These conclusions require neither a uniform field-discriminant bound nor a distinguished real expanding root.

## Valuation at a possible Frobenius image

Fix an embedding into the algebraic closure of $`\mathbb Q_p`$. The inertia orbit of $`x\in\Omega`$ has size $`e_x=e(\mathbb Q_p(x)/\mathbb Q_p)`$. Indeed the decomposition group acts transitively on the embeddings of this local field, and inertia orbits distinguish its maximal unramified subextension. Conditional on $`x`$, the image under $`s^j i`$ is uniform on $`s^j I x`$. Each possible image $`y`$ has the same ramification index $`e_x`$ and residue $`\bar y=\bar x^{p^j}`$.

Normalize the local valuation by $`v_p(p)=1`$. The Teichmüller lift $`[\bar x]`$ belongs to $`\mathbb Q_p(x)`$, since the root of unity of order prime to $`p`$ lifting a nonzero residue is obtained by Hensel's lemma. Thus $`v_p(x-[\bar x])\ge1/e_x`$. The corresponding statement for $`y`$ and $`[\bar y]=[\bar x]^{p^j}`$ gives
```math
                v_p(x^{p^j}-y)\ge 1/e_x .
```
This pays the entire conditional transition probability $`1/e_x`$, even when the normal closure has very large ramification. Average over $`g`$, using $`x=g^{-1}u,\ y=g^{-1}v`$. The average valuation at the one chosen place is $`v_p(N_{K/\mathbb Q}(u^{p^j}-v))/[K:\mathbb Q]`$. The norm is a nonzero rational integer since the absolute logarithmic heights of $`u^{p^j}`$ and $`v`$ differ. This proves the lower estimate in (1). Summing over both labels recovers divisibility of the resultant of the original and powered polynomials by $`p^d`$.

For any nontorsion unit $`z`$, the integer polynomial
```math
 V_J(X)=\prod_{k=1}^{J-1}(1-X^k)^{J-k}
```
has a zero of order $`J(J-1)/2`$ at one, with integral quotient. On the unit circle its modulus is a Vandermonde determinant of powers, hence at most $`J^{J/2}`$ by Hadamard. Its degree is $`J(J^2-1)/6`$. Applying the maximum principle to the polynomial and its reciprocal gives the global bound by $`J^{J/2}\max(1,|X|)^{J(J^2-1)/6}`$. Taking norms and dividing by the vanishing order gives $`[K:\mathbb Q]^{-1}\log|N(1-z)|\le B(h(z))`$ over any field containing $`z`$. Use $`z=u^{p^j}/v`$, which is nontorsion by the same height comparison. Since $`v`$ is a unit, this proves (1). [Vandermonde auxiliary polynomial and residue orders](ramification-weighted-residue-orders.md)

Transitivity makes the sums of squared entries equal in all rows. They are bounded by the largest entry since the row sums to one. This proves (2) from (1) and $`B(x)\to0`$ as $`x\downarrow0`$. More explicitly choose $`J`$ so that $`\log J/(J-1)\le\delta/2`$. Then (2) implies $`L\ge3\delta/[2(J+1)(C+1)]`$. The proportion of eigenvalues of the positive matrix $`T_{p,j}^*T_{p,j}`$ exceeding $`t>0`$ is at most $`B((p^j+1)L/d)/(t\log p)`$. Its constant eigenvector has eigenvalue one at every prime.

## A restriction on the Galois group without a choice of prime

Decompose the complex permutation representation on the roots as $`\bigoplus_\chi m_\chi V_\chi`$. Write $`r_\chi=\dim V_\chi`$ and $`w_\chi=m_\chi r_\chi/d`$. For every fixed $`L_0`$, the inequality
```math
     \frac1d\sum_\chi m_\chi\ \ll_{L_0}\ \frac{\log\log d}{\log d}
                      \qquad (L\le L_0,\ d\to\infty)
 \tag{3}
```
holds in every signature. Hence the total dimension fraction contributed by constituents of dimension at most $`b`$ is $`O_{L_0}(b\log\log d/\log d)`$. In particular a sequence tending to measure one would need constituents of growing dimension on all but a vanishing fraction of the root permutation space for every $`b=o(\log d/\log\log d)`$.

On $`V_\chi`$, averaging over inertia projects onto $`V_\chi^I`$ and $`s`$ preserves that space. Averaging its product with $`s^j`$ over conjugation gives the scalar
```math
 \frac{1}{r_\chi}\mathop{\mathrm{tr}}(s^j|V_\chi^I)
        =\sum_z a_{\chi,z}z^j,\qquad
 a_{\chi,z}=\frac{\text{multiplicity of }z\text{ on }V_\chi^I}{r_\chi}.
```
Thus $`T_{p,j}`$ is normal and its normalized squared Hilbert–Schmidt norm is $`\sum_\chi w_\chi|\sum_z a_{\chi,z}z^j|^2`$. For an integer $`J\ge1`$ average these moments with the Fejér kernel $`(J+1)^{-1}|1+z+\cdots+z^J|^2`$. On the eigenvalue ratios this kernel is nonnegative and on the diagonal it equals $`J+1`$. At time zero each mass is at most one. The Fourier weights at positive and negative times have sum $`J`$, giving
```math
 \sum_\chi w_\chi\sum_z a_{\chi,z}^2
        \le \frac1{J+1}+
              \frac{B((p^J+1)L/d)}{\log p}.
 \tag{4}
```
The integer eigenvalue multiplicities give $`\sum_z a_{\chi,z}^2\ge\dim(V_\chi^I)/r_\chi^2`$. It follows that $`\sum_\chi m_\chi/d`$ is at most the right side of (4) plus $`u_p=1-\dim(\mathbb C^\Omega)^I/d`$, since each $`r_\chi\ge1`$.

It remains to choose a prime with small $`u_p`$. For $`E=\mathbb Q(\alpha)`$ the inertia-orbit count on the embeddings is $`\sum_{\mathfrak p\mid p} f_{\mathfrak p}`$. The local different exponent is at least $`e_{\mathfrak p}-1`$, so $`d u_p\le v_p(\mathrm{disc}(E))`$. The field discriminant divides the power-basis discriminant. Hadamard on the Vandermonde of the conjugates bounds the latter in absolute value by $`d^d\exp(2(d-1)L)`$. We obtain
```math
           \sum_p u_p\log p\le \log d+2L.
```
By the prime number theorem the sum of $`\log p`$ for primes up to $`(\log d)^2`$ has order $`(\log d)^2`$. Some such prime has $`u_p\ll_{L_0}1/\log d`$. Take $`J=\lfloor\log d/(2\log p)\rfloor`$ in (4). Then $`p^J\le\sqrt d`$ and $`1/(J+1)\le2\log p/\log d`$. Taking the integer $`\lceil d^{1/4}\rceil`$ in the definition of $`B`$ shows that the other term in (4) is $`O_{L_0}(d^{-1/4}\log d)`$. This proves (3).

The inequality (2) reduces a uniform gap to finding enough concentration at a prime power on the scale of the degree. The estimates allow the Frobenius images to spread across much more than logarithmically many conjugates at all these primes. Controlling that possibility for actual integral units remains open. The operator here acts on the conjugate roots of the unit. Applying its estimates to a geodesic period operator would require an additional comparison. [Exact local and permutation checks](verify_frobenius_transport.gp)

## The distribution of Artin conductors, including wild ramification

Suppose the ratio of two distinct conjugates is never a root of unity. Every positive Mahler measure in the unit problem has a representative with this property and the same measure. Let $`D_E`$ be the absolute discriminant of $`E=\mathbb Q(\alpha)`$, and set $`a=\log(D_E)/d`$. For the finite Artin conductor $`\mathfrak f_\chi`$ of each complex constituent above define $`a_\chi=\log(\mathfrak f_\chi)/r_\chi`$. Then
```math
          \sum_\chi w_\chi a_\chi=a,\qquad
          \sum_\chi w_\chi(a_\chi-a)^2\le a\, B(2L/d).
 \tag{5}
```
In particular the variance tends to zero in absolute size whenever the measure is bounded and $`d\to\infty`$. For bounded $`L`$ one can take $`J=\lceil\sqrt{d\log d}\rceil`$ in the definition of $`B`$ to obtain a bound $`O_{L_0}((\log d)^{3/2}/\sqrt d)`$. For every intermediate field $`F\subseteq E`$, of relative degree $`b=[E:F]`$, one also has
```math
  0\le \log\mathrm{rd}(E)-\log\mathrm{rd}(F)\le (b-1)B(2L/d),
  \qquad \mathrm{rd}(F)=|\mathrm{disc}(F)|^{1/[F:\mathbb Q]} .
 \tag{6}
```
For the reciprocal trace field $`F=\mathbb Q(\alpha+\alpha^{-1})`$ the coefficient $`b-1`$ is one. [Measure-preserving reduction by root-of-unity ratios](exact-mahler-measures-under-repeated-dyadic-substitution.md)

For each local lower ramification group $`I_k`$, $`k\ge0`$, $`I_0=I`$, let $`P_{p,k}`$ be the $`G`$-conjugacy average of its averaging projection on $`\mathbb C^\Omega`$. The real symmetric matrix
```math
        A=\sum_p(\log p)\sum_{k\ge0}\frac{|I_k|}{|I|}
                       (\mathrm{Id}-P_{p,k})
```
has nonpositive entries off the diagonal and row sum zero. The sums have only finitely many nonzero terms. On $`V_\chi`$ the central averaging argument and the Artin conductor formula give the eigenvalue $`a_\chi`$. The conductor–discriminant formula for the permutation representation gives $`\log D_E`$ as its trace. Every diagonal entry equals $`a`$ by transitivity. [Artin conductor and conductor–discriminant formula](https://warwick.ac.uk/fac/sci/maths/people/staff/fbouyer/galois_representations_study_group.pdf#page=7)

We now bound a single off-diagonal entry before summing their squares. For a fixed place, let $`K_p`$ be the completed normal closure and $`K_0=K_p^I`$ its maximal unramified subfield. Suppose two distinct local roots belong to one inertia orbit, $`y=s_0 x`$ for $`s_0\in I`$. Set $`H=\mathrm{Stab}_I(x)`$, choose a uniformizer $`\pi`$ of $`K_p`$ and put $`t=N_{K_p/K_p^H}\pi`$. The extension $`K_p^H/K_0`$ is totally ramified, $`t`$ is a uniformizer, and its integer ring is $`O_{K_0}[t]`$. Normalize $`v_{K_p}(\pi)=1`$. Thus $`v_{K_p}(y-x)\ge v_{K_p}(s_0t-t)`$. In fact
```math
 v_{K_p}(s_0t-t)=\sum_{h\in H}v_{K_p}(s_0\pi-h\pi)
      =\sum_{k:\,y\in I_k x}|H\cap I_k| .
```
For the first equality evaluate $`P(T)=\prod_{h\in H}(T-h\pi)`$ at $`s_0\pi`$ and subtract $`(s_0P)(s_0\pi)=0`$. All coefficient differences are divisible by $`s_0t-t`$. The constant term difference is exactly this nonzero difference up to sign, and every higher term has strictly greater valuation. For the second equality, $`v_{K_p}(s_0\pi-h\pi)\ge k+1`$ precisely when $`h^{-1}s_0\in I_k`$. The number of such $`h`$ equals $`|H\cap I_k|`$ if $`y\in I_kx`$, and zero otherwise, by normality of $`I_k`$ in $`I`$.

At level $`k`$ the transition from $`x`$ to a possible $`y`$ has probability $`1/|I_kx|`$. Multiplying by $`|I_k|/|I|`$ charges $`|H\cap I_k|/|I|`$. The sum is bounded by $`v_p(y-x)`$ by the preceding identity. Different inertia orbits have zero charge. Now average over conjugation and sum over all primes. For distinct global roots $`u,v`$ the unit $`u/v`$ is nontorsion by the reduction assumption, so the same Vandermonde inequality as in (1) gives
```math
           0\le -A_{uv}\le \frac{\log|N_{K/\mathbb Q}(u-v)|}{[K:\mathbb Q]}
                           \le B(2L/d).
 \tag{7}
```
The off-diagonal absolute entries in any row sum to $`a`$. Their squared sum is at most $`a B(2L/d)`$ and equals $`d^{-1}\mathop{\mathrm{tr}}\!\left((A-a\,\mathrm{Id})^2\right)`$. This proves (5).

For (6), the embeddings of $`E`$ split into blocks of size $`b`$ over the embeddings of $`F`$. The action on functions constant on blocks is the conductor operator of the permutation representation on the embeddings of $`F`$. Its diagonal is $`\log\mathrm{rd}(F)`$. Applying $`A`$ to one block indicator and evaluating inside that block therefore shows that the difference in (6) equals the sum of the off-diagonal absolute entries in that row **inside the block**. Use (7). The same argument for the inverse pair gives (6) for the reciprocal trace field without the reduction hypothesis, since the ratio within this block is $`\alpha^2`$ or its inverse and is nontorsion.

The bound (5) gives an independent arithmetic route to the gap: any lower bound for the conductor variance contradicting (5) at $`L\to0`$ would suffice on the reduced inputs. The conductor formula alone permits nearly equal normalized conductors on the nontrivial constituents. No uniform variance lower bound is known here.

More explicitly, a sequence with $`L\to0`$ must satisfy
```math
   \sqrt{\frac d{\log d}}\,
          \frac{\sum_\chi w_\chi(a_\chi-a)^2}{a}\longrightarrow0 .
```
Indeed $`B(x)\ll\sqrt{x\log(2/x)}`$ for $`0\lt x\le1`$ by optimizing $`J`$, and $`L\log(d/L)/\log d\to0`$. The mean $`a`$ is positive for a nontrivial number field by Minkowski's discriminant bound.

There is a precise limit to a proof using (5) alone. Suppose the ordered pairs of distinct roots have two Galois orbits, inverse partners and all other pairs. If the relative quadratic extension over the trace field is unramified at finite places, its relative discriminant is one. The block identity for (6) says that the inverse-partner entry of $`A`$ vanishes. All other off-diagonal entries equal $`-a/(d-2)`$ by transitivity and the zero row sum. Consequently the variance is exactly $`a^2/(d-2)`$. In this case the last displayed convergence follows already from $`a\le\log d+2L`$ at bounded measure. Thus the general variance threshold supplies no contradiction for this orbit and ramification pattern.

A two-conjugate height bound extends this conclusion to **every reduced reciprocal family of bounded measure**. For the Frobenius operator the same argument identifies the two dominant entries in terms of residue embeddings of the trace and root fields. [Conductor variance and the residue-degree criterion](residue-embeddings-and-the-spectrum-of-reciprocal-units.md).
