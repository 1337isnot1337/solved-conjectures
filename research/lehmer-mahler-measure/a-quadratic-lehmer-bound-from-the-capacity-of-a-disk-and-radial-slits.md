# A quadratic Lehmer bound from the capacity of a disk and radial slits

For every nontorsion algebraic unit $`\alpha`$ of degree $`d`$, write $`\ell_i=\log|\alpha_i|`$ for its conjugate logarithms. Then
```math
              d\sum_{i=1}^d \ell_i^2\ \ge\ \frac1{10}.
```
In particular the $`L^p`$ Lehmer inequality of Fili and Miner holds for $`2\le p\le\infty`$, with the absolute lower bound $`1/\sqrt{10}`$. For the ordinary logarithmic Mahler measure $`L=\log M(\alpha)=\sum_i\ell_i^+`$ and the house $`R=\max_i|\alpha_i|`$, there is also a one-sided estimate
```math
    10d\sum_i(\ell_i^+)^2\ \ge\ (1-3L)_+^2,\qquad
                    (6+10d\log R)L\ \ge\ 1 .
```
Here $`v^+=v_+=\max(v,0)`$. A bound on $`d\log R`$ therefore gives a uniform gap for the ordinary Mahler measure. [Fili and Miner, Conjecture 1](https://math.okstate.edu/people/fili/norms.pdf#page=5). [Dimitrov's capacity criterion](https://arxiv.org/abs/1912.12545).

## Filling a radial tree by a disk

Let $`K`$ be the union of the segments from zero to $`b_1,\ldots,b_n\in\mathbb C`$, and let $`r>0`$. With ordinary logarithmic capacity we have
```math
 \log\mathrm{cap}(K)
   \le \log r+
        2\sum_{i=1}^n\log\cosh\!\left(\frac{\log^+(|b_i|/r)}2\right)
   \le \log r+\frac14\sum_{i=1}^n\big(\log^+(|b_i|/r)\big)^2 .
\tag{1}
```
At a zero endpoint take $`\log^+(0)=0`$. Write $`E=\{|z|\le r\}`$. For a single segment to a point of modulus $`t\ge r`$, rotate it to the positive axis. The Joukowski map $`z\mapsto z+r^2/z`$ maps the exterior of the disk conformally onto the exterior of $`[-2r,2r]`$. On the attached segment from $`r`$ to $`t`$ its values range from $`2r`$ to $`t+r^2/t`$. It has leading coefficient one at infinity. Since the capacity of an interval is one quarter of its length, the disk with this segment has capacity
```math
          \frac{2r+t+r^2/t}{4}=r\cosh^2\!\left(\frac{\log(t/r)}2\right).
```
A segment ending inside the disk has zero cost.

The increases in log capacity are subadditive over a common disk. For two unions $`E_1,E_2`$ of the disk and finitely many radial segments, let $`g_1,g_2,g_E,g_U`$ be their Green functions with pole at infinity, for the two sets, the disk, and $`U=E_1\cup E_2`$. These compact sets have connected exteriors and continuous Green functions vanishing on their boundaries. By inclusion $`g_1,g_2\le g_E`$ in the corresponding exteriors. Thus
```math
                           g_1+g_2-g_E-g_U
```
has nonpositive boundary values on the exterior of $`U`$. It is harmonic there, including its removable singularity at infinity. Its value at infinity is $`\log\mathrm{cap}(U)+\log r-\log\mathrm{cap}(E_1)-\log\mathrm{cap}(E_2)`$. The maximum principle gives subadditivity. Iterating and using $`K\subseteq E\cup K`$ proves the first inequality of (1). The second follows by integrating $`\tanh u\le u`$ on $`u\ge0`$.

## Applying the integral-series criterion

First assume the conjugate squares of $`\alpha`$ are distinct. Dimitrov's integral series
```math
           \sqrt{\ \prod_{i=1}^d (1-\alpha_i^2/Z)(1-\alpha_i^4/Z)\ }
```
has integer Taylor coefficients in $`1/Z`$ at infinity. It is nonrational. Indeed the squares form one orbit of degree $`d`$, and the squares and fourth powers have different absolute logarithmic heights. Thus the simple zeros from the squares cannot all occur in the other orbit. The series continues throughout the simply connected exterior of the radial tree with the $`2d`$ marked endpoints $`\alpha_i^2,\alpha_i^4`$. Bertrandias's criterion gives $`\mathrm{cap}(K)\ge1`$. Repeated rays may be listed separately in (1). [Dimitrov, Proposition 2.2, Corollary 5 and Section 5](https://arxiv.org/abs/1912.12545). [Van Ittersum, Ringeling and Zudilin, Section 2](https://doi.org/10.1017/S0004972721000654).

Take $`r=\exp(-a/d)`$ for $`a>0`$ in (1). With $`j=2,4`$ this gives
```math
            a\le\frac d4\sum_{i=1}^d\sum_{j=2,4}
                                (a/d+j\ell_i)_+^2 .
\tag{2}
```
Since $`\sum_i\ell_i=0`$ for a unit, replacing the positive-part squares by the full squares gives
```math
                     a\le\frac{a^2}{2}+5d\sum_i\ell_i^2 .
```
Putting $`a=1`$ proves the quadratic bound. Alternatively replace each $`\ell_i`$ in the right side of (2) by $`\ell_i^+`$. Setting $`Q=\sum_i(\ell_i^+)^2`$ yields
```math
                  a(1-3L)-a^2/2\le5dQ .
```
Optimizing over $`a>0`$ gives $`(1-3L)_+^2\le10dQ`$. Setting $`a=1`$ and using $`Q\le L\log R`$ gives $`1\le(6+10d\log R)L`$.

For the general case write the monic minimal polynomial as $`g(T^q)`$ for the largest allowed power of two $`q`$. Then $`g`$ is the minimal polynomial of $`\alpha^q`$ of degree $`d/q`$. Its roots have distinct squares, since otherwise $`g(T)`$ and $`g(-T)`$ share a root and irreducibility and the nonzero constant term force $`g`$ to be even. The conjugates of $`\alpha`$ lie in full fibers of $`q`$th roots of each root of $`g`$. On replacing $`\alpha`$ by $`\alpha^q`$, the logarithms are multiplied by $`q`$ and the multiplicity of each fiber is divided by $`q`$. The quantities $`L`$, $`d\log R`$, $`dQ`$ and $`d\sum_i\ell_i^2`$ are therefore preserved. All the bounds descend to the original unit.

## The normalized $`L^p`$ heights

In Fili and Miner's notation $`m_p(\alpha)=d\,h_p(\alpha)`$, where $`h_p`$ is the $`p`$-norm of the absolute logarithms over all places, using local-degree weights. For a unit all finite logarithms vanish. The archimedean weights are precisely the counting probability measure on the $`d`$ complex embeddings, including both embeddings of each conjugate pair. Thus the quadratic inequality gives $`m_2(\alpha)\ge1/\sqrt{10}`$. Monotonicity of norms on this probability space gives the same bound for $`2\le p\le\infty`$.

If $`\alpha`$ is a nonunit in $`K=\mathbb Q(\alpha)`$, choose a finite place $`v`$ with nonzero valuation, above the prime $`\pi`$. Write $`e_v,f_v`$ for the ramification index and residue degree. Then $`|\log|\alpha|_v|\ge(\log\pi)/e_v`$ and its weight is $`e_vf_v/d`$. For finite $`p\ge1`$ this term alone gives
```math
        d\,h_p(\alpha)\ge
          d(e_v f_v/d)^{1/p}\frac{\log\pi}{e_v}\ge\log2.
```
The same bound follows at $`p=\infty`$ from $`e_v\le d`$. This proves the stated form for all nonzero nontorsion algebraic numbers. [Fili and Miner, Conjecture 1 and Theorem 4](https://math.okstate.edu/people/fili/norms.pdf#page=5).

A result of van Ittersum, Ringeling and Zudilin delineates the limitation of a proof based only on the capacity of arbitrary radial trees. They construct unit-capacity examples with all but one radius equal to one and the logarithm of the exceptional radius $`O(n^{-1/2})`$ for $`n`$ marked segments. For $`1\le p<2`$, the quantity $`n^{1-1/p}(\sum_i(\log^+|b_i|)^p)^{1/p}`$ tends to zero on these examples. Their endpoints are complex configurations. A bound for $`p=1`$ must also use arithmetic or further restrictions on the endpoints. [Van Ittersum, Ringeling and Zudilin, Theorems 3 and 4](https://doi.org/10.1017/S0004972721000654).

## Consequences for signed sparse polynomials

Let $`\alpha`$ be a nontorsion root of a polynomial having at most $`k`$ nonzero coefficients, all of modulus one. Normalize the lowest exponent to zero. If the highest exponent is separated from the next highest by $`s`$, the root equation gives $`R^s\le k-1`$ at the conjugate of largest modulus. The house tradeoff yields
```math
               L\ge \frac{s}{6s+10d\log(k-1)} .
```
Reversing the polynomial gives the corresponding bottom-gap inequality. Thus both end gaps are $`o(d)`$ in any bounded-term sequence with $`M(\alpha)\to1`$, irrespective of the total exponent width.

For the residual signed six-term input $`A(T)\pm T^m A^*(T)`$, write $`A=1+cT^a+\epsilon T^D`$ after normalization. Its end gap is $`a`$, and the distance to the third term is $`D`$. The bound $`R^D(1-R^{-a})\le4`$ from the triangle inequality also gives $`D\log R\le\log(10D/a)`$. Consequently
```math
             \frac Dd(1-6L)\le10L\log(10D/a).
```
This constrains the relative spacings of the two triples when $`L`$ is small. [Six-term reduction and the upper trinomial](a-factor-gap-for-six-signed-terms-outside-reciprocal-trinomial-pairs.md).
