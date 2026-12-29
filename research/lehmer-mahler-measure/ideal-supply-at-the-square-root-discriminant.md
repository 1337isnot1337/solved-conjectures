# Ideal supply at the square-root discriminant

Let $`F`$ be totally real of degree $`d\ge2`$, with absolute discriminant $`D`$, ordinary class number $`h_F`$ and ordinary regulator $`R_F`$. Write $`A_F(X)`$ for the number of nonzero integral ideals of absolute norm at most $`X`$. Then

```math
 A_F(2\sqrt D)\ge
    h_FR_F\,\frac{(d-1)!}{(\log(2\sqrt D))^{d-1}}.                  \tag{IS1}
```

When $`D^{1/d}\to\infty`$ the factorial and logarithm together cost at most $`D^{o(1)}`$. The bound comes from integrating a lattice point count separately in each ordinary ideal class. In the finite-split Salem packet it gives a bound for the trace of the centered collar operator using composite norm ideals alone.

## Integrating over the absolute values of units

Fix a nonzero fractional ideal $`\mathfrak a`$. Embed it in $`\mathbb R^d`$ by the real embeddings $`\sigma_i`$. Its covolume is $`\sqrt D\,N\mathfrak a`$. Let $`H`$ be the hyperplane $`\sum_i y_i=0`$ with measure $`dy_1\cdots dy_{d-1}`$. The lattice $`\Lambda=\{(\log|\sigma_i u|)_i:u\in O_F^\times\}`$ has covolume $`R_F`$ for this measure. Put $`t=(X N\mathfrak a)^{1/d}`$ and let $`n_{\mathfrak a}(y)`$ count the nonzero $`\alpha\in\mathfrak a`$ with $`|\sigma_i\alpha|\le t e^{y_i}`$ for every $`i`$. This count is $`\Lambda`$-periodic.

For $`X>1`$, write $`[z]_+=\max(z,0)`$ and let $`\mathcal C`$ denote the nonzero integral ideals in the class $`[\mathfrak a]^{-1}`$. Then

```math
 \int_{H/\Lambda} n_{\mathfrak a}(y)\,dy
   =2\sum_{\mathfrak I\in\mathcal C}
       \frac{[\log(X/N\mathfrak I)]_+^{\,d-1}}{(d-1)!}
   \ge 2R_F\bigl(\lceil X/\sqrt D\rceil-1\bigr).                    \tag{IS2}
```

Indeed $`\alpha`$ modulo multiplication by units corresponds to the ideal $`\mathfrak I=(\alpha)\mathfrak a^{-1}`$ in the indicated class. The kernel of the logarithm on units is $`\{1,-1\}`$. Unfolding each orbit therefore gives twice the volume of the region $`y_i\ge\log(|\sigma_i\alpha|/t)`$ in $`H`$. Subtracting these coordinate lower bounds gives nonnegative coordinates summing to $`\log(X/N\mathfrak I)`$. In the chosen first $`d-1`$ coordinates its volume is the simplex factor in (IS2), including zero at equality. Nonnegative summands justify the unfolding.

For the lower bound, the centered box with half the original side lengths has volume $`XN\mathfrak a`$. Averaging its translates over a fundamental domain of $`\mathfrak a`$ gives a translate containing at least $`m=\lceil X/\sqrt D\rceil`$ lattice points. Order any $`m`$ of them by a linear functional taking distinct values on these points. The differences of the other points from the first and the negatives of those differences are $`2(m-1)`$ distinct nonzero vectors in the original centered box. Thus the bound holds at every $`y`$. Summing (IS2) over the ordinary classes and bounding each simplex factor by $`(\log X)^{d-1}/(d-1)!`$ proves (IS1).

More generally for any fixed $`\eta\ge0`$, if $`D^{1/d}\to\infty`$ then

```math
 A_F(2D^{1/2+\eta})\ge h_FR_F\,D^{\eta-o(1)}.                    \tag{IS3}
```

In fact $`\lceil 2D^\eta\rceil-1\ge D^\eta`$. At $`X=2D^{1/2+\eta}`$ the logarithm of the maximum simplex weight is bounded above by $`(d-1)\log(e\log X/(d-1))=o(\log D)`$ since $`(\log D)/d\to\infty`$.

For example take $`F=\mathbb Q(\sqrt{10})`$ at $`X=2\sqrt{40}`$. The two ordinary classes have $`8`$ and $`7`$ ideals below this cutoff. In the principal class their norms with multiplicity are $`1,4,6,6,9,9,9,10`$. In the other class they are $`2,3,3,5,8,12,12`$. The two integrals in (IS2) are respectively $`12.87324627`$ and $`12.42808768`$. They can also be computed directly on $`0\le y_1\le \log(3+\sqrt{10})`$ by summing the interval lengths for elements in $`O_F`$ and $`(2,\sqrt{10})`$.

## A prime-free bound for the physical collar spectrum

Use the centered principal synthesis in the even-degree, finite-split Salem setting of (CA1)–(CA8), with Salem number at most $`B`$ and $`D^{1/d}\to\infty`$. Let $`Z(x)`$ be the largest nonconstant Brandt projector diagonal evaluated on the normalized point vector at $`x`$. Suppose $`h_FR_F\ge D^{b-o(1)}`$ for fixed $`0\le b\le1/2`$. Then on every fine spinor label, for either the reciprocal-stabilizer or ordinary site probability, and each fixed $`s\ge1`$,

```math
 \mathbb E Z^s\le D^{-\gamma_s(b)+o_{B,s}(1)},\qquad
 \gamma_s(b)=\min\left\{\frac12,\frac{s(1+4b)}{2s+4}\right\}.         \tag{IS4}
```

The composite-ideal construction (CA2)–(CA5) accepts any bank of $`I`$ distinct integral ideals of norm at most $`X`$. Its correspondences are grouped by determinant class, so it uses all the classes counted in (IS3). The common nonnegative error in (CA5), together with $`Z\le1`$, gives $`\mathbb E Z^s\le C_{B,s}^d(I^{-s}+D^{-1}(1+X+X^2/\sqrt D))`$ in this polynomial norm range. At $`X=2D^{1/2+\eta}`$, (IS3) bounds the two terms by $`D^{-s(b+\eta)+o(1)}`$ and $`D^{-1/2+2\eta+o(1)}`$. The cutoff $`\eta=0`$ gives the exponent $`\min(bs,1/2)`$. Taking $`\eta=(1/2-bs)_+/(s+2)`$ gives (IS4). [Composite ideal correspondences and the common error](composite-ideal-amplifiers-across-determinant-classes.md#correspondences-between-determinant-classes).

For any admissible disjoint collar assignment let $`K_W=S_1D_WS_1^*`$ be its centered physical principal output Gram. At $`l=1`$ the Hölder step of (CA7)–(CA8) uses the second moment of $`\Phi(x)=\sum_{\alpha\ne0}p_\alpha(x)^2\le Z(x)`$. The other factors are the unweighted squared norm $`D^{-5/2+o_B(1)}`$, the ordinary collar moment $`D^{5+o_B(1)}`$ to the power $`2/3`$, and at most $`D^{3/2+o_B(1)}`$ sites times the second moment to the power $`1/3`$. Consequently

```math
 \mathrm{tr}(K_W)\le D^{\,4/3-\gamma_2(b)/3+o_B(1)}.            \tag{IS5}
```

Already $`b\ge1/4`$ gives exponent $`7/6`$. The ordinary Brauer–Siegel conclusion $`h_FR_F=D^{1/2+o(1)}`$ suffices. It holds, for example, along normal fields and more generally along almost normal fields in this range of degrees and discriminants. These trace bounds use the supply of integral ideals in (IS2) and do not require a prime-counting estimate. [Physical trace calculation](composite-ideal-amplifiers-across-determinant-classes.md#the-physical-spectrum-with-critical-collar-weights). [Zykin, Theorem 1 on almost normal extensions](https://zykin.mccme.ru/book.pdf#page=39).
