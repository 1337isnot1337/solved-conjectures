# A single binary window covers every small Salem reduction at the volume threshold

Fix a Salem number $`1\lt\beta\lt\sqrt2`$ of degree $`d`$, put $`u=d-2`$ and let $`O=\mathbb Z[\beta]`$. For an interval $`I`$ of integer exponents write $`S_I=\{\sum_{i\in I}b_i\beta^i:b_i\in\{0,1\}\}`$. Since $`\beta`$ is a unit, negative exponents are allowed in $`O`$. For any finite-index ideal $`\mathfrak a`$ of $`O`$, set $`D=[O:\mathfrak a]`$ and let $`n(\mathfrak a)`$ be the first width whose ordinary binary sums represent every class. Uniformly over these ideals as $`D`$ tends to infinity,

```math
 n(\mathfrak a)=\frac{\ln D-(d-2)\ln\ln D}{\ln\beta}+O_\beta(1).
 \tag{1}
```

This includes every prime field at every reducing root with $`D=p`$. The middle and the two outer parts of the representing word use disjoint intervals. The middle length used in the proof depends only on the fixed Salem number. For all sufficiently large $`m`$, the words on $`[-m,m]`$ in fact represent every order point in the translated box specified in (5). [Two-lane completion for smaller Salem numbers](the-first-complete-binary-window-at-the-reductions-of-a-small-salem-number.md).

## A real mesh inside the native covering

Use coordinates $`(r,r',v)\in\mathbb R^2\times\mathbb C^{u/2}`$ for the expanding, contracting and unit-circle embeddings. Multiplication by $`\beta`$ scales $`r,r'`$ by $`\beta,\beta^{-1}`$ and rotates $`v`$. The reciprocal automorphism interchanges the real coordinates and preserves the Euclidean norm of $`v`$.

There are constants $`C,b>0`$ depending only on $`\beta`$ such that for each fixed accuracy $`\delta>0`$ there are $`c_\delta,K_\delta>0`$ with the following property. At all sufficiently large widths $`h`$, the expanding and unit-circle projections of binary words on $`[0,h-1]`$ approximate every pair

```math
  |r-C\beta^h|\le b\beta^h,\qquad \|v\|\le c_\delta {h}                 \tag{2}
```

with errors at most $`\delta,K_\delta`$, respectively. Their contracting coordinates are bounded.

Feng's theorem says that the consecutive gaps between the increasing sums of distinct nonnegative powers of $`\beta`$ tend to zero. Its hypotheses hold since $`\beta\lt\sqrt2`$ and $`\beta^2`$ is Salem. Indeed distinct conjugates of $`\beta`$ have distinct squares, since an automorphism sending one of two opposite conjugates to $`\beta`$ would send the other to $`-\beta`$. [Feng, Theorem 1.4](https://arxiv.org/pdf/1109.1407).

Consequently signed sums on $`[0,M-1]`$ approximate every point of $`[-a\beta^M,a\beta^M]`$ to any fixed accuracy for large $`M`$, whenever $`a\lt1/(\beta-1)`$. Converting signs to bits reduces this to unsigned targets between $`\epsilon\beta^M`$ and $`\sum_{i\lt M}\beta^i-\epsilon\beta^M`$ with fixed $`\epsilon>0`$. With $`h`$ positions remaining, if the target is at least $`\beta^h`$, subtract $`\beta^{h-1}`$ and decrease $`h`$ by one. The distance to the upper endpoint stays at least $`\epsilon\beta^M`$, so the number of steps is bounded. The final target is below $`\beta^h`$ and is $`\gg_{\beta,\epsilon}\beta^M`$ because the last subtraction, if made, left at least $`(\beta-1)\beta^h`$ with the new $`h`$. Its nearest unrestricted sum from below uses only these $`h`$ positions, so Feng's theorem gives the approximation.

Use the signed steering construction with $`\rho=\beta^2`$, odd offset $`M`$, and blocks of $`L`$ pairs. We may take $`M`$ arbitrarily large before fixing $`L`$. With $`N`$ pairs, $`L\mid N`$, it approximates $`|\theta|\le\beta^M\rho^N`$, $`\|\eta\|\le c_MN`$ to errors $`\beta^M,K_M`$. The signs occupy positions $`2i,M+2i`$, $`0\le i\lt N`$. [Two-path steering estimate](many-distinct-binary-sums-at-every-prime-reduction-of-a-salem-number-below-the-square-root-of-two.md#the-native-box-and-the-finite-error-set).

Take $`N=L\lfloor(h+1-M)/(2L)\rfloor`$ and shift up by $`s=h+1-M-2N`$, so the last high sign is at $`h-1`$ and $`0\le s\lt2L`$. Discard the low signs below $`M+s`$. The required real residual now has magnitude at most

```math
 \beta^{M+s}\left(1+\frac{\beta}{\beta^2-1}\right),\qquad
            1+\frac{\beta}{\beta^2-1}\lt\frac1{\beta-1}.
```

Fill all $`M+s`$ bottom positions by the signed real mesh. Its accuracy can be prescribed before $`M`$ is chosen and holds uniformly for $`M+s\ge M`$. The compact cost of replacing these signs is bounded in terms of $`M,L,\beta`$. After conversion to bits the expanding center is half the sum of the occupied powers. It is $`C(1+\beta^{-M})\beta^h+O_{\beta,M,L}(1)`$ with $`C=\beta/(2(\beta^2-1))`$, by summing the two original lanes. The available radius is $`\beta^{h+1}/2`$, and the compact center stays bounded by geometric summation. Increasing $`M`$ gives (2), for instance with $`b=\beta/8`$.

## Which signed moves can be placed arbitrarily far out?

A product of real intervals and complex discs with radii of product $`V`$ (complex radii counted twice) contains $`O_\beta(1+V)`$ order points, uniformly in its center and aspect ratios. Indeed scaling each coordinate by its radius gives pairwise separation $`\gg V^{-1/d}`$ by the nonzero integral norm of a difference. Ordinary ball packing proves the assertion.

Let $`R`$ consist of elements admitting a Laurent representation with coefficients $`0,\pm1`$ outside every prescribed finite set of exponents. Two such representations can be chosen disjointly, so $`R`$ is an additive subgroup. Shifting positions makes it an ideal of $`O`$. For fixed $`I\ge0`$ and $`m>I`$ consider the independent binary sums

```math
 A=S_{[I+1,m]},\qquad B=S_{[-m,-I-1]}.
```

The known native cardinality gives $`|A|,|B|\gg_\beta\beta^{m-I}(m-I)^u`$. Each common difference in $`(A-A)\cap(B-B)`$ is $`O_\beta(\beta^{-I})`$ in both real coordinates and $`O_\beta(m)`$ in the compact coordinates. Packing bounds its cardinality by $`C_\beta(1+\beta^{-2I}m^u)`$. This bounds the number of pairs yielding any given sum. For $`m`$ sufficiently large depending on $`I`$, therefore,

```math
 |A+B|\gg_\beta\beta^{2m} m^u.                                      \tag{3}
```

These sums lie in a box of volume $`O_\beta(\beta^{2m}m^u)`$ with every side tending to infinity. Partition it into fixed large cubes. By (3) some cube contains at least two distinct sums. Its side can be chosen independently of $`I`$. Their nonzero difference is one of finitely many bounded order elements and uses only sites outside $`[-I,I]`$. One difference recurs for unbounded $`I`$, proving $`R\ne0`$. The quotient $`O/R`$ is finite. The powers of its unit $`\beta`$ are periodic and the first $`d`$ powers span it additively. Thus any desired class has a binary representative beyond any finite set, using repeated periods for nonnegative integral coefficients. The difference from the desired element belongs to $`R`$ and can be added using still farther disjoint signed sites. Hence $`R=O`$.

Choose once a baseline bit at every integer position so that every $`a\in O`$ can be added by a finite change from that baseline outside any specified finite interval. To do this, enumerate all elements repeatedly, assigning a disjoint signed representation to each occurrence farther out than all previously assigned sites. Set the baseline zero on its positive positions and one on its negative positions. Fill all other baseline sites by zero. [Native cardinality and norm bound](many-distinct-binary-sums-at-every-prime-reduction-of-a-salem-number-below-the-square-root-of-two.md).

## Density in a centered window

Choose fixed $`0<b_0\lt b/8`$ and $`0<c_0\lt c_1/8`$, with $`c_1`$ from (2) at real accuracy one. Let $`D_j`$ be the lattice points of $`O`$ in the following product:

```math
 |r-C\beta^{j+1}|,\ |r'-C\beta^{j+1}|\le b_0\beta^{j+1},\qquad
                         \|v\|\le c_0 j .
```

Then $`|D_j|\asymp_\beta \beta^{2j}j^u`$ by comparing translates of a fixed fundamental cell with the product. Its smallest side tends to infinity, so translating $`D_j`$ by any fixed order element changes $`o(|D_j|)`$ points. We claim

```math
                 |S_{[-j,j]}\cap D_j|=(1-o(1))|D_j|.                    \tag{4}
```

Write $`A_{j,I}`$ for the sums on $`[-j,j]`$ whose digits on $`[-I,I]`$ agree with the fixed baseline. These sets decrease as $`I`$ increases. For each fixed $`I`$, every ordinary embedding cube of radius $`T`$ centered at a point of $`D_j`$ contains $`\gg_\beta T^d`$ points of $`A_{j,I}`$ for $`T\ge T_I`$ fixed and then $`j`$ sufficiently large depending on $`I,T`$. Here and below cubes may equivalently use a Euclidean ball in the compact coordinates.

To see this, subtract the frozen sum, a fixed translation for this $`I`$. Use the two wings $`A,B`$ above with $`m=j`$. The normalized expanding center of each wing in its own expanding real coordinate is $`C\beta^{j+1}`$ because its scale is $`\beta^{I+1}`$ and its width is $`j-I`$. Its opposite real coordinate is $`O_\beta(\beta^{-I})`$. In each expanding coordinate aim within a window of width $`T/4`$ around the corresponding target. In each compact space aim within distance $`T/8`$ of half the desired compact vector. All these windows lie strictly inside the respective charts (2) for $`j`$ sufficiently large, by the choice of $`b_0,c_0`$. Volume comparison in (2) supplies at least $`c_\beta\beta^{-I}T^{u+1}`$ choices per wing after shrinking the target windows by their bounded approximation errors. These are $`O_\beta(\beta^I)`$ in the relevant real place and $`O_\beta(1)`$ at the compact places. The pair sums lie inside the original cube. In a fiber the common differences are $`O_\beta(\beta^{-I})`$ in both real places and $`O(T)`$ at the compact places, giving multiplicity $`O_\beta(1+\beta^{-2I}T^u)`$. Taking $`T_I`$ sufficiently large proves the local count with an absolute-for-$`\beta`$ density independent of $`I`$.

For completeness, sample $`h`$ uniformly from $`D_j`$ and form the array $`X_I(a)=\mathbf1_{\{h+a\in A_{j,I}\}}`$ for $`a\in O`$ and $`I\ge0`$ (ignore indices $`I>j`$ or fill them by zero). From any sequence $`j\to\infty`$ one can pass to a common distributional limit on this countable product of binary spaces by diagonal extraction. Its law $`\mu`$ is invariant under all translations in $`a`$, by the translation estimate for $`D_j`$. Let $`U_I=\{X_I(0)=1\}`$ and $`U_\infty=\bigcap_I U_I`$. For each fixed $`I`$ take the finite set $`C_T`$ of order points in a cube about zero as in the local count. The limit almost surely has $`\sum_{a\in C_T} X_I(a)\ge c|C_T|`$ with $`c>0`$ independent of $`I`$. Integrating over any translation-invariant event $`F`$ and using stationarity gives $`\mu(F\cap U_I)\ge c\mu(F)`$.

The event $`U_\infty`$ is itself translation invariant up to null sets. For any fixed $`a,I`$ choose a reserved baseline flip adding $`a`$ outside $`[-I,I]`$, contained in $`[-I',I']`$. Finite arrays satisfy $`X_{I'}(0)\le X_I(a)`$ for every $`j\ge I'`$, by making exactly that change. The inequality persists in the limit, at every translate as well. Applying it also to $`-a`$ proves invariance. Use $`F=U_\infty^c`$ in the preceding inequality and let $`I\to\infty`$. The left side tends to zero, so $`\mu(U_\infty)=1`$. Every subsequential limit therefore has full occupancy at its origin even with the center bit fixed. This proves (4).

## Completing an arbitrary residue class

First fix a large integer $`j`$; its eventual choice will depend only on $`\beta`$. Take a main half-width $`m\gg j`$. We will combine a word in $`S_{[-j,j]}`$ with two independent wings $`A=S_{[j+1,m]}`$ and $`B=S_{[-m,-j-1]}`$. Use (2) at an accuracy $`\delta\lt b_0/100`$, fixed independently of $`j`$. Every residue class has a representative $`y`$ in the box

```math
 \begin{gathered}
 |r(y)-C\beta^{m+1}|,\ |r'(y)-C\beta^{m+1}|\le b\beta^{m+1}/4,
 \\ \|v(y)\|\le c_\delta m/8,
 \end{gathered}
 \qquad\text{if }\ \beta^{2m}m^u\ge C_\beta' D.                        \tag{5}
```

Indeed this translated box has product of radii $`V\asymp_\beta\beta^{2m}m^u`$. In the rescaled box the ideal lattice has covolume $`C_\beta D/V`$. Every nonzero ideal element has norm divisible by $`D`$ because its principal ideal is contained in $`\mathfrak a`$. Hence its scaled length is $`\gg_\beta(D/V)^{1/d}`$. Minkowski's second theorem bounds the last successive minimum, and hence the covering radius, by $`C_\beta(D/V)^{1/d}`$. Enlarging the constant in (5) makes each coset meet the box. This also works for noninvertible ideals in the order.

We count wing sums with $`y-A-B`$ in $`D_j`$. Aim with the expanding coordinate of $`A`$ at $`r(y)-C\beta^{j+1}`$ within $`b_0\beta^{j+1}/4`$. Aim with the other expanding coordinate of $`B`$ at $`r'(y)-C\beta^{j+1}`$ with the same tolerance. The uncontrolled opposite real coordinates are $`O_\beta(\beta^{-j})`$. The expanding accuracy from (2) is $`\delta\beta^{j+1}`$, smaller than one quarter of these tolerances. For fixed $`j`$ and sufficiently large $`m`$ the entire windows are inside the outer charts by (5).

For $`A`$ use compact targets throughout a ball of radius $`c_\delta m/8`$ around zero. For each resulting word with compact coordinate $`v_A`$, use $`B`$ with compact targets within $`c_0 j/4`$ of $`v(y)-v_A`$. Both compact windows are inside the rotated charts of radius $`c_\delta(m-j)`$; the fixed compact accuracy $`K_\delta`$ is absorbed by the margins for large $`j`$. Volume comparison with the fixed errors in (2), after dividing the real coordinate by $`\beta^{j+1}`$, supplies $`\gg_\beta m^u`$ choices for $`A`$ and $`\gg_\beta j^u`$ choices for $`B`$ at each $`A`$. Every resulting difference $`y-A-B`$ lies in $`D_j`$. Each point occurs at most $`O_\beta(1+\beta^{-2j}m^u)`$ times by the common-difference bound used in (3). Thus, first taking $`j`$ large and then $`m`$ large enough depending on $`j`$, these differences occupy at least $`c_\beta^*|D_j|`$ distinct sites of that same lattice box. The constant $`c_\beta^*>0`$ is independent of $`j,m,\mathfrak a,y`$.

By (4) we can fix $`j`$ once so that fewer than $`c_\beta^*|D_j|`$ sites there are missing from the middle word. At least one of the differences $`y-A-B`$ is therefore represented on $`[-j,j]`$. The three disjoint intervals give a representative in $`S_{[-m,m]}`$ for every class. Multiplication by the unit $`\beta^m`$ permutes the quotient and converts these to ordinary binary words of width $`2m+1`$. The least $`m`$ in (5) satisfies $`2m+1=(\ln D-u\ln\ln D)/\ln\beta+O_\beta(1)`$. Conversely the native embedding box gives $`|S_{[0,n-1]}|\ll_\beta\beta^n n^u`$. This is at least $`D`$ at any complete window, proving the opposite bound and (1).
