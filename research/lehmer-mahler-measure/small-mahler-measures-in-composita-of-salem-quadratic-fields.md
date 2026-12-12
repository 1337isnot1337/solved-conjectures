# Small Mahler measures in composita of Salem quadratic fields

Fix a totally real field $`F`$ of degree $`d\ge2`$ and one real embedding $`v`$. Identify $`F`$ with its image under $`v`$. Adjoin the positive square roots of all elements of $`F`$ which are positive at $`v`$ and negative at every other real place. Call the resulting real field $`L`$. For each of its quadratic subfields over $`F`$ having this sign pattern, let $`\epsilon_K>1`$ be the primitive positive relative norm-one unit at the chosen embedding. Write $`\varphi=(1+\sqrt5)/2`$. Then
```math
  \min_{\substack{u\in\mathcal O_L\\M(u)>1}}M(u)
    =\min\left(\varphi,\min_K\epsilon_K\right).
```
The degrees of elements on the left are unbounded. Each $`\epsilon_K`$ on the right is a Salem number of degree $`2d`$. In particular, a uniform lower bound above one for all Salem numbers is equivalent to a uniform lower bound above one for all nontrivial measures in all these composita. This treats reciprocal polynomials with several expanding pairs when their fields have the indicated multiquadratic structure. The general reciprocal problem has no such hypothesis. [The even-degree reduction for the full problem](forcing-even-degree-in-lehmers-problem.md).

## Small measure forces relative norm one

An element of $`L`$ lies in a finite compositum $`E`$ of the indicated quadratic fields. At $`v`$ every extension is real. At every other real place complex conjugation negates each of the generating square roots. It gives the same involution $`c`$ of the elementary abelian group $`G=\mathop{\mathrm{Gal}}(E/F)`$. The fixed field of $`c`$ is totally real. We can include one quadratic generator even when the element lies in $`F`$.

Let $`u`$ be a nonzero algebraic integer in $`E`$, of absolute degree $`n`$. Then $`z=u c(u)`$ is a totally real algebraic integer and $`h(z)\le2h(u)`$ for the absolute logarithmic height. If $`z\ne1`$, it is also distinct from $`-1`$ because its value at a compact place is positive. Schinzel's theorem now gives
```math
   h(z)\ge\tfrac12\log\varphi,\qquad M(u)\ge\varphi^{n/4}.
```
If $`n\le3`$, then $`u`$ itself is totally real. This is immediate in degrees one and two. In degree three, $`[F(u):F]`$ is either one or two. In the latter case two distinct conjugates are real over $`v`$ and the third must be real. Schinzel gives $`M(u)\ge\varphi`$ for a nontrivial measure in degrees two and three, and a rational integer of nontrivial measure has measure at least two. Thus every $`1<M(u)<\varphi`$ in the compositum comes from a relative norm-one unit. For any fixed $`B>1`$, the same holds for $`1<M(u)\le B`$ once $`n>4\log B/\log\varphi`$. [Schinzel's totally real height bound](https://doi.org/10.4064/aa-24-4-385-399).

## Character sums recover the actual Mahler measure

Suppose $`uc(u)=1`$ and $`M(u)>1`$. Every conjugate over a compact place of $`F`$ has modulus one. Choose a real embedding over $`v`$ at which $`|u|>1`$. This value occurs exactly $`[E:\mathbb Q(u)]`$ times among the embeddings of $`E`$, all over $`v`$. Its multiplicity there is the order of the stabilizer $`H`$ of $`u`$ in $`G`$. Hence $`\mathbb Q(u)=E^H`$ contains $`F`$. Replace $`E`$ by this field and $`G`$ by $`G/H`$. The restriction of $`c`$ remains nontrivial. This step removes the multiplicity that an ambient height calculation would introduce.

Set $`x_g=\log|g(u)|`$ at the chosen real embedding. Then $`x_{gc}=-x_g`$. For each character $`\chi:G\to\{1,-1\}`$ with $`\chi(c)=-1`$, the fixed field $`K_\chi`$ of its kernel is quadratic, real over $`v`$ and complex everywhere else over $`F`$. Dirichlet's unit theorem gives relative norm-one rank one, since norms include the squares of the units of $`F`$ and the absolute unit ranks differ by one. The real embedding gives torsion $`\{\pm1\}`$. Its positive generator $`\epsilon_{K_\chi}>1`$ has one conjugate outside the circle among all embeddings of $`K_\chi`$. Multiplicity one forces it to generate $`K_\chi`$. Its other conjugates comprise the reciprocal and $`2d-2`$ conjugates on the circle. In particular it is Salem. For the relative norm of $`u`$ put
```math
   a_\chi=\sum_{\chi(g)=1}x_g
          =\log|N_{E/K_\chi}u|\ \in\ (\log\epsilon_{K_\chi})\mathbb Z.
```
This norm is a relative norm-one unit of $`K_\chi`$. The character coefficient $`\sum_g\chi(g)x_g`$ is $`2a_\chi`$ for these characters and zero for every other character. Fourier inversion and $`x_{gc}=-x_g`$ give
```math
  \log M(u)=\frac{1}{|G|}\sum_{g\in G}
       \left|\sum_{\chi(c)=-1}a_\chi\chi(g)\right|
       \ \ge\ \max_\chi |a_\chi|.
```
Indeed, multiplying the inner sum by one character and averaging extracts its coefficient. At least one coefficient is nonzero. This proves the lower bound by a quadratic generator. Conversely each generator occurs in $`L`$, and so does $`\varphi`$, since $`\sqrt{5a}/\sqrt a=\sqrt5`$ for any generator radicand $`a`$. Such an $`a`$ exists by weak approximation. The minimum over $`K`$ exists by finiteness of algebraic integers of bounded degree and bounded measure. Every Salem number belongs to such a quadratic field over its trace field and is a power of its primitive generator. Lehmer's example has measure below $`\varphi`$, proving the asserted equivalence of infima over varying fields.

## At bounded measure only one quadratic direction survives in high degree

For two distinct quadratic fields of this kind over $`F`$, their primitive generators $`\epsilon_1,\epsilon_2`$ are multiplicatively independent. Every nonzero power still generates its field, by the unique expanding embedding, and the fields intersect in $`F`$. Their compositum has absolute degree $`4d`$. Their absolute heights are $`(\log\epsilon_i)/(2d)`$. Pontreau's explicit two-height bound therefore gives
```math
     (\log\epsilon_1)(\log\epsilon_2)
          \ge \frac{4\cdot 10^{-42}d}{(\log(12d))^{26}} .
```
The same argument applies to fields split at different distinguished real places of the same $`F`$, using algebraic conjugates for the choice of each positive generator. [Pontreau, Corollary I.1](https://www.impan.pl/shop/en/publication/transaction/download/product/82160#page=3).

For fixed $`B>1`$, once the right side exceeds $`(\log B)^2`$, there is at most one quadratic field of this type over $`F`$ with $`\epsilon_K\le B`$. Every norm-one $`u`$ of measure in $`(1,B]`$ then has only one nonzero character coefficient. The inversion formula makes $`|g(u)|`$ constant on the kernel of that character. Since all those embeddings are real, $`g(u)=\pm u`$ there, so $`u^2\in K`$. In particular $`u^2=\epsilon_K^m`$ for some nonzero integer $`m`$ at the chosen embedding. The whole bounded spectrum below $`\varphi`$ therefore comes from a single quadratic field and its square roots in sufficiently high degree. The exclusion estimate controls a second independent period. A lower bound independent of $`d`$ for the first period remains open.

There is a trace-field consequence for an individual Salem number $`\lambda`$. Suppose $`F`$ has a proper subfield $`F'`$ of relative index $`m`$, and take a second conjugate $`t'`$ of $`t=\lambda+\lambda^{-1}`$ over $`F'`$. Put $`k=[F(t'):F]\le m-1`$, since $`t`$ already gives one linear factor over $`F`$. Above $`t'`$ is a conjugate $`\lambda'`$ of modulus one. The pair $`\lambda,\lambda'`$ is multiplicatively independent by taking absolute values at the present embedding. The field of the pair has degree at most $`4dk`$ and both heights are $`(\log\lambda)/(2d)`$. The same two-height bound gives
```math
       (\log\lambda)^2\ge
           \frac{4\cdot10^{-42}d}{k(\log(12dk))^{26}},\qquad
       \log\lambda\ge
           \frac{2\cdot10^{-21}}{\sqrt{12}\,(m-1)}
           \left(\frac{e}{26}\right)^{13}.
```
For the second inequality minimize $`x/(\log x)^{26}`$ for $`x>1`$ at $`x=e^{26}`$, with $`x=12dk`$. If $`F`$ has a nonidentity automorphism one can take $`t'`$ to be the image of $`t`$, giving $`k=1`$ directly. In particular the trace degrees of a sequence approaching one must tend to infinity, its trace fields eventually have trivial automorphism group, and their least proper subfield indices tend to infinity. [Small orbits of conjugates in the general reciprocal problem](reduction-to-natural-alternating-blocks.md).

## The first square root and its two quadratic periods

Let $`\epsilon>1`$ be the primitive relative unit in a Salem quadratic $`K/F`$ and write $`t=\epsilon+\epsilon^{-1}`$. Put $`K_-=F(\sqrt{t-2})`$ and $`E=K K_-`$. The square root $`\beta=\sqrt\epsilon`$ does not lie in $`K`$. Otherwise its norm to $`F`$ would be one by positivity at a compact place, contradicting primitivity. Since $`K=F(\sqrt{t^2-4})`$, equality $`K_-=K`$ would make $`t+2`$ a square in $`F`$ and put $`\beta=(1+\epsilon)/\sqrt{t+2}`$ in $`K`$. Thus $`[E:F]=4`$. Its totally real quadratic subfield over $`F`$ is $`F_+=F(\sqrt{t+2})`$ and $`\beta=(\sqrt{t+2}+\sqrt{t-2})/2`$ at the expanding embedding. Write $`j`$ for the involution fixing $`K`$ and $`\eta`$ for the primitive positive relative generator of $`K_-`$.

In rank two the two nontrivial characters on $`c`$ are independent, so the average above is $`(|a+b|+|a-b|)/2=\max(|a|,|b|)`$. Applying this in the field actually generated by each unit gives the entire spectrum
```math
   \{M(u)>1:u\in\mathcal O_E^\times,\ uc(u)=1\}
      =\{\epsilon^m:m\ge1\}\ \cup\ \{\eta^m:m\ge1\}.
```
The subfield generators and their powers attain every value on the right.

There is also an exact count in the ambient logarithmic lattice. Set $`x=\log|u|`$, $`y=\log|j(u)|`$, $`p=x+y`$, $`q=x-y`$, $`L_0=\log\epsilon`$ and $`R=\log\eta`$. The two quadratic norms give $`p\in L_0\mathbb Z`$ and $`q\in R\mathbb Z`$. The unit $`u/j(u)`$ is fixed by $`cj`$. The periods from $`\beta`$ and $`\eta`$ are $`(L_0,0)`$ and $`(0,2R)`$. Thus the lattice in $`(p,q)`$ is precisely $`L_0\mathbb Z\times hR\mathbb Z`$ with $`h=1`$ or $`2`$. Its covolume in $`(x,y)`$ is $`hL_0R/2`$. The smaller index occurs exactly when $`\sqrt\eta\in E`$. Indeed an odd transverse period can be reduced by the displayed units to $`(0,R)`$. Its representative $`w`$ has $`wj(w)=\pm1`$ and $`w/j(w)=\pm\eta`$, so $`w^2=\eta`$ by positivity. Conversely a square root of $`\eta`$ in $`E`$ has relative norm one by compact positivity and gives $`(0,R)`$.

Equivalently $`h=1`$ exactly when $`(\eta+\eta^{-1}+2)/(t+2)`$ is a square in $`F`$. If the square root of $`\eta`$ lies in $`E`$, then its sum with its inverse belongs to $`F_+`$ and squares to $`\eta+\eta^{-1}+2`$. This sum cannot belong to $`F`$, by primitivity in $`K_-`$ and the identity $`\sqrt\eta=(1+\eta)/(\sqrt\eta+1/\sqrt\eta)`$. The squareclass is therefore that of $`t+2`$. The same identity proves the converse. For $`T\ge0`$, the count modulo sign with ambient sum of positive logarithms at most $`T`$ is exactly $`(2\lfloor T/L_0\rfloor+1)(2\lfloor T/(hR)\rfloor+1)`$, because that sum is $`\max(|p|,|q|)`$.

## The first part of the spectrum in the infinite field

Suppose that $`B\le\varphi`$ and exactly one quadratic field $`K`$ has $`\epsilon=\epsilon_K<B`$. The character formula gives a single nonzero coefficient for each $`1<M(u)<B`$, because every other primitive generator is at least $`B`$. As above $`u^2\in K`$. Thus the complete list of elements in this range consists of the signed powers of $`\beta=\sqrt\epsilon`$ that meet the bound. Indeed $`u^2`$ is a positive relative norm-one unit in $`K`$, and the preceding construction puts $`\beta`$ in $`L`$. For nonzero integers $`r`$,
```math
       M(\pm\beta^r)=\epsilon^{|r|/\gcd(2,|r|)}.
```
For even $`r`$ this is the measure in $`K`$. For odd $`r`$, the square generates $`K`$ and the element generates its quadratic extension by $`\beta`$, doubling the number of embeddings. In particular, whenever the minimum of the infinite field is below $`\varphi`$, exactly eight elements attain it. The least primitive generator is unique since it generates its field, and one can choose $`B`$ above that generator and below both $`\varphi`$ and the next generator by bounded-degree finiteness.

## Lehmer's trace field at all five places

For $`\epsilon=1.1762808\ldots`$ the trace polynomial is $`t^5+t^4-5t^3-5t^2+4t+3`$. The two relative unit groups have certified primitive generators $`\epsilon`$ and $`\eta`$, where $`24<\eta<25`$ and the latter has minimal polynomial
```math
  X^{10}-24X^9-23X^8-32X^7-42X^6-48X^5-42X^4-32X^3-23X^2-24X+1 .
```
Here $`\eta+\eta^{-1}+2=2t^3+4t^2-2t-2`$ has absolute norm $`32`$ and $`t+2`$ has norm one. Their quotient is a nonsquare, giving $`h=2`$.

One can determine the complete spectrum below $`\varphi`$ in the **infinite** field $`L(F,v)`$ for every real place of this quintic $`F`$. For a Salem unit $`1<\gamma<\varphi`$ with trace field $`F`$, put $`s=\gamma+\gamma^{-1}`$. At the expanding place $`2<s<\sqrt5`$ and the other four conjugates lie in $`(-2,2)`$. Hence $`\mathop{\mathrm{Tr}}_{F/\mathbb Q}(s^2)<21`$, an integral quadratic-form bound. In the ordered integral basis
```math
       1,\quad t^4-4t^2-t+2,\quad t,\quad t^2-2,\quad t^3-3t
```
let $`G`$ be the trace Gram matrix. Cauchy–Schwarz bounds the coordinates of $`s`$ by $`\lfloor\sqrt{20(G^{-1})_{ii}}\rfloor`$, respectively $`2,1,1,1,1`$. Exactly 56 nonzero vectors have trace norm at most 20. Sturm counts with four roots in $`(-2,2)`$ and one in $`(2,9/4)`$ leave precisely $`t`$, $`t^2-2`$ and $`t^3-3t`$. They are the traces of $`\epsilon,\epsilon^2,\epsilon^3`$, whose expanding place is always the original one. The bounds $`\epsilon^2<\varphi<\epsilon^3`$ eliminate the third.

At the original $`v`$, the only measures strictly between one and $`\varphi`$ are therefore $`\epsilon`$ and $`\epsilon^2`$, even when elements of unbounded degree are allowed in the ambient field. Exactly eight elements attain the first and four attain the second, all in the degree-twenty field above. At each of the other four $`v`$, the minimum above one is exactly $`\varphi`$. The verifier certifies both full unit groups, the trace discriminant and integral basis, the bounded trace enumeration, and the root isolations. [PARI/GP verification](verify_split_salem_unit_spectrum.gp).
