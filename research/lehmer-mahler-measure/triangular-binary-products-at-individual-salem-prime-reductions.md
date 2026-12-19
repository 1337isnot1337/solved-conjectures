# Triangular binary products at individual Salem prime reductions

Let $`1<\lambda\le2`$ be a Salem number of degree $`d`$, and write $`H=\log\lambda`$. Use either ordinary weights $`w_i=\lambda^i`$ for $`i=0,1,\ldots`$, or scalar trace weights $`w_i=\lambda^i+\lambda^{-i}`$ for $`i=1,2,\ldots`$. Divide the list in order into rows of lengths $`1,2,\ldots`$. In both lists there are binary word alphabets $`B_j`$ such that all tuple sums are distinct through every row and
```math
 |B_j|\ge \lambda^j/2,\qquad
 \log\prod_{j=1}^t|B_j|
 \ge rH-\min\{t\log2,\ tH+O(1/H)\},\qquad r=t(t+1)/2.               \tag{1}
```
The constants are absolute. For growing $`d`$ the alphabets can also satisfy $`\log|B_j|\ge(1-O(d^{-1/2}))jH`$ for **every** $`j`$. Each tuple uses one ordinary binary word. In the trace case choose the same bit at radii $`i`$ and $`-i`$ and translate the resulting word by $`r`$ sites into $`[0,2r]`$.

At each prime reduction the whole native product persists below the norm threshold stated below. In particular, if $`d\log\log q=o(\log q)`$, a triangular boundary $`r\sim\log q/H`$ supplies $`q^{1-o(1)}`$ distinct tuple sums, where $`q`$ is the size of the residue field for the chosen observable. This permits the Salem number, its degree and the reduction prime to vary together. The earlier expanding-place argument gives $`\lambda^j/12`$ for ordinary blocks, including at complex expanding places. Earlier scalar trace estimates treat a fixed Salem number. [Expanding-place alphabets](infinitely-many-independent-binary-blocks-after-a-full-power-basis.md#full-house-rate-from-one-embedding) · [Consecutive palindromic blocks at a fixed source](palindromic-binary-blocks-multiply-without-spacers-at-reciprocal-units.md)

## A spacing bound for each row

A row starts at $`a`$ and has length $`b`$. Its binary sumset has endpoints $`0,W`$, with $`W=\sum_{i=a}^{a+b-1}w_i`$, and largest adjacent gap at most $`w_a`$. Indeed $`w_{i+1}\le2w_i`$. Initially $`2w_a=w_a+w_a`$; induction gives $`w_{i+1}\le w_a+\sum_{k=a}^{i}w_k`$. On adjoining the next weight, the old sumset and its translate therefore leave no new gap larger than $`w_a`$.

Let $`R=\sum_{i<a} w_i`$, summed from the first index of the chosen list. Starting at zero, repeatedly take the smallest row value exceeding the last choice by more than $`R`$. Retain one word per chosen value. Each step is at most $`R+w_a`$ and the last choice lies within $`R`$ of $`W`$. Thus the number $`m`$ of choices satisfies $`m(R+w_a)\ge W+w_a`$. At the last differing row, its two values differ by more than the maximum possible contribution $`R`$ from earlier rows, giving the Cartesian product.

For both lists $`W\ge\lambda^a(\lambda^b-1)/(\lambda-1)`$, $`w_a\ge\lambda^a`$, and $`R+w_a\le\lambda^{a+1}/(\lambda-1)`$. For traces with positive radii, the numerator of the sum through $`a`$ is $`\lambda^{a+1}-(\lambda-1)-\lambda^{-a}`$. Hence
```math
             m\ge\max\{1,(\lambda^b+\lambda-2)/\lambda\}
                 \ge \lambda^b/2.                                    \tag{2}
```
For the last step use $`\lambda^b\ge2`$ or $`m\ge1`$. When $`bH\ge\log2`$ the stronger bound gives $`\log m\ge bH-H-2e^{-bH}`$. The sum of the exponential errors is $`O(1/H)`$, as is the sum of $`bH`$ over the positive integers $`b<(\log2)/H`$. This proves (1).

## Free initial rows

Instead of thinning the initial rows, use every bit up to the last triangular boundary strictly below $`d/2`$. The ordinary powers there are rationally independent, as are the positive traces. Indeed $`\lambda+\lambda^{-1}`$ has degree $`d/2`$, and the $`i`$th trace is a monic polynomial of degree $`i`$ in this generator. In the ordinary case the free initial boundary can be the last triangular number at most $`d`$. The later spacing test uses the full range of all preceding bits, so these initial choices preserve the product and still satisfy (1).

The first thinned row has length $`\gg\sqrt d`$. Dobrowolski gives $`H\gg(\log\log d/\log d)^3`$ for large $`d`$. Consequently $`e^{-jH}=o(H)`$ uniformly in the remaining rows as $`d\to\infty`$. Equation (2) gives $`\log|B_j|\ge jH-O(H)`$ there, proving the stated relative error for all rows. [Dobrowolski's degree bound](https://doi.org/10.4064/aa-34-4-391-401)

## A norm test at each prime

For the ordinary list reduce $`\lambda`$ at a prime ideal of $`\mathbb Q(\lambda)`$ with residue field of size $`q`$. Every nonzero difference $`D`$ of width $`r`$ has absolute norm at most $`r^d e^{rH}`$ by using $`r\lambda^r`$ at the expanding conjugate and $`r`$ at each other conjugate. For traces reduce $`\lambda+\lambda^{-1}`$ at a prime ideal of its trace field, taking $`q`$ to be the size of that residue field. Here every difference has absolute norm at most $`(2r)^{d/2}e^{rH}`$, since the distinguished real embedding has size at most $`2r\lambda^r`$ and all other embeddings have size at most $`2r`$. A difference killed by reduction has absolute norm divisible by $`q`$. Thus exact transfer holds whenever the corresponding bound is strictly below $`q`$. In particular a trace parameter in $`\mathbb F_p`$ has $`q=p`$ whether its two reciprocal lifts are split or nonsplit. Evaluating the translated mirrored word at either lift multiplies every trace value by the same nonzero scalar.

For the asymptotic claim, let $`Q=\log q`$ and $`B=\log(2+2Q/H)`$. Under $`d\log\log q=o(Q)`$ one has $`B=O(\log Q)`$ by Dobrowolski, including bounded degrees by a fixed positive lower bound for $`H`$. Take the last triangular $`r`$ with $`rH\le Q-2dB`$. Then $`rH=Q-o(Q)`$ because the omitted triangular increment costs $`O(\sqrt{QH}+H)`$, and $`dB=o(Q)`$. Both norm tests hold strictly. Also $`1/H=o(Q)`$ and $`tH=O(\sqrt{QH})`$, so (1) gives $`\log\prod|B_j|=Q-o(Q)`$. This bound applies at each qualifying reduction.

## Variable row lengths for all reciprocal signatures

Let $`K=\mathbb Q(\alpha)`$, where $`\alpha`$ is any nontorsion algebraic unit of degree $`d`$ and $`H=\log M(\alpha)`$. For ordinary words write $`S_b=S_b(\alpha)`$ and $`h=\inf_{b\ge1} b^{-1}\log |S_b|`$. For the centered trace words assume the minimal polynomial is reciprocal, write $`\iota(\alpha)=\alpha^{-1}`$ and use the trace field $`E=\mathbb Q(\alpha+\alpha^{-1})`$. Thus $`[E:\mathbb Q]=d/2`$. The largest native atom estimate for fair binary digits gives
```math
 h\ge I(H),\qquad I(H)=H-\tfrac23H^2+O(H^3)\quad(H\to0).             \tag{3}
```
[Native binary atom estimate](the-sharp-lehmer-bound-and-signed-polynomial-gcds.md#a-bound-on-the-largest-binary-word-fiber)

Fix a total width $`R\ge1`$ and any partition into consecutive rows. Ordinary positions run from $`0`$ through $`R-1`$, and trace radii from $`1`$ through $`R`$. For a row of length $`b`$ beginning at $`a`$, start with one binary representative of each value in $`S_b`$, prior to shifting the row. Select greedily, discarding every remaining value whose difference from the chosen one has absolute value at most $`3R`$ at **all** expanding embeddings. At a contracting or unit-circle embedding the absolute value of an ordinary signed $`b`$-word is at most $`b`$. All discarded differences thus have normalized Minkowski norm $`(d^{-1}\sum_\sigma|\sigma z|^2)^{1/2}\le3R`$. Distinct algebraic integers are separated by at least one in this norm by the nonzero integer norm and AM–GM. Packing balls of radius $`1/2`$ bounds the number removed per choice, including the chosen point, by $`(1+6R)^d`$. Write $`B=d\log(1+6R)`$. The chosen alphabet satisfies
```math
                           \log |B_j|\ge b h-B .                       \tag{4}
```

Use each selected word unchanged in an ordinary row, or use its same bits at opposite positions in a trace row. In the last changed row, let $`F`$ be the ordinary unshifted signed difference. There is an expanding conjugate $`z`$ with $`|F(z)|>3R`$. After division by $`z^a`$ the earlier ordinary bits contribute at most $`R`$ in absolute value. For a trace word all earlier positive and negative sites together contribute at most $`2R`$, and the current reflected sites contribute at most $`b\le R`$. Later identical rows cancel. This proves joint injectivity at every boundary, for both lists. The centered trace tuple through radius $`r`$ becomes an ordinary binary word on $`[0,2r]`$ by multiplication by $`\alpha^r`$.

Exact triangular lower budgets can be prescribed even when $`B`$ is large. Given $`t`$ with $`h(R-t)>tB`$, set
```math
 c=\frac{2[h(R-t)-tB]}{t(t+1)},\qquad
 b_j=\left\lceil\frac{B+cj}{h}\right\rceil\quad(1\le j\le t).
                                                                    \tag{5}
```
Then $`\sum_j b_j\le R`$ and (4) gives $`|B_j|\ge\lceil e^{cj}\rceil`$ for every row. Any leftover sites can be set to zero. This is a finite construction whose placement may depend on $`\alpha,R,t`$.

The preceding norm tests apply to these signatures as well. An ordinary signed word on the first $`n`$ sites has absolute $`K`$-norm at most $`n^d e^{nH}`$. At each embedding of $`E`$ choose an extension sending $`\alpha`$ to $`z`$ with $`|z|\ge1`$. A signed trace sum through positive radius $`n`$ is bounded there by $`2n |z|^n`$. The sum of these logarithmic moduli over all embeddings of $`E`$ is exactly $`H`$ because the two extensions of each embedding are an inverse pair. Thus the absolute $`E`$-norm is at most $`(2n)^{d/2}e^{nH}`$. In each case use $`q`$ equal to the residue-field size of the prime ideal in the field of the observable. A nonzero difference of norm below $`q`$ survives at that prime.

In particular, along **every** sequence of such individual reductions with $`q\to\infty`$, $`H\to0`$ and $`d\log\log q=o(\log q)`$, both constructions give products of size $`q^{1-o(1)}`$. To see the row costs, put $`Q=\log q`$, $`L=\log(2+2Q/H)`$ and $`R=\lfloor(Q-2dL)/H\rfloor`$. Dobrowolski gives $`L=O(\log Q)`$ as above. Both norm tests hold and $`RH=Q-o(Q)`$. Choose any $`t\to\infty`$ with $`t d\log(1+6R)=o(Q)`$. Equations (3) and (5) give $`c\,t(t+1)/2\ge(1-o(1))Q`$. There are no deleted primes. The ordinary width is $`R\sim(\log q)/H`$; the translated centered word has width $`2R+1`$. The dependence on $`H`$ matters when comparing this result with a width bounded by an absolute multiple of $`\log q`$.

## The fair binary entropy at every width

Under the same three limits, let $`\mu_n`$ be the law in the chosen residue field of either the ordinary sum on the first $`n`$ sites or the scalar trace sum on the first $`n`$ positive radii, with independent fair bits. With natural logarithms, for Rényi entropy of every order $`0\le s\le\infty`$,
```math
 \sup_{n\ge0,\ 0\le s\le\infty}
 \left|\frac{H_s(\mu_n)}{\log q}
       -\min\!\left\{\frac{nH}{\log q},1\right\}\right|=o(1).          \tag{6}
```
Here orders zero, one and infinity are log support, Shannon entropy and negative log maximum atom, respectively. The approximation is additive on the $`\log q`$ scale.

For $`1\le n\le R`$ the norm tests identify every native value with its distinct reduction. The ordinary maximum point mass is at most $`e^{-nI(H)}`$. A trace fiber on the native ordinary values in $`\alpha S_n`$ contains at most $`(2n+1)^{d/2}`$ elements, so the trace maximum point mass is at most $`(2n+1)^{d/2} e^{-nI(H)}`$. Both native support sizes are at most $`(Cn)^d e^{nH}`$ by the conjugate embedding box for ordinary sums, since each trace is the image of an ordinary value in $`\alpha S_n`$. The box bound uses coordinate cells of side $`1/2`$, so $`C`$ is absolute. These estimates sandwich every $`H_s`$ between $`nH-o(Q)`$ and $`nH+o(Q)`$ uniformly to radius $`R`$, because $`d\log(2R+1)=o(Q)`$ and $`R[H-I(H)]=O(QH)`$. At $`n=0`$ all entropies are zero. For $`n>R`$ adding independent increments cannot increase the maximum point mass, while the support has at most $`q`$ elements. Since $`RH=Q-o(Q)`$, the same sandwich proves (6) at every later width. The estimate concerns these entropies and leaves the total-variation distance open.

For the fiber bound fix a native ordinary value and subtract it from the other values with the same trace. Each resulting algebraic integer $`D`$ satisfies $`\iota D=-D`$ and is a signed sum of $`\alpha,\ldots,\alpha^n`$. At an embedding where $`|\alpha|>1`$ use the inverse powers from $`D=-\iota D`$ instead. All conjugates thus have modulus at most $`n`$. The differences lie in the anti-invariant subspace of real Minkowski dimension $`d/2`$ and have normalized Euclidean norm at most $`n`$. Distinct points have mutual distance at least one by AM–GM applied to the absolute integer norm of their difference. Comparing disjoint balls of radius $`1/2`$ with the enclosing ball of radius $`n+1/2`$ gives $`(2n+1)^{d/2}`$.

## What a counterexample would look like in prime cycles

For ordinary binary sums in the scalar group of prime order, Lehmer fails if and only if there are dyadic intervals $`(X_j,2X_j]`$ with $`X_j\to\infty`$ and sets $`\mathcal P_j`$ of $`X_j^{1-o(1)}`$ primes in these intervals with the following property. Each $`p\in\mathcal P_j`$ admits a multiplier $`x_p`$ of order at least $`(\log_2p)^2`$ and a time $`T_p`$. Writing $`\mu_{n,x_p}`$ for the ordinary fair-bit law, one has

```math
 \min_{p\in\mathcal P_j}\frac{T_p}{\log p}\longrightarrow\infty,
 \qquad
 \sup_{p\in\mathcal P_j,\ n\ge0,\ 0\le s\le\infty}
 \left|\frac{H_s(\mu_{n,x_p})}{\log p}
          -\min\{n/T_p,1\}\right|\longrightarrow0.
```

If Lehmer fails, choose nontorsion algebraic units $`\alpha_j`$ with $`H_j=\log M(\alpha_j)\to0`$. After fixing each source, Chebotarev gives a positive fraction of the primes in every sufficiently large dyad splitting completely in its normal closure. The product of the nonzero absolute norms of $`\alpha_j^i-1`$ for $`i\le(\log_2(2X))^2`$ has log size $`O_{\alpha_j}((\log X)^4)`$. Its prime divisors remove a vanishing fraction of the split primes as $`X\to\infty`$ for that fixed source. Choose the successive $`X_j`$ large enough that at least $`X_j^{1-1/j}`$ split primes remain and $`[\mathbb Q(\alpha_j):\mathbb Q]\log\log(2X_j)/\log X_j\le1/j`$. At each of them take a reduction $`x_p`$ and $`T_p=(\log p)/H_j`$. Its order meets the cutoff. Equation (6) gives the displayed uniform error, since any selection of one prime from each dyad satisfies its three limits. Equation (5) supplies the triangular product there as well.

Conversely take order-zero entropy at $`n=\lceil\log_2p\rceil+1`$. Uniformly in these primes the support has size $`p^{o(1)}`$, and every shorter ordinary binary support is contained in it. Hence for every fixed $`\delta>0`$ all these primes are eventually $`\delta`$-bad in the sense of Breuillard and Varjú. Their order cutoff is $`(\log_2p)\log_2\log_2\log_2p`$, which our marks exceed. Under Lehmer their Theorem 4(c), with exponent $`1/2`$, bounds the total number of $`\delta`$-bad primes up to $`2X_j`$ by $`O(X_j^{1/2})`$ for some fixed $`\delta>0`$. This contradicts the family sizes. The same converse works with $`|\mathcal P_j|\ge X_j^a`$ for any fixed $`a>0`$, by choosing their exponent below $`a`$. [Breuillard and Varjú, Theorem 4(c)](https://doi.org/10.19086/da.8306)

## A high-order mark with Salem lifts of different sizes

The degree restriction matters even for Salem numbers approaching two. Let
```math
 T_n(X)=\frac{X^n(X-2)-(1-2X)}{X-1},\qquad
 T_4(X)=X^4-X^3-X^2-X+1 .
```
The latter has a Salem root $`\lambda_0\in(1,2)`$. Its trace equation is $`Y^2-Y-3=0`$. One root exceeds two, while the other belongs to $`(-2,2)`$. The reciprocal quadratic over the trace field is irreducible because its discriminant is negative at the latter embedding.

For $`n\ge4`$, $`T_n`$ has only one root outside the unit circle, a real $`\lambda_n\in(3/2,2)`$ tending to two. Rouché's theorem on the unit circle gives exactly one exterior root of $`X^n(X-2)-t(1-2X)`$ for $`0<t<1`$, since there $`|X-2|=|1-2X|`$. Continuity gives at most one exterior root at $`t=1`$. The numerator changes sign between $`3/2`$ and two, and $`2-\lambda_n=(2\lambda_n-1)\lambda_n^{-n}`$. By reciprocity $`\lambda_n^{-1}`$ is the only interior root. The minimal polynomial of $`\lambda_n`$ contains both, since otherwise its nonzero integer constant term would have absolute value $`\lambda_n\in(1,2)`$. All remaining factors are cyclotomic by Kronecker's theorem. Bounded-degree algebraic units with all conjugates of modulus at most two form a finite set, so the degree tends to infinity and $`\lambda_n`$ is Salem for all large $`n`$.

Every root of unity $`\zeta`$ of $`T_n`$ has order $`k\in\{1,2,6\}`$. Indeed $`(2-\zeta)(2+\zeta^n)=3`$. If $`k>1`$, the norm $`\Phi_k(2)>1`$ since $`|2-\zeta'|>1`$ for each conjugate. Its only possible prime divisor is three. At a prime above three dividing $`2-\zeta`$, the prime-to-three part of the order survives reduction, and $`\zeta\equiv2`$ has order two. Thus $`k=2\cdot3^a`$. For $`a\ge2`$ one has $`\Phi_k(2)=u^2-u+1>3`$ with $`u=2^{3^{a-1}}\equiv-1\pmod9`$, so the norm is $`3\pmod9`$ and cannot be a power of three.

Take primes splitting completely in the fixed splitting field of $`T_4`$. A positive proportion in each large dyad $`(X,2X]`$ remain after excluding those with a root $`x`$ of order $`m\le\sqrt X/\log X`$, since the logarithms of the nonzero absolute norms of $`\lambda_0^i-1`$ through that cutoff sum to $`O(X/\log^2 X)`$. At a remaining prime outside the fixed discriminant take a root $`x`$ of order $`m`$ and put $`n=4+pm`$. Since $`x^m=1`$ and $`n\equiv4\pmod p`$, both $`T_n`$ and its derivative agree with $`T_4`$ and its derivative at $`x`$. The order excludes all cyclotomic factors of $`T_n`$, so Hensel's lemma realizes $`x`$ as a degree-one reduction of the Salem unit $`\lambda_n`$ as well. [Chebotarev density theorem](https://websites.math.leidenuniv.nl/algebra/Lenstra-Chebotarev.pdf#page=3)

Take a triangular $`r\sim\log p/\log\lambda_n`$. At this same mark the full ordinary width-$`r`$ support and the scalar support on the first $`r`$ positive traces both have size
```math
                         p^{\log\lambda_0/\log2+o(1)} .
```
For the upper bound evaluate first at the fixed $`\lambda_0`$. The expanding coordinate has size $`O(\lambda_0^r)`$, the remaining coordinates have size $`O(r)`$, and the ordinary or trace lattice gives at most $`r^{O(1)}\lambda_0^r`$ values. For the lower bound apply (1) and the individual norm test at $`\lambda_0`$, where $`r\log\lambda_0/\log p\to\log\lambda_0/\log2<1`$. Both supports reach $`p^{1-o(1)}`$ at the longer width belonging to $`\lambda_0`$. This example leaves the optimal degree cutoff open.
