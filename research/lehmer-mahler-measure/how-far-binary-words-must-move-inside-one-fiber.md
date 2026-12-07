# How far binary words must move inside one fiber

Let $`B(v)=\sum_{i=0}^{n-1}v_i a_i`$ in an abelian group, and fix a nonempty endpoint fiber $`F=B^{-1}(y)`$ of density $`e^{-E}=|F|/2^n`$. Join two words in $`F`$ when their Hamming distance is at most $`r`$. Each edge changes at most $`r`$ digits and preserves the endpoint throughout the reconfiguration. For the affine walk $`z\mapsto xz+b`$ on $`\mathbb F_p`$, take $`a_i=x^i`$, reading the binary digits in reverse time. All the upper bounds apply at the original width $`n=\lceil\log_2 p\rceil`$, at every multiplier and for the specified endpoint.

## The move size for one large component

For $`0<\delta\le1/3`$ a single component contains at least $`(1-\delta)|F|`$ words whenever
```math
                r+1>\sqrt{2n\big(E+\ln(1/\delta)\big)}.                  \tag{1}
```
In particular a peak atom $`e^{-o(n)}`$ gives one component containing a $`1-o(1)`$ fraction of that fiber using moves of weight $`o(n)`$. Conversely, splitting a specified fiber into two sets each containing a fraction at least $`\delta`$ with no edge between them costs $`E\ge (r+1)^2/(2n)-\ln(1/\delta)`$.

Write $`\mu`$ for uniform measure on the cube and $`d_A`$ for the distance to $`A`$. The bounded differences inequality in each direction gives $`\Pr(\pm(d_A-\mathbb E d_A)\ge t)\le e^{-2t^2/n}`$ for $`t\ge0`$. Since $`d_A=0`$ on $`A`$, its mean is at most $`\sqrt{(n/2)\ln(1/\mu(A))}`$. If $`A,B`$ have distance $`D`$, the upper tail on $`B`$ therefore gives
```math
       D\le \sqrt{\tfrac n2\ln(1/\mu(A))}
                +\sqrt{\tfrac n2\ln(1/\mu(B))}.                          \tag{2}
```
If the largest component has size below $`(1-\delta)|F|`$, group components into two sets each of size at least $`\delta|F|`$. One component of size at least $`\delta|F|`$ suffices for the first set. If all are smaller, stop when their combined size first reaches $`\delta|F|`$, leaving at least $`(1-2\delta)|F|`$ words. Their distance is at least $`r+1`$, so (2) proves (1). [McDiarmid, *On the method of bounded differences*](https://doi.org/10.1017/CBO9781107359949.008)

## Short paths which follow the original order of the digits

Fix $`1\le s\le n`$ consecutive blocks covering the coordinates, each of length at most $`\ell`$. For $`0<\eta<1`$ put
```math
 z=\ln((s+1)/\eta),\qquad
 q=\left\lceil\sqrt{\tfrac n2(E+z)}+\sqrt{\tfrac n2z}\right\rceil .
                                                                            \tag{3}
```
At least a fraction $`1-\eta`$ of ordered pairs $`v,v'`$ in $`F`$ have a walk of at most $`s`$ moves of weight at most $`2q+\ell`$ joining them inside $`F`$. At the $`i`$th block boundary the word on the walk may be taken within $`3q`$ changes of the word using the first $`i`$ blocks of $`v'`$ and the rest of $`v`$. Some starting word consequently reaches at least $`(1-\eta)|F|`$ words in at most $`s`$ moves.

To see this, couple a uniform $`v\in F`$ and an ambient uniform word $`U`$ with $`\Pr(d(v,U)>q)\le e^{-z}`$. Indeed any $`A\subset F`$ of relative mass greater than $`e^{-z}`$ has $`\mu(A)>e^{-E-z}`$. Its $`q`$-neighborhood has ambient mass at least $`1-e^{-z}`$ by the mean and upper-tail bounds above. Thus the relative mass of any $`A`$ exceeds the ambient mass of its neighborhood by at most $`e^{-z}`$. In the bipartite transport network put the required marginal masses on the source and sink edges and unlimited capacity on pairs at distance at most $`q`$. The minimum cut transports all but at most this maximum deficit. Couple the residual masses arbitrarily.

Take two independent such pairs $`(v,U),(v',U')`$. Replacing successive blocks of $`U`$ by those of $`U'`$ gives ambient uniform words at every intermediate boundary. Each lies within $`q`$ of $`F`$ except with probability at most $`e^{-z}`$. The two endpoint couplings and the $`s-1`$ intermediate tests fail with probability at most $`(s+1)e^{-z}`$. On success use $`v,v'`$ at the ends and a nearest word of $`F`$ at each intermediate boundary. Consecutive choices differ in at most $`q+\ell+q`$ sites. Each ambient intermediate differs from the corresponding crossover of $`v,v'`$ in at most $`2q`$ sites, which proves the tracking assertion.

For example, suppose $`\ln n=o(E)`$ and $`E=o(n)`$. For fixed $`\varepsilon>0`$ take block length $`\lceil\varepsilon\sqrt{nE}\rceil`$ and any $`\eta\to0`$ with $`\ln(1/\eta)=o(E)`$. All but a vanishing fraction of pairs then need at most $`O_\varepsilon(\sqrt{n/E})`$ moves, each changing at most $`(\sqrt2+\varepsilon+o(1))\sqrt{nE}`$ digits. Thus the leading constant in (1) can be approached even when bounding the number of steps.

The number of moves has an exact asymptotic above this scale. With $`z=\ln((2s+1)/\eta)`$ in (3), the same success probability holds with move size $`2q+\ell/2+\sqrt{\ell z/2}`$. Indeed the two ambient endpoints are independent, so the number of changed sites on each block of length $`l`$ is $`\mathrm{Bin}(l,1/2)`$. Its upper tail costs at most $`e^{-z}`$ per block. In the opposite direction, condition two independent cube words to belong to $`F`$, at a cost $`e^{2E}`$ in probability. The lower binomial tail gives distance at least $`n/2-\sqrt{(n/2)(2E+\ln(1/\eta))}`$ except with probability $`\eta`$. Each move can cover at most $`r`$ of these sites.

Let $`d_r`$ denote the shortest number of moves, with value infinity between different components. For independent uniform words in the specified fiber,

```math
 \sqrt{n(E+\ln n)}=o(r),\quad r=o(n)
 \qquad\Longrightarrow\qquad
            \frac{2r}{n}d_r(v,v')\longrightarrow1
                          \quad\text{in probability}.                    \tag{3a}
```

In fact take $`\eta=1/n`$, $`u=\sqrt{n(E+\ln n)}/r`$ and consecutive blocks of length at most $`\lceil 2r(1-\sqrt u)\rceil`$ with only the last block shortened. The two error terms in the move size are $`O(ur)`$, whereas $`r\sqrt u\gg ur+1`$. Thus at most $`(1+o(1))n/(2r)`$ moves suffice, and the preceding lower bound gives the reverse inequality. In particular the total number of digit flips along this path exceeds the Hamming distance by only $`o(n)`$ with probability tending to one.

## Independent relations at a smaller move size

For any integer $`1\le t\le n`$, some $`n-m`$ differences of pairs in this same fiber have weight at most $`2t`$ and a triangular $`(n-m)`$-column minor with diagonal entries $`\pm1`$, where
```math
                   \sum_{j=0}^{\min(t,m)}\binom mj\le e^E.                \tag{4}
```
Start with $`F`$. In the current coordinate slice choose two different surviving words at distance at most $`2t`$ whenever such a pair exists. Record their difference and fix one differing coordinate to its more common bit in the slice. The surviving density relative to the new cube never decreases. Later differences vanish on all earlier pivots. At termination the words form a binary code of minimum distance greater than $`2t`$, so their radius-$`t`$ balls are disjoint in the remaining $`m`$ coordinates. Dividing by their number gives (4). This applies the sphere-packing bound repeatedly inside a single prescribed fiber. [The block minimum-distance test](how-slow-binary-growth-can-pass-every-local-independence-test.md#what-the-same-tests-certify-at-finite-width)

In particular if $`E=o(n)`$ and $`\varepsilon>0`$, take $`t=\max(1,\lceil(1+\varepsilon)E/\ln(n/E)\rceil)`$ for $`E>0`$. Then $`m=o(n)`$. Otherwise on a subsequence $`m\ge c n`$, and $`\binom mt\ge(m/t)^t> e^E`$ for large $`n`$, since $`t=o(n)`$ and $`\ln(m/t)\ge(1-o(1))\ln(n/E)`$ when $`E`$ is bounded away from zero. When $`E\to0`$, (4) already gives $`m=0`$. The unit minor makes these relations independent over every field. Over the integers their quotient of $`\mathbb Z^n`$ is free of rank $`m`$, since the pivot variables can be eliminated without dividing. For the power list their polynomial gcd over any field has degree at most $`m`$: all rows are multiples of the gcd in the space of polynomials of degree below $`n`$. Thus the same sparse tests annihilate at most $`m`$ distinct scalar multipliers in any one field, counting the multiplicities of their common roots. The gcd conclusion assumes at least one recorded row.

## One list of tests for the same reference word in every field

For the power list, a word $`v`$ also denotes its polynomial $`v(T)=\sum_i v_iT^i`$. For a scalar $`z`$ in any field write $`p_v(z)=2^{-n}|\{w:w(z)=v(z)\}|`$. Given $`F`$ as above at the original scalar and $`\Delta>0`$, put
```math
 j=\left\lceil\frac{\ln(8n(1+\log_2 n))}{\Delta}\right\rceil,\qquad
 K=1+2j,\qquad \eta=\frac1{8K}.                                        \tag{4a}
```
There is a single $`v\in F`$ and a list of at most $`Ks`$ signed moves along at most $`K`$ walks starting from $`v`$ inside $`F`$, each move of weight at most $`2q+\ell`$ from (3). In every field, simultaneously, any scalar $`z`$ at which all the listed moves vanish satisfies
```math
                              p_v(z)\ge e^{-E-\Delta}.                   \tag{4b}
```
Thus the tests certify the mass of this particular word's endpoint after a change of multiplier or characteristic. Three walks suffice when $`\Delta\ge\ln(8n(1+\log_2 n))`$. As one example, when $`\ln n=o(E)`$ and $`E=o(n)`$, a fixed additive loss $`\Delta>0`$ requires $`O_{\Delta,\varepsilon}(\ln n\,\sqrt{n/E})`$ moves of weight at most $`(\sqrt2+\varepsilon+o(1))\sqrt{nE}`$.

If $`|F|=1`$, take the empty list, since $`v`$ always represents its own endpoint. Otherwise choose $`v`$ reaching at least $`(1-\eta)|F|`$ words by (3), and choose one such word $`w_0\ne v`$. Its difference $`D_0=w_0-v`$ is a nonzero signed polynomial which vanishes at the original scalar. In particular it has degree at least one. Call $`z`$ bad when $`p_v(z)<e^{-E-\Delta}`$. Independently sampling $`w`$ uniformly in $`F`$ gives $`\Pr(w(z)=v(z))\le 2^n p_v(z)/|F|<e^{-\Delta}`$ at each bad $`z`$.

Take $`j`$ independent words in $`F`$ and let $`G`$ be the monic rational gcd of their differences from $`v`$ and $`D_0`$, dropping identically zero differences. With failure probability at most $`ne^{-j\Delta}`$ every complex root of $`G`$ is good, by testing the at most $`n-1`$ roots of $`D_0`$. The monic irreducible factors of $`G`$ are integral because the nonzero differences have leading coefficient $`\pm1`$. At every root of any such factor reduced in positive characteristic, all words equal to $`v`$ at a complex root of the same factor still equal $`v`$, by monic divisibility. Good characteristic-zero roots therefore give good roots at all of their reductions.

To bound additional common roots, write $`b`$ for the largest degree of the nonzero differences collected so far. Form an integer matrix whose rows are all their monomial shifts of degree below $`2b`$, written in $`2b`$ columns. Its rank is $`2b-\deg G`$. Indeed, modulo one input of degree $`b`$, the other inputs generate the ideal of the gcd, using multipliers of degree below $`b`$. Adding shifts of the degree-$`b`$ input supplies all multiples of $`G`$ of degree below $`2b`$. The same rank formula holds over each prime field, with its own gcd $`G_p`$, because the leading coefficients survive. One fixed nonzero minor of full rational rank has absolute value at most $`n^b`$ by Hadamard. For each prime $`p`$, it is divisible by $`p^{\deg G_p-\deg G}`$, by the rank drop and Smith normal form. Consequently at most $`n\log_2 n`$ additional roots, summed over the algebraic closures of **all** prime fields, can occur outside the reductions of $`G`$. This remains true when $`G=1`$ or when factors acquire repeated roots.

Use $`j`$ further independent words from $`F`$. Conditional on the previous tests, the chance that any additional bad root survives is at most $`n\log_2 n\,e^{-j\Delta}`$. The chance that any of the $`2j`$ sampled words has no prescribed walk from $`v`$ is at most $`2j\eta`$, without conditioning on a root event. The total of the three failure bounds is less than one by (4a). Choose successful words and list their walk moves together with those on the walk to $`w_0`$. Each endpoint difference is the sum of its signed moves. A common zero of the moves must therefore pass every endpoint test. In an arbitrary field such a zero is algebraic over its prime field since it solves $`D_0=0`$, so the preceding root counts exhaust the possibilities. This proves (4b). [Four sampled collisions and common roots in one characteristic](what-four-binary-collisions-reveal-about-competing-multipliers.md)

## A sharp obstruction from distinct jumps in a prime cycle

Take any sufficiently large prime $`p`$ and $`n=\lceil\log_2p\rceil`$. Write $`m=n-1`$ and choose an integer $`K\equiv m\bmod2`$ with $`\sqrt{n\ln n}=o(K)`$ and $`K=o(n)`$. Use the $`m`$ distinct jumps $`B+i`$, where $`B=n^3`$ and $`i`$ ranges through $`-(m-1),-(m-3),\ldots,m-1`$. Use $`KB`$ for the last jump. All jumps are distinct and positive, their total is below $`p`$, and all their moment sums $`\sum_i i v_i`$ lie in an interval of length less than $`B`$.

Choose a most frequent moment $`M`$ among words in the ordinary coordinates of weight $`(m+K)/2`$. The fiber at $`B(m+K)/2+M`$ consists exactly of two classes. With last bit zero the required weight is $`(m+K)/2`$, and with last bit one it is $`(m-K)/2`$. Both require moment $`M`$. Reflection and complementation $`v_i\mapsto1-v_{-i}`$ preserve the moment and interchange the classes. Each has between $`\binom m{(m+K)/2}/(2m^2+1)`$ and $`\binom m{(m+K)/2}`$ elements. Stirling's formula and the expansion of binary entropy at $`1/2`$ give
```math
   E=\frac{K^2}{2m}+O\!\left(\ln n+\frac{K^4}{m^3}\right)
       \sim \frac{K^2}{2n}.                                                \tag{5}
```
Every pair across the two classes differs in at least $`K+1`$ digits. At radius $`K`$ every component therefore has at most half the fiber, and a pair of independent words fails to connect with probability at least $`1/2`$. This realizes the leading constant of (1) for a specified endpoint of a prime-cycle sum with distinct jumps. The construction uses a freely chosen jump list. The sharp threshold for a largest fiber of consecutive geometric powers remains open.
