# Arbitrary subdivisions of subcubic trees with all branch vertices on a path

OpenAI Codex and Cinna Davis

**Theorem.** Let $`T`$ be a finite tree of maximum degree at most three with every branch vertex on a single path. Then the ordinary chromatic symmetric function determines $`T`$ among all finite trees.

The edges between consecutive branch vertices and the pendant paths may all have arbitrary positive lengths. In particular there is no spacing, divisibility or distinctness condition. The open question of Stanley (<https://github.com/1337isnot1337/solved-conjectures/issues/315>) concerns all trees.

We use the reduced-edge polynomial (<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/stanley-tree-isomorphism/SPINE-TRANSFER.md>), the endpoint convolution (<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/stanley-tree-isomorphism/ENDPOINT-POLES.md>) and the twig-order theorem (<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/stanley-tree-isomorphism/TWIG-ORDER.md>). These recover the path condition for the branch vertices, the bags of twig lengths and the list of lengths of the interior twigs up to reversal. They settle the case of different end bags.

Assume a smallest counterexample by order. A path is recognized by its degrees. A single branch vertex is settled by Crew's twig theorem (<https://doi.org/10.1016/j.disc.2021.112682>). With two branch vertices the bags and the total length suffice. We can therefore take $`n\ge1`$ interior branch vertices and identical end bags, each of total length $`E`$. Orient the two rival trees to have the same interior twig lengths $`d_1,\ldots,d_n`$. The trunk, including its degree-two vertices, has length $`L`$ in edges. Its spacings are $`l_1,\ldots,l_{n+1}`$, with sum $`L`$, and $`s_i=\sum_{j\le i}l_j`$. Primes denote the rival. Write $`\bar i=n+1-i`$ on interior indices. The distances from the right are $`t_i=L-s_{\bar i}`$.

## Locating the first difference

We first prove that if $`d`$ is not palindromic, then the first changed spacing lies strictly after the first asymmetric pair of twig lengths.

Let $`\delta_j=l_j-l'_j`$. In the spectral degeneration of the twig-order theorem, take one coefficient beyond (1) there. Use dimension $`n+4`$ so moments through index $`n+3`$ are independent. The two trees have matching twigs, including the same choice of outer leaf at each end. All terms differentiating the vertex matrices or the outermost lengths cancel. An internal length matrix is $`I+h l_j D+O(h^2)`$. Thus, writing $`G(w)`$ for (1) there with word $`w`$, we obtain

```math
 \sum_{j=1}^{n+1}\delta_j G(d^{(j)})=0, \tag{1}
```

where $`d^{(j)}`$ inserts a zero just before $`d_j`$, or after the word for $`j=n+1`$. The zero signifies the extra factor $`D`$. The moment formulas hold for this formal letter as well.

Set $`N=n+1`$, $`f_i=d_i-d_{\bar i}`$, $`F_i=\sum_{a\le i} f_a`$. Put

```math
 U_i=d_i\sum_{j\le i}\delta_j\quad(1\le i\le n),\qquad
 U_0=U_N=F_0=0,\qquad u_i=U_i-U_{i-1}.
```

The weighted sum of letters in position $`i`$ of the inserted words is $`-u_i`$, using $`\sum\delta_j=0`$. By the one-choice term in (1), $`u`$ is antisymmetric on $`1,\ldots,N`$. In particular $`U_i=U_{N-i}`$. The weighted sum of the products at $`i\lt j`$ equals $`-u_i d_{j-1}-d_i u_j`$, by splitting according to the insertion position. Adding its reflection and changing sign gives

```math
 C_{ij}=u_i f_{j-1}+f_i u_j.
```

Consequently we may substitute $`C_{ij}`$ for the products of letters in the vanishing two-choice formula (2) of the twig-order theorem, with word length $`N`$. The coefficients of three positive moments give, for $`a,b\ge1`$ and $`a+b\le n`$,

```math
 u_a f_b+u_b f_a=(u_a+u_b)f_{a+b}+(f_a+f_b)u_{a+b+1}. \tag{2}
```

Indeed the three indices are $`a,b,N-a-b`$, and $`C_{a,N+1-b}=-u_a f_b-f_a u_b`$. Sum over the three possible middle indices, with common repetition when indices coincide. The two-moment coefficient with ordered index $`i`$ is
$`-\sum_{j\gt i}C_{ij}-\sum_{j\le i} C_{j,i+1}+C_{i,i+1}`$. The reflected contribution is the same. This yields

```math
 u_i F_i=u_{i+1} F_{i-1}\qquad(1\le i\le n). \tag{3}
```

Summing (2) over $`a+b=i`$ and using (3) gives $`\sum_{a=1}^{i-1}u_a f_{i-a}=U_i F_i-U_{i-1}F_{i-1}`$, also valid for $`i=1`$. A further sum gives

```math
 U_i F_i=\sum_{a=1}^{i-1}U_a f_{i-a}. \tag{4}
```

Suppose $`f\ne0`$. The vector $`u`$ is nonzero because $`d_i\gt 0`$ and the spacings differ. Let $`p,q`$ be their first nonzero indices, respectively for $`u,f`$. We have $`p\le\lfloor N/2\rfloor`$, $`q\le\lfloor n/2\rfloor`$. Normalize each first value to one by separate scaling. At index $`q`$ equation (3) gives $`u_q=0`$. Suppose $`p\lt q`$. Equation (2) for $`a+b=q`$ gives $`u_a=-u_{q-a}`$, hence $`U_q=0`$ and $`q\gt 2p`$.

If $`p\ge2`$, we must have $`f_{q+1}=0`$. Otherwise (2) for $`a+b=q+1`$ with $`2\le a,b\le q-1`$ gives $`u_a=-u_{q+1-a}`$. Together the two reflections force $`u_1=\cdots=u_{q-1}`$, impossible. Equation (2) on $`q,r`$ for $`1\le r\lt p`$ now gives $`u_{q+r+1}=0`$ since $`u_q=u_r=f_r=0`$. Then (3) at $`q+1`$ gives $`u_{q+1}=0`$. Hence $`U_{p+q}=0`$, contradicting (4) there, whose right side is $`U_p f_q=1`$.

If $`p=1`$, (4) at $`q+1`$ gives $`u_{q+1}F_{q+1}=1`$. Equations (3) at $`q+1`$ and (2) at $`1,q`$ give $`u_{q+2}=1`$ and $`f_{q+1}=0`$. Therefore $`u_{q+1}=1`$. Inductively, if $`i\ge q+2`$ and $`i\le n`$, (2) at $`1,i-1`$ gives $`2f_i=0`$ since $`f_1=f_{i-1}=0`$ and $`u_1=u_{i-1}=1`$. Then (3) gives $`u_{i+1}=1`$. This contradicts the reflected nonzero value of $`f_q`$. We conclude $`p\gt q`$ as asserted.

## Two competing prefixes

Now let $`p`$ be the first index at which either left or right distances differ between the trees. The endpoint convolution gives

```math
 \frac{(1-x^{d_p})(x^{-s_p}-x^{-s'_p})}{\prod_{j\le p}(1-bx^{d_j})}
 =-\frac{(1-x^{d_{\bar p}})(x^{-t_p}-x^{-t'_p})}
 {\prod_{j\le p}(1-bx^{d_{\bar j}})} . \tag{5}
```

Both differences are nonzero. It suffices to use positions through $`\lceil n/2\rceil`$, since these give all distances or leave just one central spacing determined by the total. For a nonpalindromic list this $`p`$ is the first nonzero index of $`u`$ above. Thus some earlier twigs differ between the left and right readings of the same tree.

If $`d`$ is palindromic, choose the orientation of the rival to maximize initial agreement of the two readings. There must again be an earlier difference between the left and right readings within the first tree. Otherwise (5) would give the same unordered pair of distances at $`p`$ and reversal would align them without losing an earlier match.

In particular $`p\ge2`$. Put $`a=d_p`$, $`b_0=d_{\bar p}`$, $`u=|s_p-s'_p|`$, $`v=|t_p-t'_p|`$, where $`u,v`$ now denote positive integers. The denominators in (5) have constant coefficient one in $`b`$, so they agree. Thus the twig multisets through $`p`$ agree from the two ends. Putting $`b=0`$ shows that the earlier position on the left and the earlier position on the right occur in opposite trees. It also gives

```math
 \max(s_p,s'_p)=\max(t_p,t'_p),\qquad
 \{a,u\}=\{b_0,v\}=\{r,K\},\qquad r\le K. \tag{6}
```

Indeed the least Laurent exponent on each side identifies the larger distance. After that removal, the products of two factors $`1-x^j`$ determine the two lengths with multiplicity.

Take the trunk from the left end through the earlier possible position of twig $`p`$, including all previous twigs and both twigs at the left end, but omit twig $`p`$ itself. Call this tree $`W`$ and root it at the terminal bare vertex. Do the same from the right to form $`W'`$. Here the prime on $`W'`$ indicates the opposite end. The two trees have equal order

```math
 m=1+E+\min(s_p,s'_p)+\sum_{j\lt p}d_j
  =1+E+\min(t_p,t'_p)+\sum_{j\lt p}d_{\bar j}
```

by (6) and the equal multisets through $`p`$. They cannot be isomorphic as rooted trees. Reading from the terminal leaf toward the opposite end recovers the earlier distances and twigs, since at each interior branch vertex the continuation toward the endpoint contains another branch vertex. These data differ between the two readings.

## A prefix series from the ordinary invariant

Write $`X_j`$ for the component variables in the signless spanning-forest polynomial, and $`U(H)`$ for that polynomial on a tree $`H`$. Let $`M`$ denote the order of the whole tree. The known derivative sum

```math
 \sum_{j=1}^M z^{M-j}\frac{\partial U(T)}{\partial X_j}
 =\sum_{S\ne\varnothing\ {\rm connected}} z^{M-|S|}
       \prod_{H\ {\rm component\ of}\ T-S} U(H) \tag{7}
```

marks one component. Let $`Y_i`$ be $`U`$ of a path on $`i`$ vertices, $`Y_0=1`$, $`Y(z)=\sum_{i\ge0}Y_i z^i`$ and $`R_j=\sum_{i=0}^j Y_i z^i`$.

For orders below $`M-\max(E,\max_i d_i)`$, every marked set in (7) meets the trunk. Divide (7) by the product of $`R_j`$ over all twigs. The result, through these orders, is a product $`P_L P_R`$. A factor $`P_L`$ starts with one. For each edge cut on the trunk add

```math
 z^{|H|} U(H) / \prod_{j\ {\rm on}\ H} R_j ,
```

where $`H`$ is the entire left part and the product uses the twigs on it. Define $`P_R`$ from the right. Indeed the marked interval on the trunk omits such a part on either side, possibly empty. Each twig on the interval can leave a path of any order up to its own length outside the marked set. The incompatible pairs of omitted parts have total order at least $`M`$.

Here is a useful expansion of $`P_L`$. For a rooted tree $`H`$ let $`H+k`$ mean that a path of $`k`$ more edges is attached to the root, with new root the far endpoint. Write $`G_H=\sum_{k\ge0} z^k U(H+k)`$. Start with just the left end and its two twigs as $`H_0`$, rooted at their common vertex. Extend the trunk indefinitely. The initial series is $`1+z^{1+E}G_{H_0}/\prod_{j\ {\rm at\ left}}R_j`$. Insert the interior twigs successively from left to right. At each step let $`H`$ be the prefix ending at the attachment vertex immediately before its twig of length $`d`$ is added, and $`B`$ the product of $`R_j`$ over all preceding twigs. The change in the series is

```math
 -\frac{z^{|H|} Y(z)}{B R_d}\sum_{k=0}^{d-1}z^k U(H+k). \tag{8}
```

Extending indefinitely changes nothing in the required range since the first extra cut has order $`M-E`$.

For a proof of (8), use a formal variable $`Z`$ for the size of the root component minus one and a linear functional $`\phi(Z^i)=X_{i+1}`$. The rooted message $`P_H(Z)`$ enumerates forests with this root factor and ordinary variables on the other components. Then $`U(H)=\phi(P_H)`$ and extending by one edge acts by $`A f=Z f+\phi(f)`$. The operator $`A`$ is self-adjoint for the pairing $`\phi(fg)`$. Put $`Q_d=A^d1=\sum_{j=0}^d Y_j Z^{d-j}`$. Adding the twig multiplies the rooted message by $`Q_d`$. Hence

```math
 G_H=Y(z)\phi(P_H/(1-zZ)),\qquad
 \frac{R_d-z^d Q_d}{1-zZ}=\sum_{k=0}^{d-1} z^k Q_k .
```

The old tail uses $`G_H`$ and the new one uses $`z^d G_{H\ {\rm with\ twig}}/R_d`$. Their difference is (8).

## The first surviving coefficient

Interchange the trees so that the left position $`p`$ is earlier in the first one. In the difference of the two left series the changes at $`p`$ give exactly

```math
 -\frac{z^m Y(z)}{B R_a}
 \left(\sum_{j=0}^{r-1}z^j U(W+j)
       -\sum_{j=K}^{K+r-1}z^j U(W+j)\right). \tag{9}
```

Indeed the two intervals of indices in (8) start at $`0,u`$ and both have length $`a`$. On the right the sign is opposite and the tree is $`W'`$. The preceding factors $`B`$ are those of the respective ends. Later twig insertions start strictly beyond $`m`$.

We may compare the products $`P_L P_R`$ at order $`m`$, obtaining $`U(W)=U(W')`$. The range justification is given below. By minimality the trees are isomorphic without roots. Denote their common polynomial by $`J`$. It is irreducible over the rationals since it is $`X_m`$ plus a polynomial in smaller variables.

For any positive $`k`$ we have

```math
 U(W+k)-U(W'+k)\not\equiv0\pmod{J}. \tag{10}
```

To see this, identify the two unrooted trees and call the marked leaves $`c,c'`$. On their connecting path record the orders of the components after deleting its edges, in path order. This list is not palindromic. If the leaves meet opposite ends of the branch path, every component is a path rooted at its end, possibly just a point, so a palindrome would give an automorphism interchanging the leaves. If they meet the same end, there is just one nonsingleton component and a palindrome would put it at the center, again giving the automorphism.

Let $`D(t)`$ sum $`t^i`$ over the proper nonempty prefix sums of the list of orders. Reversing the list gives $`t^m D(1/t)`$. The difference of the distributions counting both sides of each edge cut in the two extensions is

```math
 (t^k-1)(D(t)-t^m D(1/t)),
```

up to sign. Edges off the connecting path and edges of the appended path make equal contributions. The difference is nonzero because the strictly increasing prefix sums recover the list. Thus the two-component terms of the two forest polynomials differ. A multiple of $`J`$ with zero one-component term and homogeneous weight $`m+k`$ could differ in its two-component terms only at $`X_m X_k`$, by giving $`X_i`$ weight $`i`$. But the total number of single edge cuts is the same. This proves (10).

Compare the series now modulo $`J`$. Both differences vanish through order $`m`$. If $`r\ge2`$, (9) at order $`m+1`$ immediately contradicts (10) with $`k=1`$. No later insertion can start so early.

Suppose $`r=1`$. First handle the case $`n=2p-1`$, when the disputed twig is central. Here $`a=b_0`$, $`u=v`$. In the rooted message notation the two whole polynomials differ up to sign by

```math
 \phi\big(P_W [A^u,Q_a] P_{W'}\big),
```

where $`Q_a`$ denotes multiplication and the bracket is the commutator. When $`u=1`$ this bracket is $`[1\phi,Q_a]`$, with $`1\phi`$ the operator $`f\mapsto\phi(f)1`$. When $`a=1`$ it is $`[1\phi,A^u]`$, since multiplication by $`Q_1`$ equals $`A-1\phi+X_1 I`$. In either case the displayed difference is, up to sign, $`J(U(W'+K)-U(W+K))`$, impossible by (10).

It remains to take $`r=1`$ with $`n\ge2p`$. Compare at the first order $`m+h`$ with $`1\le h\le K`$ where either $`h=K`$ or a subsequent interior twig starts a term (8) at one of the ends. No such later term through $`m+K`$ can come from the tree with the delayed position at that end if its delay is $`K`$. If the twig length at $`p`$ is $`K`$, even the earlier tree has its next term starting at or beyond $`m+K+1`$. Consequently any new start here is from the earlier tree at an end with length one and delay $`K`$, and can only be the very next interior twig at that end.

All lower coefficients of each difference vanish modulo $`J`$, so at this order the multipliers from the opposite end can be replaced by their constant term one. The two terms from (9) at $`h=K`$ have opposite signs with equal one-component counts. A new start on just one side is impossible, since it gives an unmatched $`X_{m+h}`$, which cannot occur alone modulo $`J`$. In the absence of new starts we are at $`h=K`$ and (10) applies directly.

If both sides have new starts, the two new prefixes are obtained from $`W,W'`$ by attaching a twig of length one at the root and an additional path of $`h-1`$ edges there. Here $`h\ge2`$. If $`h\lt K`$, their difference cannot vanish modulo $`J`$, by the same two-component argument as (10). The identical added parts have total size $`h`$ and shift exactly the same connecting-path cuts as a path extension of that size.

If $`h=K`$, subtract the respective plain path extensions in (9) from those new prefixes. For either rooted prefix the difference is obtained by multiplying its message by

```math
 Q_1 Q_{h-1}-Q_h=X_1 Q_{h-1}-Y_h .
```

The remaining difference modulo $`J`$ is therefore, up to sign, $`X_1(U(W+h-1)-U(W'+h-1))`$. This is nonzero by (10), since $`J`$ is irreducible and does not divide $`X_1`$.

Finally all uses of (7) lie in its stated range. For $`n=2p-1`$ the order is $`M=2m+a+u-1`$. We need order $`m`$ and, only when $`r\ge2`$, order $`m+1`$. Both are below $`M-\max(E,\max_i d_i)`$ since $`E`$ and the earlier twig lengths are strictly below $`m`$. For $`n\ge2p`$ we have

```math
 M\ge2m+a+b_0+\max(u,v)+\sum_{p\lt i\lt \bar p} d_i .
```

Indeed the two disputed vertices are distinct and in one tree the greater delay occurs at one end. The two prefixes include both attachment vertices. Thus $`M-(m+K)`$ exceeds every intervening twig length, $`E`$, all earlier lengths and $`a,b_0`$, using (6). This justifies the comparisons through $`m+K`$ and finishes the proof.

## Scope and checks

This is a restricted result toward Stanley's original question on page 170 of <https://sites.math.washington.edu/~billey/classes/Hopf.algebra/bulletins/stanley.1995.pdf#page=5>. Branch vertices need not occupy consecutive positions and pendant paths may be longer than their separating edges. For example one may choose end bags $`\{1,3\}`$, the four interior twig lengths $`1,3,3,1`$ in order and spacings $`2,1,k,3,1`$ for any $`k\ge 1`$. This family has repeated end bags with both their lengths recurring in the interior and falls outside the earlier sufficient tests for different bags, a missing length or equal spacings. For the comparison with previous path classes see <https://github.com/1337isnot1337/solved-conjectures/blob/63e13e981b10f14ca17583876ac2952533c88dec/research/stanley-tree-isomorphism/SPINE-TRANSFER.md#scope-and-verification>. The literature search is bounded. No resolution of the unrestricted problem is claimed.

On 27 December 2026 a separate OpenAI Codex session reviewed the written proof at Git blob `146748c5e7921ea2d17267a0343541e3dd0327f2` before formatting and this section. Assuming the three previous arguments it checked the moment identities and their first-difference consequence, the equal-order prefixes, the marked-component series, the cut argument modulo the prefix polynomial and all final cases. It found no mathematical gap. This review did not cover code or priority. The result has no Lean verification.

The finite checker at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/stanley-tree-isomorphism/check_leaf_extensions.py> compares the prefix product to the spanning-forest expansion, checks the inserted zero by exact interpolation, and tests both commutators and the final fork identity. The tracking issue at <https://github.com/1337isnot1337/solved-conjectures/issues/315> records the checks.
