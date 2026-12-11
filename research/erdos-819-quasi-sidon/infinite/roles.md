# Separating the roles of two summands

Here we prove the finite coding lemma used for [Cilleruelo's question](README.md). Throughout this lemma the two summands have specified roles $`X,Y`$. They can have different scales.

## The lemma

Fix positive integers $`W,H`$ and $`\varepsilon\gt0`$. There exist an arbitrarily large integer $`M`$, an integer $`Z`$ with $`M/512\le Z\le M/256`$, and maps
```math
 X_{a,i}, Y_{b,j}:\{0,\ldots,Z-1\}\longrightarrow(\mathbb Z/M\mathbb Z)^2
```
indexed by scales $`0\le a,b\lt W`$ and tags $`1\le i,j\le H`$. Each map is injective. For each choice of indices with $`i\ne j`$, keep all but at most $`\varepsilon Z^2`$ ordered pairs of inputs. On the retained pairs the sum of the two outputs has the following properties.

1. Given $`\max(a,b)`$ and whether $`a=b`$, one can tell which scale is larger if they differ.
2. Given the unordered pair of tags, one can tell which role has which tag.
3. Once the two scales and tags are known in order, one can recover the two inputs.

Here “recover” means uniqueness among retained pairs. In particular the decoding in item 1 cannot use the smaller scale. That distinction is important when the scales are far apart.

## A coordinate for each possible largest scale

Use an arbitrarily large odd prime $`p`$. In $`\mathbb F_p`$ choose a nonsquare $`q`$ outside $`\{-1,-3,-1/3\}`$. Put
```math
 c=(1+q)/2,\qquad d=-(1+q^{-1})/2 .
```
Let $`P_\alpha(x)=(x,\alpha x^2)`$ and $`V(x)=(0,x)`$. For each $`0\le k\lt W`$ use a fresh plane over $`\mathbb F_p`$ with one freely chosen field parameter per role.

| Condition | Point for the first role | Condition | Point for the second role |
| --- | --- | --- | --- |
| $`a\lt k`$ | $`P_1(x)`$ | $`b\ne k`$ | $`P_{-1}(y)`$ |
| $`a=k`$ | $`P_c(u)`$ | $`b=k`$ | $`P_d(v)`$ |
| $`a\gt k`$ | $`V(x)`$ | | |

When $`k=\max(a,b)`$ and the scales differ, the two possible sums lie on opposite sides of a quadratic character test. Indeed
```math
 P_c(u)+P_{-1}(y)=P_1(x)+P_d(v)
```
implies $`u-v=x-y`$ and $`cu^2-dv^2=x^2+y^2`$. Subtract half the square of the first equality from the second and double. This gives
```math
 q(u+v/q)^2=(x+y)^2 .
```
Both sides vanish. Thus $`v=-qu`$, $`x=-y`$ and $`2y=v-u`$. At most $`p`$ input pairs on either side can occur in an intersection. Discard them. This proves the first decoding assertion in the plane model.

The sum of $`V`$ and any parabola determines both parameters. The pair $`P_1,P_{-1}`$ is invertible given $`x+y\ne0`$, so discard the $`p`$ exceptional pairs. Three possible pairs of parabolas remain,
```math
 (P_c,P_{-1}),\qquad (P_d,P_1),\qquad (P_c,P_d).
```
The order in this list matters. In each pair the first curve belongs to a role whose scale equals $`k`$. For the middle pair the roles have been reversed. Our next step distinguishes the two branches of each quadratic equation while charging a constant factor only to that first curve. A charge at all $`W`$ coordinates would destroy the density.

## Resolving the quadratic ambiguity

Take one pair $`P_\alpha,P_\beta`$ from the list. Our exclusions imply
$`\alpha\beta(\alpha+\beta)(\alpha-\beta)\ne0`$.
For any $`(x,y)`$ the only possible other preimage of its sum is
```math
 x'=\frac{2\beta}{\alpha+\beta}(x+y)-x,\qquad
 y'=\frac{2\alpha}{\alpha+\beta}(x+y)-y .
```
This follows by fixing $`x+y`$ in $`\alpha x^2+\beta y^2`$. The formula is an involution. Make one binary coordinate for every two-element orbit $`e`$, ignoring the fixed points. Denote the set of coordinates by $`E`$. Let $`S_x`$ consist of the orbits containing first entry $`x`$ and let $`T_y`$ be the corresponding set for second entry $`y`$.

* Every $`S_x`$ and $`T_y`$ has size $`m=p-1`$. For a fixed first entry there is exactly one fixed point, and a nontrivial orbit uses two distinct first entries. The same holds for second entries.
* Each coordinate belongs to exactly two of the $`S_x`$.
* $`|S_x\cap T_y|\le2`$. One orbit can contain the pair $`(x,y)`$. For the other possibility, start at $`(x,z)`$ and require $`y'=y`$. The coefficient of $`z`$ in $`y'`$ is nonzero.

Adjoin $`m-2`$ more binary coordinates, called the message positions. We now give the two roles vectors in $`\mathbb F_2^{E}\times\mathbb F_2^{m-2}`$. Define “first” and “second” here by the order in the displayed list, regardless of which curves have actually been selected. For instance, for the middle pair the second role in that order is always $`X`$.

* When the first role uses $`P_\alpha(x)`$, fix its bits on $`S_x`$. For each $`e`$ assign opposite bits to its two possible first entries. All other bits, including its message positions, are free. When this role uses a different curve, simply fix its message positions at zero and take every bit on $`E`$ free.
* The second role has $`m-2`$ free bits. It places them unchanged at its message positions. On $`E`$ it writes linear functions of those bits, zero on $`T_y`$ when it uses $`P_\beta(y)`$. When it uses a different curve take the forbidden set to be empty.

For each possible forbidden set $`T`$, choose the linear functions so that on **each** $`S_x\setminus T`$ they have rank $`m-2`$. Process the coordinates outside $`T`$ in any order. At each step there are at most two sets $`S_x`$ involved. For each whose rank is still below $`m-2`$, avoid the span of its previous rows when picking the next row. The union of two proper subspaces is never the whole space, even over $`\mathbb F_2`$. There are at least $`m-2`$ available coordinates for each $`x`$, proving the assertion.

When both designated curves occur and there are two possible preimages, the bit at their orbit distinguishes them. The second contribution there is zero for both candidates. Thus the field parameters are recovered. Once the parameters are known, in **every** case the second message is determined. Either read it at the message positions, or subtract the prescribed first bits on $`S_x`$ and use the rank property. The entire second vector is then known, so subtraction recovers the first. The construction is applied separately for all three listed pairs and every $`k`$.

If the first role uses the designated curve it has $`|E|-2`$ free bits instead of $`|E|`$. The second role always has $`m-2`$. Across all scales $`X`$ pays two bits twice, at $`k=a`$, and $`Y`$ pays two bits once, at $`k=b`$. The loss in the product of the two cardinalities is thus exactly a factor of 64, independent of $`W`$.

## Separating two assignments of tags

For completeness here is a separate calculation for the second decoding assertion. Use a large prime $`l\equiv3\pmod4`$ with $`l\gt H`$, and a generator $`g`$ of $`\mathbb F_l^\times`$. Work in
```math
 \mathbb Z/(l-1)\mathbb Z\times\mathbb F_l\times\mathbb F_l^2\times\mathbb Z/2\mathbb Z .
```
Write $`B_i=(i,i^2)`$ and $`D_i=(1,2i)`$. The points of the two roles are
```math
 (h,u,B_i u+D_i g^h,h\bmod 2),\qquad
 (r,v,B_j v+D_j g^{-r},0).
```
Here $`h,r`$ are free residues modulo $`l-1`$ and $`u,v`$ are free field elements. Let the sum be $`(s,w,t,e)`$ and discard $`s=0`$. Applying $`z\mapsto z_2-(i+j)z_1`$ gives
```math
 t_2-(i+j)t_1+ijw=(i-j)(1-g^{-s})g^h .
```
Swapping the tags negates the candidate for $`g^h`$. Its exponent changes by the odd integer $`(l-1)/2`$, so $`e`$ selects the order. Now $`h,r`$ are determined, and $`w,t_1`$ give an invertible linear system for $`u,v`$.

## Packing the coordinates into two equal cyclic groups

List the cyclic factors of all the planes, binary vectors and tag coordinates in any order. Represent them by mixed-radix digits, putting a guard digit of radix $`G`$ immediately **below** every listed digit. For guards the first role $`X`$ has arbitrary digits and $`Y`$ has zero digits. Let $`M`$ be the product of all radices, including guards. Discard pairs for which any first guard equals $`G-1`$. No carry can now leave a guard, since the incoming carry is at most one. Thus the sum modulo $`M`$ gives every listed sum in its own cyclic group. Once these data have been decoded, subtraction of the full second summand recovers all guards. No loss is charged for the number of digits in this conversion except for the discarded guards.

The two resulting cardinalities $`U,V`$ do not depend on the indices. By the free-bit count and the tag group sizes,
```math
 U\mid M,\qquad UV/M=\frac1{64}\frac{l-1}{2l}\ge\frac1{192}.
```
The divisibility follows factor by factor, including the $`(l-1)l`$ choices on the first side in the tag group. For a second cyclic coordinate modulo $`M`$ give $`X`$ the digits $`0\le h\lt M/U`$ and $`Y`$ the multiples $`(M/U)r`$, $`0\le r\lt U`$. Their sum determines both. The resulting cardinalities are $`M`$ and $`UV`$. Restrict each to any $`Z=\lfloor M/256\rfloor`$ choices and enumerate those choices.

Before restriction, the discarded proportion is bounded by $`(W+1)/p+1/(l-1)+D/G`$, where $`D`$ is the number of listed digits. The restriction increases this by a factor at most $`512^2`$. Choose $`p,l`$ large first and then $`G`$ sufficiently large. This completes the lemma.
