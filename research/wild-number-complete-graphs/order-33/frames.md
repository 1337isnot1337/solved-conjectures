# A lower bound on the probability of winning

Fix the root and the 33 matchings as in the [statement](README.md). Write $`p`$ for the probability of a winning uniform partition. This proof specializes the [order-39 frame argument](../order-39/frames.md), keeping the winning outcomes in every average. We give the counting rules and the extra inequalities below. The order-39 estimates on marked triples are not needed.

## Frames and witnesses

For $`h=6,9,\ldots,30`$ take a uniform $`h`$-set of ordinary points as hub and partition its complement uniformly into $`t=(33-h)/3`$ exterior triples. A frame **passes** if no nonempty collection of the exterior triples has closed union. Write $`P_h`$ for this probability. Unless marked unconditional, an average includes the pass indicator as a factor, with no division by $`P_h`$.

Use hub sets $`A`$ of size $`a=3,6,9`$ with $`2a\le h`$. Write $`U_j(A)`$ for the number of choices of a colour and $`j`$ exterior triples whose union with $`A`$ is closed for that colour. On a passing frame a given colour has at most one witness at $`A`$. Otherwise the symmetric difference gives a forbidden exterior union, with the correct root bit. Set

```math
 U=\sum_j U_j,\qquad B=[U>0],\qquad M=\sum_j(1-2j/t)U_j .
```

Use $`M`$ only at $`h\le24`$. Complementing the argument and the exterior collection fixes $`U,B`$ and negates $`M`$. On triples put $`E=U_0=g`$ and $`D=[E>0]`$. We use $`I=1`$ with the same frame weight. On pass $`U\le33`$. In fact $`U(A)\le33-h+a`$ by excluding the distinct colours from any fixed member of $`A`$ to the opposite hub side.

Write $`L_i(F,G)`$ for the weighted mean product on two uniform ordered arguments meeting in $`i`$ points. The means and products in [frame.py](frame.py) use the diagonal and complement identities above. In particular $`B`$ acts as one on every witness field at the same argument and $`DE=E`$. Use the [subdivision projection lemma](../subdivision/subdivision.md#squared-norms) and [its rational change of basis](../subdivision/levels.py) on the $`L_i`$. As in the [earlier construction](../order-39/frames.md#products-and-squared-norms), the matrices of the resulting inner products $`H_r`$ at every common degree $`r`$ are positive semidefinite. A half-size field of given complement sign has zero projection at degrees of the wrong parity.

Use these matrices on pass. For failure, subtract passing products from unconditional products, omitting $`B`$. At degree zero also include $`C_j=U_j(\varnothing)`$ for $`1\le j\le t`$ and the number $`R`$ of exterior triples with $`D=1`$. All these scalars vanish on pass.

## Unconditional products

An ordinary $`u`$-set is closed in a fixed colour in $`\binom{16}{\lfloor u/2\rfloor}`$ ways, using the mate of the root exactly when $`u`$ is odd. Thus the unconditional mean of $`U_j(A)`$ is

```math
 33\binom tj\binom{16}{\lfloor (a+3j)/2\rfloor}/\binom{33}{a+3j}.
```

For arguments of sizes $`a,b`$ meeting in $`i`$ points, two choices of $`j,k`$ exterior triples with $`l`$ in common give ordinary sets of sizes $`u=a+3j,v=b+3k`$ and intersection $`w=i+3l`$. Their contribution to the product is the count of ordered pairs of closed sets with these sizes and colours, multiplied by

```math
 \frac{\binom tj\binom jl\binom{t-j}{k-l}}
      {\binom{33}u\binom uw\binom{33-u}{v-w}}.
```

Sum over $`l`$. [cycles.py](cycles.py) evaluates the [two-colour count](../subdivision/subdivision.md#evaluating-the-unconditional-moments) directly. Choose one membership bit per edge of each matching. At a vertex the incident bits tell whether to add one to $`u`$, to $`v`$ and, when both are set, to $`w`$. Skip the vertex of the root. On each alternating cycle, fix the first bit, walk round extending by both choices, then close with that bit. Multiply the polynomials for the cycles. The three exponents stay below 64, so the base-64 packing has no carries.

For each of the 33 equal-colour terms use 17 doubled edges, with independent bits on the copies. The $`33\cdot32`$ distinct-colour terms depend only on the half-lengths of alternating cycles, root cycle first. There are 176 types, all parts at least two with sum 17. Sorting the parts after the first gives unique representatives.

For products with $`D`$ use the [immediate triple counts](../order-39/frames.md#unconditional-entries) at this order. Put $`W=528`$, $`N=5456`$, $`s=m/W`$ and $`h_i=n_i/W`$. A supported triple of multiplicity $`g`$ gives counts $`27+g,3-g,3-g,g`$ of colours in the four classes indexed by an internal edge and the presence of the root mate, in order $`00,10,01,11`$. Indeed there are three colours of each kind of incidence. The intersection has size $`g`$. Multiply by $`D`$ and average to get $`(W/N)(27s+1,3s-1,3s-1,1)`$. For each class $`i,r`$ take $`j`$ of its $`i`$ internal edges and $`v=l-2j-(u\bmod2)r`$ of its $`3-r-2i`$ ordinary edges crossing out of the triple. Complete the $`\lfloor u/2\rfloor`$ edges from the other $`16-i-(3-r-2i)`$. The dot product of the four counts of choices with the displayed averages, divided by $`\binom3l\binom{30}{u-l}`$, gives the mean product for $`D`$ and the closure count on a uniform $`u`$-set meeting the triple in $`l`$ points. This is `d_product`. For exterior choices multiply by the appropriate binomial coefficient.

Let $`d_x`$ count supported triples through $`x`$, and put $`f=s^2`$ and $`q=\sum_x d_x^2/(33\cdot48^2)`$. The normalized degrees $`d_x/48`$ lie in $`[1/3,1]`$, with mean $`s`$. Use the positive semidefinite matrix with rows $`(1,s),(s,f)`$ and $`f\le q\le 1-4(1-s)/3`$ by the secant bound. For the counts $`A_l`$ of ordered supported triples with intersection $`l`$, repetition allowed, use

```math
\begin{aligned}
 A_3&=Ws,& A_2&=6Wh_1,
 \\ A_1&=33\cdot48^2q-3A_3-2A_2,& A_0&=W^2 f-A_1-A_2-A_3.
\end{aligned}
```

At a point-pair the three labels split as $`1+1+1,2+1`$ or $`3`$, so the number of unequal ordered extensions is twice the number of weight-one extensions. This gives $`A_2`$. Count shared points for $`A_1`$ and divide each $`A_l`$ by $`N\binom3l\binom{30}{3-l}`$ to obtain $`L_l(D,D)`$ without the pass weight. We also use

```math
 192q\le31(s+2h_1)+99 f .
```

This is the [incidence bound](../avoidance.md). Sum the squares of $`496d_{xy}+3m-32(d_x+d_y)`$ over pairs, with $`d_{xy}`$ the number of supported extensions. Use $`\sum d_{xy}^2=3m+6Wh_1`$. See the [Lean proof](../WildSupportDegree.lean).

## Degree moments using multiplicities

Write $`v_x=d_x/48`$, $`w_x=d_x-48s`$ and $`Z_A=\sum_{x\in A}w_x`$. Put $`H=h_1+h_2/2+h_3/3`$ and $`L=\sum_x w_x^2=144W(q-f)`$. Summing over supported triples gives

```math
\begin{aligned}
\sum_A g(A) Z_A^2 &=45L,
\\ \sum_A g(A)(1/g(A)-s)Z_A&=L,
\\ \sum_A g(A)(1/g(A)-s)^2 &=W(H-f).
\end{aligned}
```

Indeed the weighted degrees on points and pairs are 48 and three, so the first sum has diagonal $`48L`$ and off-diagonal $`-3L`$. In the second use $`\sum_x d_xw_x=L`$. By Cauchy–Schwarz, $`144q\le99f+45H`$. When $`L=0`$ use the last identity directly.

We also retain the variation among multiplicity classes. Put $`D_A=\sum_{x\in A}v_x/3`$ and $`u_{xy}=(v_x+v_y)/2`$. Let $`a,b,c`$ be the sums of $`D_A`$ on triples of multiplicity one, two and three respectively, each divided by $`W`$. Counting with and without multiplicity gives $`a+2b+3c=s`$ and $`a+b+c=q`$. Thus $`a=(3q-s-b)/2`$ and $`c=(s-q-b)/2`$. Each entry lies between zero and the corresponding $`h_i`$.

Write $`G(x,y,t)`$ for the symmetric matrix with top left block $`\mathop{\mathrm{diag}}(x)`$, last column $`(y,t)`$. Use the two positive semidefinite matrices

```math
\begin{aligned}
&G((h_1,2h_2,3h_3),(a,2b,3c),(5q+11f)/16),
\\ &G((h_1-h_2,3h_2,3h_3),(a-b,3b,3c),(31q+33f)/64).
\end{aligned}
```

The first is the Gram matrix of the multiplicity indicators and $`D_A`$ under a uniform label. The identity for $`\sum g Z_A^2`$ gives the second moment. The second is the Gram matrix on uniform point-pairs of the indicators of three, two and one extensions and the score $`u_{xy}`$. Expand the square to get the last entry. A pair with two extensions is in a unique doubled triple, one with a single extension in a unique tripled triple. Summing the pair scores within one triple gives $`3D_A`$. This proves the entries and $`0\le a-b\le h_1-h_2`$.

## Exterior failures and subdivisions

Compute $`\mathbf E R=t(W/N)s`$ and $`\mathbf E R^2=\mathbf E R+t(t-1)L_0(D,D)`$ using the unconditional product. A product of $`R`$ with a hub $`D`$ has mean $`tL_0(D,D)`$. For a product with $`U_j`$, including $`C_j`$, each choice of exterior indices gives $`j`$ terms with intersection three and $`t-j`$ with intersection zero. Use `d_product` at those intersections. With $`J`$ the failure indicator we have

```math
 R^2\ge R,\qquad R+\sum_{j\ge2}C_j\ge J\ge R-\binom R2 .
```

The right side is at most one for every integer and vanishes at zero. Use also $`R\le tJ`$, $`R\le C_1\le3R`$ on failure, multiplied by each of $`I,D,E,U`$ at the available sizes. When $`t=1`$ we have $`R=J`$.

We retain the [local inequalities](../order-39/frames.md#local-inequalities) with 33 in place of 39. In particular take means and products, at each possible intersection, of the nonnegative fields

* $`1-B,B,U-B`$ for sizes six and nine,
* $`1-B,B-D,U-B-E+D,E-D,3D-E`$ on triples,
* $`U-M,U+M`$ when available, replacing the latter on triples by $`U+M-2E`$.

Here $`U-B-E+D`$ counts all additional witnesses when $`E>0`$ and subtracts the first witness if present when $`E=0`$. Use the three indicators of $`E=1,2,3`$ from the earlier proof. Each pass mass lies between zero and $`(W/N)h_i`$. Two distinct hub triples sharing a pair have at most three labels in total. Thus

```math
 L_2(E-D,E-D)=0,\qquad 2L_2(E,D)\le3L_2(D,D).
```

Sum the squares of the hub pair loads. Each square is at most three times its load, giving $`L_3(E,E)+(h-3)L_2(E,E)\le3\mathbf E E`$ with pass weight. The integer bounds on $`U,U-E`$ and the two complementary immediate counts at $`h=6`$ are as in the earlier local inequalities.

We have $`P_{30}=1-m/N`$. For six points, split the hub uniformly into complementary triples. The partition wins exactly when the frame passes and the common $`B`$ of these triples vanishes, so $`p=P_6-\mathbf E B`$. For a passing hub split into $`q'=h/3`$ triples, let $`Z`$ be the sum of $`B`$ over nonempty unions of at most half the parts, with half weight for exactly half. For $`3\le q'\le7`$ all these arguments are available. Unless the subdivision wins we have $`Z\ge1`$.

For each nonnegative field $`G(A)`$ listed above, prescribe the multiset of intersection sizes of the parts with $`A`$. Sample a uniform subdivision and then $`A`$ uniformly with this pattern. The resulting partition of 33 points is uniform, so

```math
 \mathbf E[(Z-1)G]\ge -c p
```

on pass, where $`c`$ bounds $`G`$ on a win. In the displayed field orders, with the two marked fields appended, use $`(1,1,32,2,2,66,66)`$ for triples and $`(1,1,32,66,66)`$ otherwise. If every intersection is zero or three, $`A`$ is itself a union. All these fields except $`1-B`$ vanish there on a win. Use zero for those caps. The remaining products use the intersection obtained by adding the prescribed sizes over the union.

## Moving a triple into the exterior

Use [split.py](split.py) with the [split identities](../order-39/frames.md#splitting-off-a-triple). Moving a uniform triple from the hub to the exterior gives a uniform child frame. The child passes when its parent passes and the new triple has $`B=0`$. Use the parent pass, child pass and their difference, the loss event. The lifts, the eight atoms of the three binary fields, the subtraction of the matrices on child pass from the lifted matrices, and the nonnegative fields on each event are as in that argument.

For clarity, let $`X,Y`$ mark witnesses omitting and including the new triple respectively, and let $`V,J'`$ be their counts at a remaining triple. Thus the child has $`U'=V+J'`$ and $`B'=X\lor Y`$. On child pass $`V,J'`$ separately obey the integer inequalities for $`U`$ with positive indicators $`X,Y`$. For example

```math
 V^2\le33V,\qquad V(V-1)\le33(V-X),\qquad V^2\ge3V-2X .
```

Use $`YE\le3YD`$. On the event $`XY=1`$ the two counts together are at most 33, so

```math
 XJ'+YV\le33(X+Y-B'),\qquad
 VJ'\le33XJ',\qquad VJ'\le33YV.
```

For a child on $`n`$ points multiply $`36-n-U'\ge0`$ by $`V-X-E+D`$ and $`J'-Y`$. In a six-point child, complementation interchanges $`X,Y`$ and $`V,J'`$. Use these equalities in mixed products as well. The [nine-point bands and joint subdivisions](bands.md) supply the remaining constraints.

## Reading the certificate

[verify_33.py](verify_33.py) regenerates the catalogue and calls [receipt.py](receipt.py) to expand [the certificate](bounds.json.gz). For each equation take the signed multiple indicated, for each nonnegative quantity a nonnegative multiple. For every symmetric matrix $`A`$ in the proof and each row $`v`$ supplied for it, add $`vAv^\mathsf{T}`$. The multipliers and rows are stored in units of $`10^{-15}`$. All arithmetic in this check is rational. The matrix tags, numbers of constraints, row lengths, symmetry and signs are checked, including exhaustion of the lists.

The resulting sum $`Q`$ is nonnegative. Some small coefficients of unknowns remain after collecting. Charge 33 times the sum of their absolute values to the constant term. Here is why that suffices.

* The degree moments and masses are in $`[0,1]`$. Each moment on a passing frame uses at most two fields per term. A field has absolute value at most one or is bounded in absolute value by $`U`$ at its argument. This includes the marked fields, restricted immediate counts and the separate witness counts on child pass. For split products the same bound uses the corresponding passing hub, parent or child. An indicator of an event only restricts the average.
* For every argument size used, the unconditional mean of $`U`$ is at most one by the binomial sum above, checked directly. On pass, $`U^2\le33U`$. Thus the absolute first and second moments needed are bounded by one and 33 respectively. Cauchy–Schwarz gives the same bound 33 on products. The auxiliary three-triple averages in [the nine-point calculation](bands.md) multiply a single field by indicators.

After this allowance and evaluating the unconditional terms, we have

```math
 0\le Q\le\mathbb E_\tau v_\tau+c\delta+r\rho+w p .
```

Here $`\tau`$ is the type of a uniform pair of distinct colours and $`v_\tau`$ includes the constant term. Use $`\delta=1-s`$ and $`\rho=\Pr(\tau_1=2)`$, so $`h_2=3\delta-2\rho`$. Put $`\alpha=0.045`$ and let $`k`$ denote the number of parts of $`\tau`$ equal to two. For either charge function $`b(k)`$ in the table, compute

```math
 A=528\left(1-\tfrac23(c+1+3\alpha)_+
 -\max_\tau\{v_\tau+(r-2\alpha)[\tau_1=2]-b(k)\}\right).
```

Since $`0\le\delta\le2/3`$, rearranging the upper bound gives

```math
 m-\alpha n_2+528w p+\sum_{\text{colour pairs}}b(k)\ge A.
```

The coefficient $`528w`$ is at most 137281. The residual allowance is less than $`144268/10^9`$ before multiplication by 528. The values below are lower bounds, rounded down.

| Charge per pair | Maximizing type | Lower bound for $`A`$ |
| --- | --- | ---: |
| $`0.0316[k=7]`$ | $`(2,2,2,2,2,2,2,3)`$ | 321.3326 |
| $`0.0165k`$ | $`(2,3,3,3,3,3)`$ | 365.5553 |

Rounding further down to two places gives the [two estimates used for counting](README.md). Only the supplied weights and these inequalities matter for the proof. No optimality of the numerical search is assumed.
