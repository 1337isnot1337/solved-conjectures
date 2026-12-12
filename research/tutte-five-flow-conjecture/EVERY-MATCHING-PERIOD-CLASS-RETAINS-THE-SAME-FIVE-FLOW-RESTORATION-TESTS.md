# Every matching-period class retains the same five-flow restoration tests

Let $`G`$ be a connected cubic graph of order $`n`$ and girth at least eleven, and fix **any** perfect matching $`M`$. Orient the edges and use $`\mathbb F_5`$ currents. Put $`k=\lfloor n/100\rfloor`$. There are $`k`$ independent linear combinations of the matching currents such that all $`5^k`$ resulting affine classes have the following two properties.

1. Prescribe any currents, including zeros, on at most $`k`$ physical edges and require nonzero currents on all other edges. If $`N>0`$ circulations realize this specification, then **every** class contains between $`N/(2\cdot5^k)`$ and $`3N/(2\cdot5^k)`$ of them. In particular the ordinary nowhere-zero problem has the same answer in every class and on the original graph.
2. On every set of at most $`\lfloor n/12\rfloor`$ edges each class has exactly the same set of projected currents as the entire cycle space, allowing zeros elsewhere. This retains the actual cut relations on those edges.

Choose the combinations uniformly and independently from the span of the matching coordinate functionals. The probability that they meet both requirements exceeds one half. For $`n\ge200`$ they can be chosen so that the matroid represented by the coordinate functionals of the **direction space** of each class is nonbinary, even on selected matching coordinates. For arbitrarily large orders the same construction admits projective-geometry dual minors of rank growing as $`\log_5(n/\log n)+O(1)`$. These are minors of the constrained linear representation. The original graphic cycle space has cographic coordinate matroid.

## Counts before choosing the matching periods

Write $`m=3n/2`$ and $`d=n/2+1`$ for the physical edge count and cycle rank. For an attained specification on $`j`$ edges, the assignments with those pins have affine dimension $`d'\ge d-j`$. Choose $`d'`$ unpinned edge coordinates parametrizing this space; these coordinates must be nonzero in a realization. On their four-element grids, the product of the other $`m-j-d'`$ unpinned edge forms is nonzero somewhere. The [grid nonvanishing bound](INDEPENDENT-BISECTION-SIGNS-AT-A-PRIVATE-ZERO.md#counting-all-lifts-of-an-attained-boundary) gives
```math
                    N\ge4^{(4d'-(m-j))/3}\ge 4^{(n+8)/6-j}.
```
The affine calculation applies to disconnected unpinned supports as well.

Deleting $`M`$ gives a two-factor with $`t\le n/g`$ circuits, where $`g`$ is the girth. Fix the matching currents in a particular specification. The edge values on each circuit are determined up to its one additive circuit shift. A pin on this circuit fixes the shift. Otherwise every circuit edge must be nonzero. Some two consecutive forbidden shifts are distinct if a matching current there is nonzero, by conservation at their shared vertex. This leaves at most three choices. A circuit on which every matching spoke vanishes has at most four choices. All zero matching edges are pins; counting their ends shows that at most $`2j/g`$ circuits can have all spokes zero. Thus the number of witnesses of the specification giving any single matching word is at most
```math
                        W=3^{n/g}(4/3)^{2j/g}.
```
Every attained matching word is nonzero as a vector since $`j<|M|`$. The span $`V`$ of the matching coordinate functionals has dimension $`D=d-t`$, since the kernel of restriction to $`M`$ consists of the $`t`$ independent circuit shifts.

## One quotient balances all nonlinear specifications

For a fixed specification weight each attained matching word by its number of realizations. Its total weight is $`N`$ and each individual weight is at most $`W`$. For a target $`z\in\mathbb F_5^k`$ let $`X_z`$ be the total weight sent there by the random linear map on matching words. It has expectation $`N/5^k`$. Two nonproportional words have independent images. Distinct proportional words cannot both hit the same nonzero target. At target zero all words on the same projective line coincide as events, but any such line has total weight at most $`4W`$. It follows by summing variances that
```math
        \mathop{\mathrm{Var}}(X_z)\le \frac{WN}{5^k}
        \begin{cases}4,&z=0,\\1,&z\ne0.\end{cases}
```
Chebyshev's inequality and summation over targets give probability at most $`4(5^k+3)5^kW/N`$ of a relative error greater than or equal to one half anywhere for this specification. This uses the same random map for every specification.

For $`n<100`$ the zero-dimensional quotient suffices. For $`n\ge100`$ there are at most $`5^k\exp(mH(1/150))`$ specifications with at most $`k`$ pins, since $`k/m\le1/150`$; here $`H(x)=-x\log x-(1-x)\log(1-x)`$. Combining the preceding bounds, the probability of failure of the first requirement is at most $`(101/100)(124/125)^n`$. Indeed $`4(1+3/5^k)4^{-8/6}\le101/100`$, and the exponential base is at most
```math
 5^{3/100}3^{1/11}(4/3)^{1/550}4^{-47/300}
          150^{1/100}(150/149)^{149/100}<124/125 .
```

## All small physical projections survive

For a chosen physical edge set $`S`$ let $`U_S`$ be the span of its coordinate functionals on the original cycle space. Every fixed nonzero combination of the $`k`$ random rows is uniform in $`V`$, so the probability that it belongs to $`U_S`$ is at most $`5^{|S|-D}`$. In particular $`S=\varnothing`$ checks independence of all the rows. If no such combination occurs, the rows' span has zero intersection with $`U_S`$. Restriction to their joint kernel preserves the rank of the original coordinate projection on $`S`$. Its image is a subspace of the old image of the same dimension, so it equals it. Translating to any affine class has the same effect on its projected image.

Sum over the at most $`5^k-1`$ nonzero combinations and all sets of at most $`n/12`$ coordinates. Using $`D\ge n(1/2-1/11)+1`$, the resulting failure probability is at most $`(5/6)^n/5`$, since
```math
  5^{1/100+1/12-1/2+1/11}
      18^{1/12}(18/17)^{17/12}<5/6 .
```
The two failure bounds sum to less than $`0.46`$ at $`n=100`$ and decrease thereafter. The [exact verifier](verify_matching_period_partition.py) raises all fractional powers to common denominators, computes the variances over every two-by-two five-field map in a weighted example, and checks the two counting estimates on every attained cube specification with at most two pins.

## Large projective minors behind unchanged local tests

Choose $`D`$ matching coordinates forming a basis of $`V`$. On those physical wires the projected full cycle space is all of $`\mathbb F_5^D`$. Write the $`k`$ random rows in this basis as a matrix $`P`$. Its columns are independent uniform vectors in $`\mathbb F_5^k`$. On the selected wires the direction space of the new classes projects to $`\ker P`$. Consequently the dual of its coordinate matroid on these wires is the column matroid of $`P`$, by the usual orthogonal representations of dual matroids.

For $`2\le r\le k`$ contract the first $`k-r`$ columns when they are independent. The probability they are dependent is at most $`5^{-r}/4`$ by summing the successive rank-loss probabilities. The remaining $`D-k+r`$ columns in the quotient are independent uniform vectors in $`\mathbb F_5^r`$. Deleting zero columns and retaining one representative of each direction gives the full projective geometry whenever no direction is missed. The total failure probability for this extra demand is at most
```math
   5^{-r}/4 +\frac{5^r-1}{4}\,(1-4/5^r)^{D-k+r}.
```
For $`n\ge200`$ and $`r=2`$ this is less than $`0.011`$, since $`D-k+2\ge79`$. Thus the same choice of periods gives all the previous conclusions and a six-point projective line minor in the dual representation. This line contains the nonbinary minor $`U_{2,4}`$; binary representability is closed under taking minors and duals. For sufficiently large $`n`$ take $`r=\lfloor\log_5(n/(2\log n))\rfloor`$. Then $`D-k>0.39n`$ and the missing-direction term tends to zero, as does the dependence term. This proves the growing rank assertion.

In fact the direction matroid itself contains every fixed simple cosimple five-representable matroid $`N`$ as a minor for sufficiently large orders. Its dual $`N^*`$ is simple and is represented by distinct projective points, so it is a restriction of the displayed projective geometry once its rank is at most $`r`$. Dualize this minor. In particular projective geometries also occur as minors in the direction matroid itself, with rank tending to infinity.

## Realizing the checks as surface periods

Fix an orientable cellular embedding of $`G`$. Suppose $`n\ge500`$ and the matching restrictions of its face boundaries span a space of dimension $`b\le n/500`$. This holds whenever the embedding has at most $`1+n/500`$ faces. All the preceding conclusions can be obtained with the checks annihilating the face boundaries. They then give a surjective map from surface homology to $`\mathbb F_5^k`$. Equivalently they record the deck displacements in a connected abelian cover of the surface.

Choose the rows uniformly from the annihilator of that projected boundary space, of dimension $`D-b`$. Combine matching words that agree modulo the projected boundaries. Each resulting trace has total weight at most $`W'=5^bW`$. Some traces can now be zero even though their physical matching word is nonzero. If their combined weight is $`N_0\le W'`$, the target mean becomes $`(N-N_0)/5^k+N_0\mathbf1[z=0]`$. Its displacement from $`N/5^k`$ is at most $`W'`$. Under $`W'\le N/(4\cdot5^k)`$, a failure of the half-error bound requires random fluctuation at least $`N/(4\cdot5^k)`$. The earlier variance proof on the nonzero trace classes bounds the sum of failure probabilities by $`16(5^k+3)5^kW'/N`$ per specification. In particular the uniform bound below, which is less than one even after summing over all specifications, also implies the required inequality on $`W'`$ from the same bounds on $`W/N`$.

The two error estimates for mass and physical rank are now at most
```math
       4\cdot5^{n/500}(101/100)(124/125)^n,\qquad
       5^{n/500}(5/6)^n/5 .
```
They sum to less than $`0.37`$ at $`n=500`$ and decrease thereafter. In the matching basis matrix $`P`$ choose $`D-b`$ column positions giving free coordinates on its row distribution. These columns are still independent uniform vectors. Using only them in the minor proof replaces $`D`$ by $`D-b`$ and preserves the conclusion. Every cyclically four-edge-connected cubic graph admits an orientable cellular embedding with at most two faces. Thus the surface-period version applies at the cyclic connectivity of a hypothetical minimum, on any prescribed perfect matching. [Payan and Xuong, *Upper embeddability and connectivity of graphs*](https://doi.org/10.1016/0012-365X(79)90070-0).

## Consequence for a smallest counterexample

Every bridgeless cubic graph has a perfect matching. In a minimum counterexample the unrestricted full row is absent and each physical edge has a witness with that edge as its only zero. At $`n\ge100`$ the first requirement leaves all these private witnesses available separately in **every** affine class. Hence each class is covered irredundantly by all the original coordinate-zero hyperplanes: every proper subset of the physical edge tests admits a simultaneous nonzero assignment there. At $`n\ge500`$ the same statement preserves every attained boundary word at a private edge, by pinning that edge and its four spokes. On cuts with at most $`\lfloor n/12\rfloor`$ edges, all exact linear traces are also identical in every class. A quotient using the specified matching can therefore preserve all these local tests while its conditioned representation acquires minors impossible in a cographic matroid. An unrestricted positive lower bound for the full-flow count, or a reduction exploiting information beyond these projections, is still needed.
