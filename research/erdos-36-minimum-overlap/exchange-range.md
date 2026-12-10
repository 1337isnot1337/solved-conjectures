# Second-order exchanges on maximizing plateaus

A balanced binary partition can defeat every fixed combination of exchanges within a given range at small amplitude, yet admit arbitrarily small improvements using the same distances. The 18-cell example below has four consecutive maximizing positive shifts and passes the endpoint test. A criterion for any finite board determines when a second-order correction works for a prescribed leading direction. Two further results give sharp limits on how far exchanges must reach in specific partitions. The universal finite-attainment question is open. Independent mathematical review is pending.

## A second-order condition for lowering the peak

Use unit cells on the board $`I=[0,2n]`$. Write $`a`$ for the red indicator and $`b=1-a`$ on the board, with both zero elsewhere. Let $`C(t)=\int a(x)b(x+t)\,dx`$ and $`m=\max C`$. Counts and overlaps here use cell units. Dividing by $`n`$ gives the usual normalization. A strict peak improvement by a balanced fractional profile excludes finite attainment for that partition by the continuous characterization. [Haugland](https://arxiv.org/pdf/1609.08000) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

At distance $`s`$ the exchange direction on the board is
```math
V_s(x)=\sum_{\substack{h\in\{-s,s\}\\x+h\in I}}\big(a(x+h)-a(x)\big),\qquad V_0=0 .
```
Extend each direction by zero. Its integral vanishes by pairing the two ends of every exchange. Each direction is nonnegative on blue and nonpositive on red. For a perturbation $`u`$, the overlap is exactly $`C+\mathcal L_u-Q(u)`$, where
```math
\mathcal L_u(t)=\int u(x)\big(b(x+t)-a(x-t)\big)\,dx,\qquad
Q_t(u)=\int u(x)u(x+t)\,dx .
```

Fix a finite set $`S`$ of allowed distances. The original cell edges, board ends and the jumps of all $`V_s`$ form a finite partition with endpoint set $`P`$. The overlap after any of these moves is affine between consecutive elements of $`P-P`$. Let $`K`$ be the elements of $`P-P`$ at which $`C=m`$ and set $`B_{k,s}=\mathcal L_{V_s}(k)`$. For integer distances one can take the original integer knots.

**Criterion.** Choose $`\alpha\ge0`$ with $`B\alpha\le0`$, put $`v=\sum_s\alpha_s V_s`$ and let $`Z=\{k\in K:(B\alpha)_k=0\}`$. Consider probability vectors $`\lambda`$ on $`K`$ satisfying $`B^\mathsf T\lambda\ge0`$. A correction $`w=\sum_s\beta_s V_s`$ with $`\beta_s\ge0`$ wherever $`\alpha_s=0`$ and
```math
(B\beta)_k\lt Q_k(v)\qquad(k\in Z)
```
exists if and only if
```math
\sum_{k\in K}\lambda_k Q_k(v)>0
\quad\text{for every such }\lambda .
```
In that case $`a+\epsilon v+\epsilon^2 w`$ strictly lowers the peak for every sufficiently small positive $`\epsilon`$.

**Proof.** For each admissible probability vector, $`0\le\lambda^\mathsf T B\alpha\le0`$. Hence its support lies in $`Z`$ and its weighted slope vanishes in every column with positive $`\alpha_s`$. These are exactly the possible separating vectors for the strict system on $`Z`$. In detail, a correction exists precisely when $`Q_Z(v)`$ belongs to the sum of the cone of vectors $`B_Z\beta`$ and the strictly positive orthant. If a point lies outside this open convex cone, separation gives a nonzero vector nonnegative on the cone and nonpositive on the point. Its entries are nonnegative, its column sums against $`B_Z`$ vanish on the free coordinates and are nonnegative on the other coordinates. Normalizing and extending by zero gives the stated probability vector. Conversely such a vector with nonpositive pairing rules out every strict correction. If $`Z`$ is empty the correction constraints are vacuous.

The combined coefficients $`\epsilon\alpha_s+\epsilon^2\beta_s`$ are nonnegative for small positive $`\epsilon`$. They preserve the mass and the box constraints by the signs of $`V_s`$ and boundedness. At each knot in $`Z`$ the leading change is $`\epsilon^2((B\beta)_k-Q_k(v))`$. The other maximizing knots improve to first order. Inactive knots have positive initial slack. Finiteness and affine interpolation give the assertion for all real shifts.

For a leading direction made of integer exchanges, the test using all integer distances up to the board length also decides the existence of a strict second-order correction allowing **all real** distances. At each integer lag the slope for a distance between successive integers is the corresponding linear interpolation of the two integer slopes. Replace every positive noninteger correction by these two nonnegative weights, retaining the signed corrections on the leading support. This preserves the correction at every native knot. Conversely the resulting integer correction works on the whole board by the criterion. Distances beyond the board give zero. [Integer projection proof](exchange-distances.md#all-real-distances-in-the-first-order-test)

## An 18-cell partition that needs a changing ratio of weights at short range

Take `001001111101011000`. The peak is four on a half-size of nine. The complete set of maximizing integer lags is
```math
K=\{-5,-4,-2,-1,1,2,3,4,8,10\}.
```
All nine cells of each color are endpoints of maximizing pairs, so the endpoint sum is $`4/9+4/9=8/9`$. Take $`v=V_2`$. Its slope is strictly negative on $`K`$ except at 1 and 3, where it is zero. The decisive entries are

| Lag | Slope for distance 2 | Slope for distance 1 | Autocorrelation of the distance-2 direction |
|---:|---:|---:|---:|
| 1 | 0 | −8 | −1 |
| 3 | 0 | 1 | 2 |

At lag 3 the slopes for distances 0, 1 and 2 are $`0,1,0`$. Linear interpolation makes the slope strictly positive at every distance strictly between 0 and 2. Thus every fixed nonnegative mixture with positive mass in that open interval raises the peak at first order. A nontrivial mixture supported on 0 and 2 raises the count at lag 1 at second order. This treats the entire real interval of allowed distances.

For $`a+\epsilon V_2+\gamma\epsilon^2V_1`$, the coefficients of $`\epsilon^2`$ at lags 1 and 3 are $`1-8\gamma`$ and $`\gamma-2`$. Every $`1/8\lt\gamma\lt2`$ therefore works at all sufficiently small positive amplitudes. For $`\gamma=1`$ and $`\epsilon=1/8`$ the normalized peak drops from $`4/9`$ to $`5407/12288`$, uniquely at lag 3. [All 35 signed counts and the active slopes](check_exchange_range.py)

## A sharp exchange range for a family of plateaus

Take the centered word $`0^r1^{2r}0^r`$ for any positive integer $`r`$, with real distances in cell units. Write $`d(t)=\int a(x)\mathbf1_I(x+t)\,dx`$ and $`A(t)=\int a(x)a(x+t)\,dx`$. Its positive maximizing interval is $`[r,2r]`$, with a reflected negative interval, both at height $`r`$. The infimum range for a strict first-order improvement is $`r/2`$. For an improvement at any feasible amplitude it is $`r/3`$. In both statements the endpoint itself is blocked. A single distance arbitrarily close above the respective threshold suffices.

To see this, restrict exchanges to distances at most $`R\le r`$. The translated red support stays on the board. If $`\eta`$ is a nonnegative finite measure of exchange weights and $`M`$ its total mass, the new red density is $`a*D`$, where
```math
D=(1-2M)\delta_0+\int(\delta_s+\delta_{-s})\,d\eta(s).
```
Its overlap is $`d*D-A*D*D`$ by symmetry and bilinearity. The signed kernel $`D`$ is symmetric of mass one even at amplitudes for which its central coefficient is negative. On the positive half-line $`d`$ is constant up to $`r`$, then has slope $`-1`$ up to $`3r`$. There $`A(t)=\max(2r-t,0)`$. If $`R\le r/3`$, choose $`t\in[r+R,2r-2R]`$. Both terms being averaged are affine throughout their respective windows, so the count at $`t`$ stays exactly $`r`$. For the linear variation both windows have radius $`R`$, and $`t=3r/2`$ is protected whenever $`R\le r/2`$.

For sufficiency take one distance $`r/3\lt s\lt r/2`$ and mass $`0<p\lt1/2`$. At every $`t\in[r,2r]`$, $`d`$ is concave on the radius-$`s`$ window and $`A`$ is convex on the radius-$`2s`$ window. Averaging with the positive kernels $`D`$ and $`D*D`$ therefore weakly decreases the overlap. The decrease is strict if $`t-r\lt s`$ or $`2r-t\lt2s`$, since the relevant window then contains the corner in its interior and the kernel gives positive weight to both ends. These two conditions cover the plateau because $`3s>r`$. Reflection handles the negative plateau. There are finitely many other knots for this fixed distance, all with initial slack, so sufficiently small $`p`$ gives a global improvement. For first-order sufficiency use $`r/2\lt s\lt r`$. The slope is $`\Delta_s^2 d-2\Delta_s^2 A`$, with $`\Delta_s^2 h(t)=h(t-s)+h(t+s)-2h(t)`$. The same two corners act at radius $`s`$ and their neighborhoods cover the plateau since $`2s>r`$. Allowing a larger cap always includes the smaller successful distances.

## How far an exchange must reach on the 40-cell example

The [40-cell word](exchange-distances.md#a-sharp-distinction-between-small-and-finite-moves) has peak $`8/20=2/5`$ after normalization. Two separate obstructions apply to all nonnegative mixtures in a prescribed distance range, irrespective of the number of distances.

**Arbitrary feasible amplitudes through distance two.** Use weights $`\lambda_{-2}=1,\lambda_5=16`$ on two maximizing lags. Define
```math
H(s,t)=\sum_k\lambda_k\left(B_{k,s}+B_{k,t}
-\int \big[V_s(x)V_t(x+k)+V_t(x)V_s(x+k)\big]\,dx\right).
```
Every feasible exchange measure on $`(0,2]`$ has total weight at most one. At the boundary between the final three red cells and six blue cells, approach from the red side. Each fixed positive allowed distance eventually sees a blue neighbor on the right and a red neighbor on the left. The loss of red mass at each point is at most one. Taking the limit through points where the box constraint holds and applying Fatou's lemma gives the bound. Add any missing mass at the null distance to obtain a probability measure $`\eta`$. Its double integral of $`H`$ equals twice the $`\lambda`$-weighted change of the two counts.

On $`[0,2]^2`$, $`H`$ is continuous and piecewise affine on the arrangement of lines where $`s,t,s+t`$ or $`s-t`$ is an integer. Indeed, expand the two directed summands in each exchange. In a product integral the moving endpoints are integers shifted by one fixed sign of $`s`$ or of $`t`$. Between changes of order, the intersection lengths are affine. Each vertex has half-integer coordinates. At $`s,t=0,1/2,1,3/2,2`$, the lower triangle of $`2H`$ in row order is
```text
 0
 0   0
 0  16  32
 0   0  48  64
 0  32  64  32   0
```
Symmetry and interpolation give $`H\ge0`$ on the square. Hence at least one of the two counts stays at or above eight. At the larger cap $`13/6`$, the exchange $`(V_{7/6}+V_{3/2}+6V_{13/6})/19`$ lowers the normalized peak to $`2164/5415`$, uniquely at shift $`16/3`$. The exact finite-amplitude threshold within these bounds is open. [Rational certificate](check_exchange_range.py)

**Sharp first-order range.** With a cap $`R`$, strict first-order descent on this word is possible exactly when $`R>5+\xi`$, where $`0.42154\lt\xi\lt0.42155`$ and
```math
7858\xi^3+626177\xi^2-931016\xi+280604=0 .
```

For a general finite word and a cap $`R`$, form a lag and distance mesh from all integers and all their translates by the fractional part of $`R`$ and its negative. Retain distance nodes in $`[0,R]`$ and lag nodes where the original overlap is maximal. At a fixed sampled lag $`t`$, the response as a function of $`s`$ has breaks only at integers or at integers shifted by $`\pm t`$. This follows by splitting the two directed terms and ordering their integration endpoints, as for $`H`$. The same argument gives breaks at integers or integers shifted by $`\pm s`$ for a fixed distance. Thus projecting any weights linearly onto adjacent distance nodes preserves their responses at all sampled lags. Conversely a mixture on the distance mesh has its worst active slope at a sampled lag, by affinity between nodes. This proves exact equivalence of strict descent with the finite matrix test. The same proof works for a finite union of closed distance intervals by including the phases and negative phases of every endpoint and projecting within each component.

For $`R=5+x`$ with $`0\lt x\lt1/2`$, all nodes have the form $`i+jx`$, $`j\in\{-1,0,1\}`$. Each matrix entry is affine in $`x`$ because the endpoints of each directed integration term have slopes in $`\{-1,0,1\}`$ and integer intercepts. Their order can first change at a half-integer. Write $`M(x)`$ for the matrix with the null column omitted and $`f(x)`$ for the cubic displayed above.

The [exact checker](check_exchange_range.py) constructs two degree-three polynomial vectors $`p,q`$ on eight distance nodes and eight active lag nodes respectively. They are padded by zeros on the other nodes. Throughout the closed rational isolating interval it proves
```math
p,q\ge0,\qquad M(x)p\le 4xf(x)\mathbf1,\qquad q^\mathsf T M(x)\ge4xf(x)\mathbf1^\mathsf T .
```
To reproduce the certificate, solve the eight support equations and their transposes at four equally spaced rational points, then interpolate the vectors cubically. Both sets of slacks have degree at most four. The checker converts the slack polynomials to the degree-four Bernstein basis on the interval and checks every coefficient is nonnegative, with strict positivity for the supported weights. Thus $`p`$ gives strict descent when $`f(x)\lt0`$, and $`q`$ obstructs every distance when $`f(x)\ge0`$, including at the root. The null column always has response zero. The cubic is strictly decreasing on the isolating interval, has opposite signs at its endpoints and has no root modulo seven, with leading coefficient nonzero modulo seven. This proves irrationality and isolates the threshold. Monotonicity of the available moves in $`R`$ extends the conclusion to every cap.

The [uniform approximation theorem](exchange-grid.md) controls all finite-amplitude combinations on every board. It bounds the loss from rounding the distances to a common grid and gives a finite rational witness for every strict improvement.

## Scope and checks

These results concern which exchange perturbations can strictly lower a given finite profile. The known upper bound for the limiting constant is already below the ratios of the exhibited partitions. The examples establish limitations and sufficient conditions for this approach. Whether every finite partition with at least three consecutive maximizing shifts admits an improving exchange, and whether the unrestricted infimum is ever attained by a finite partition, remain open. [Haugland's upper bound](https://arxiv.org/abs/1609.08000) · [Earlier extremizer conditions](extremal-profiles.md) · [Research review](https://github.com/1337isnot1337/solved-conjectures/pull/1308)

```sh
python3 -I -O -B check_exchange_range.py
```

The standard-library replay checks both individual examples and three centered-word parameter choices using signed overlaps on the whole real shift domain by interpolation. The second-order criterion and the centered-family thresholds have written proofs above.
