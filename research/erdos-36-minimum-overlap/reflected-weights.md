# How much must paired distances differ in Erdős #36?

**Partial result. [Internally checked](https://github.com/1337isnot1337/solved-conjectures/issues/1278#issuecomment-8094751251) at e8cdc6a01. The new sixth-cell witness comes from that check.** A cyclic exchange at distance $`s`$ pairs the ordinary exchanges at $`s`$ and $`L-s`$ with equal weights on a board of length $`L`$. On the following word every positive mixture of cyclic exchanges changing the profile raises at least one maximum at first order. This remains true with arbitrary real distances. Even allowing both weights to differ by a small amount, there is a positive lower bound on the total change required to improve the peak.

```text
0000011010010111111011101110111000010000
```

Yet **four cyclic columns suffice at finite amplitude**. With $`U_s=V_s+V_{40-s}`$ add
```math
 (2U_1+U_2+U_4+U_8)/11 .
```
The peak falls from 8 to $`964/121`$, attained at $`-4,8,9,10`$. Every original cell belongs to a maximizing pair.

Here is the exact transition. Impose a common lower bound $`q\in[0,1]`$ on the smaller weight divided by the larger in each reflected pair. Equivalently allow finite nonnegative mixtures of
```math
 W_s(q)=V_s+q V_{L-s},\qquad 0\le s\le L .
 \tag{1}
```
For measures the condition is that the weight measure dominates $`q`$ times its reflection. For $`q\lt1`$ subtract that multiple of the reflection and divide by $`1-q^2`$ to get the mixing measure. At one take half the symmetric measure. In particular the families are nested.

There is a critical number $`0.898945254448\lt\alpha\lt0.898945254449`$ specified below. The same thresholds hold for integer and real distances.

| Goal on this word | Exactly when |
|---|---|
| Strictly negative slopes at every real maximum | $`q\lt\alpha`$ |
| Strict peak improvement with arbitrarily small integral change from the starting word | $`q\le\alpha`$ |
| Some strict peak improvement | All $`q\in[0,1]`$ |

Let $`M(q)`$ be the infimum of the integral of the **absolute** change in red height among improvements, in the original cell units. It measures change from this orientation of the word, without identifying the word with its complement. Both one-sided limits below exist. In particular allowing real distances strictly improves the leading cost.
```math
 \begin{aligned}
 23.813&\lt\lim_{q\downarrow\alpha}
        \frac{M_{\mathrm{integer}}(q)}{q-\alpha}\lt23.814,
 \\ 0&\lt\lim_{q\downarrow\alpha}
        \frac{M_{\mathrm{real}}(q)}{q-\alpha}\lt23.128 .
 \end{aligned}
 \tag{2}
```
The proof gives a variational formula for the real limit. The improved upper bound uses sixth-cell distances. Their optimality is open.

The [earlier range example](real-exchange-cutoff.md) is this very word. The range question restricts which distances can be used. Here all distances are available. The [earlier small-mass obstruction](local-exchange-mass.md) gave a necessary quadratic inequality at a range cutoff. We give a converse under a rank and strictness condition and track the cost when the columns vary. The starting ratio $`8/20`$ already exceeds published upper bounds. This is an obstruction to a proposed route to general exchange descent. Finite attainment and the exact minimum overlap remain open.

## Notation and projection

Let $`a,b`$ be the red and blue indicators, with one for red, on $`L=2n`$ unit cells indexed from zero, both of mass $`n`$. Extend both by zero. Write
```math
 \begin{aligned}
 [u,v]_k&=\int u(x)v(x+k)\,dx,\qquad C(k)=[a,b]_k,\qquad m=\max C,
 \\ B_v(k)&=[v,b]_k-[a,v]_k,\qquad A_v(k)=[v,v]_k,
 \\ V_s(x)&=\sum_{y=x\pm s,\ y\in[0,L)}(a(y)-a(x))
       \qquad(x\text{ on board}).
 \end{aligned}
```
In the last sum take both on-board neighbors. Each column is zero off board, balanced, nonpositive on red and nonnegative on blue. The exact overlap change is $`B_v-A_v`$. Feasibility requires $`0\le a+v\le1`$. Strict improvement at every shift excludes attainment of the limiting ratio by the continuous formulation. [Erdős, problem 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [White, (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

Integer contacts are $`K=\{k\in\mathbb Z:C(k)=m\}`$. The real maximizing set consists of those contacts and the intervals joining consecutive ones, by linear interpolation. At an integer contact, $`B_v`$ depends only on the mean in each cell. The means of $`V_s`$ interpolate the adjacent integer columns affinely in $`s`$ by splitting each cell at the translated cuts. This holds for (1) too. Project a measure to integers by distributing each weight between neighboring knots with those interpolation weights. This preserves all integer slopes and the integral norm of the change because all columns point inward. See the [projection identity](exchange-distances.md#all-real-distances-in-the-first-order-test).

## Critical columns and contact weights

Use $`L=40`$ from now on except in the general argument below. The [checker](check_reflected_weights.py) reuses the original count and coverage calculation. Here
```math
 \begin{aligned}
 K&=(\{-16\}\cup[-14,-11]\cup[-6,-1]\cup[1,4]\cup[6,14]\cup[16,18])\cap\mathbb Z,
 \\ I&=(-6,-5,-4,-3,-2,-1,7,8,9,10),
 \\ J&=(1,2,3,4,5,6,30,31,32,33).
 \end{aligned}
```
The ten by ten matrix $`D(z)=(B_{W_j(z)}(k))_{k\in I,j\in J}`$ has determinant
```math
 \begin{aligned}
 &-6017206024z^6+28725168075z^5+52257704237z^4
 \\ &\quad-69224140825z^3+2008295339z^2+974437502z-24923413 .
 \end{aligned}
 \tag{3}
```
Define $`\alpha`$ to be its unique root in the stated interval. At that root the rank is nine. The right and left null vectors $`x,p`$, each normalized to sum one, are strictly positive. Put
```math
 \begin{aligned}
 W_s&=W_s(\alpha),\qquad T_s=V_{40-s},\qquad
 u_0=\sum_{j\in J}x_j W_j,\qquad H=\|u_0\|_1,
 \\ \langle f\rangle&=\sum_{k\in I}p_k f(k),\qquad
 d(s)=\langle B_{W_s}\rangle,\qquad Q(u)=\langle A_u\rangle,
 \\ \beta&=\sum_{j\in J}x_j\langle B_{T_j}\rangle .
 \end{aligned}
 \tag{4}
```
The following facts use only finite arithmetic.

1. At $`q=\alpha`$, $`d(s)\ge0`$ throughout. The integer zeros other than 0 and 40 are $`J`$ and $`36,37,38,39`$. Indeed $`V_{40-j}=0`$ for $`0\le j\le4`$, so $`W_{40-j}=\alpha W_j`$ there. The other strict inequalities are checked at the knots.
2. $`B_{u_0}`$ is zero on $`I`$ and negative on $`K\setminus I`$. Also $`\beta>0`$, $`Q(u_0)>0`$ and
```math
 23.813\lt H\beta/Q(u_0)\lt23.814 .
 \tag{5}
```
3. Each member of $`I`$ touches a maximizing interval and $`B_{V_1}(-6)=-2`$. The norm of $`W_s`$ is positive at all integer distances from 1 through 39, hence throughout the intervening intervals.

In particular no strict first-order move exists at $`\alpha`$ or above. Conversely, at $`q=\alpha-\delta`$ modify the coefficients $`x`$ to $`x+\delta y`$. To first order in $`\delta`$ the vector of slopes on $`I`$ is
```math
 D(\alpha)y-\left(B_{\sum x_j T_j}(k)\right)_{k\in I}.
```
It can be made constant $`-\beta`$, since the image of $`D(\alpha)`$ is $`p^\perp`$. All ten coefficients remain positive and all other active knots retain slack in their slopes. Integer interpolation and nesting give the first line of the table.

## A general estimate for small changes

Here is the argument allowing all real distances, including concentration at zero. It also explains which hypotheses enter the converse. Work on any balanced binary word with a compact set of distance parameters containing zero. Assume the allowed columns are
```math
 W_s+\delta T_s,\qquad \delta\ge0\text{ small},
```
balanced and inward, uniformly bounded, with $`W_s,T_s`$ continuous in $`L^2`$ as functions of $`s`$. Assume $`\|W_s\|_1>0`$ off zero, and near zero $`W_s=V_s`$ and $`T_s=0`$. We take $`W_0=0`$. The varying columns have the same properties of sign and balance. Use a probability $`p`$ with support $`I\subseteq K`$, each member touching a maximizing interval. Require
```math
 d(s)=\langle B_{W_s}\rangle\ge0,\qquad
 \langle B_{V_1}\rangle=0,\qquad B_{V_1}(k_0)\lt0\quad(k_0\in I).
 \tag{6}
```
The bracket and $`Q`$ use this probability. Consider any sequence of improving moves
```math
 v=\int (W_s+\delta T_s)\,d\nu(s),\quad
 X=\|v\|_1\longrightarrow0,\qquad \delta/X\longrightarrow h\in[0,\infty).
```
All measures here are finite and nonnegative. After passing to a subsequence there is a finite measure $`\rho`$ for which
```math
 \begin{aligned}
 u&=\int W_s\,d\rho(s),\quad \|u\|_1=1,\quad
 B_u\le0\text{ on all real maxima},\quad
 \rho\{s:d(s)>0\}=0,
 \\ Q(u)&\ge h\int \langle B_{T_s}\rangle\,d\rho(s).
 \end{aligned}
 \tag{7}
```
We call measures satisfying the first line admissible for this estimate. In particular $`B_u=0`$ on $`I`$.

### Controlling concentrated changes

We detail the modifications of the [two-scale argument](local-exchange-mass.md#first-scale-in-the-proof-of-2). The norm $`X`$ is the integral of the individual column norms by the common inward signs. Discard any mass at zero. For fixed small $`s_0\le1/4`$ within the short-distance hypothesis, the mass at $`s>s_0`$ is $`O(X)`$ by compactness. The whole mass through $`s_0`$ is at most one. At any internal jump all the distances between $`\epsilon`$ and $`s_0`$ transfer one unit in the same direction on a common strip of width $`\epsilon`$. Use the box and let $`\epsilon`$ decrease to zero.

Choose for each $`k\in I`$ a sign $`e_k`$ pointing into a maximizing unit interval. For a short distance and $`0\le y\le1/4`$,
```math
 B_{V_s}(k+e_k y)=B_{V_1}(k)(s-y)_+ .
 \tag{8}
```
Indeed the two opposite strips at each jump cancel when the shifted cut lies beyond them. Up to that cut the response is affine, with value at the knot given by cell averaging. For a mixture $`w`$ through distance $`r/2`$, $`r\le1/8`$, the averages of $`A_w(k+e_k y)`$ over $`[0,r]`$ and $`[r,2r]`$ are both zero. Only jumps at separation $`k`$ interact. The common strip shape has zero integral, so its even autocorrelation supported on $`[-r,r]`$ integrates to zero on each half. These are [the short-distance identities](local-exchange-mass.md#cancellation-at-cell-boundaries).

Average the overlap change with weights $`p`$ and uniform $`y\in[0,r]`$, moving half the contribution of $`k_0`$ to the uniform average on $`[r,2r]`$. By (6) and (8) the short linear cost per unit weight is at least $`c\min(s^2/r,r)`$ with $`c>0`$. Indeed the difference of the two averages of $`(s-y)_+`$ is $`s^2/(2r)`$ through $`r`$ and then nondecreasing. The other columns cost at least $`-O(X(r+\delta))`$ in total, by (6), their uniform bound and Lipschitz continuity in lag of the slope against a fixed step word.

Split $`v=w+z`$ with $`w`$ through $`r/2`$ and let $`M=\nu((r/2,s_0])`$. Then $`\|z\|_\infty=O(M+X)`$. The averaged pure quadratic of $`w`$ vanishes. The remaining products cost at most $`O(X(M+X))`$ since the integral norms add. Improvement therefore implies
```math
 r^{-1}\int_{s\le r/2}s^2\,d\nu(s)+r M
 \le C X(r+\delta+M+X).
```
Choose $`r=C_0 X`$ with $`C_0`$ large enough to absorb the term in $`M`$. This gives
```math
 M=O(X),\quad \int_{s\le r/2}s^2\,d\nu(s)=O(X^3),\quad
 \|w\|_1=O(X^{3/2}),
 \tag{9}
```
the last by Cauchy–Schwarz and the short mass bound.

### Retaining the quadratic term

The measures for $`z`$ divided by $`X`$ have bounded mass. Take a weak limit $`\rho`$. Continuity on a compact parameter set gives $`z/X\to u`$ in $`L^2`$ by finite uniform approximation of the vector-valued map. Thus $`v/X\to u`$ in $`L^1`$. The slopes converge uniformly after division by $`X`$. As $`\int \lvert A_v\rvert\le X^2`$, integrating the improvement over subintervals gives $`B_u\le0`$ throughout all maximizing intervals by continuity.

At isolated contacts the pure autocorrelation of $`w`$ is nonpositive. Its sign is controlled by the sum of products of internal jumps at that separation. This sum is at most zero because the full jump correlation of red and blue is $`2m-C(k-1)-C(k+1)\ge2`$, internal pairs contribute the negative of that sum and at most two end terms contribute at most one each. All terms containing $`z`$ are $`O(X^2)`$. This gives the remaining slope signs. Since $`d\ge0`$ it also proves the support statement in (7).

Now average on $`[0,2\ell]`$ with $`\ell=X^{9/8}`$ using every original weight, without shifting any fraction. The short linear average is zero. On the rest the cost at the knots from $`W_s`$ is nonnegative. The averaging error there is $`O(X\ell)=o(X^2)`$. The remaining linear contribution divided by $`X^2`$ tends to $`h\int\langle B_{T_s}\rangle\,d\rho(s)`$ since $`T_s=0`$ near zero.

The part of $`w`$ through $`\ell`$ again has zero averaged pure quadratic. By (9) the rest of $`w`$ has supremum norm $`O(X^3/\ell^2)`$. Products within $`w`$ involving this rest are $`O(X^{9/2}/\ell^2)=o(X^2)`$. Mixed products with $`z`$ are $`O(X^{5/2})`$. Finally $`A_z/X^2`$ converges uniformly to $`A_u`$ by Cauchy–Schwarz, giving the inequality in (7).

The admissible measures, after discarding any atom at zero, have a common mass bound. Away from zero use the norm condition. At $`k_0`$ the slope is zero and cannot increase along the chosen interval. By (8) this bounds $`\int_{0\lt s\le s_0}\min(s,y)\,d\rho(s)`$ by a constant times $`y`$ using the Lipschitz bound on the other columns. Divide by $`y`$ and take the limit. Hence for a nonempty admissible class the maximum of $`Q(u)`$ exists by weak compactness, allowing and then discarding a zero atom.

### A sufficient condition

Suppose an admissible measure has strict slopes on all real maxima outside $`I`$ and positive atoms on columns whose slope vectors on $`I`$ span $`p^\perp`$. If the inequality in (7) is strict, take $`\delta=h t`$ and use the coefficients $`t\rho+t^2 y`$ with $`y`$ a signed correction on these atoms. On $`I`$ the coefficient of $`t^2`$ in the overlap change is
```math
 B_{\int W_s\,dy(s)}+h B_{\int T_s\,d\rho(s)}-A_u.
 \tag{10}
```
Its weighted average is negative. Choose $`y`$ to make it constant there. The coefficients stay nonnegative, their total is $`O(t)`$, the box holds and the change has norm $`t+O(t^2)`$. On the maximizing set the expansion is uniform with remainder $`O(t^3)`$. Continuity gives a negative second coefficient near $`I`$, and away from that neighborhood the first coefficient is uniformly negative. For points outside the maximizing set near it, the original deficit grows at least linearly with distance. The first coefficient is Lipschitz, and the second is uniformly continuous. Projecting to a nearest maximum therefore preserves the strict decrease for sufficiently small $`t`$. All remaining shifts have slack.

For integer columns, strict slopes at just the other integer contacts suffice by interpolation in the final profile. For real distances, if one admissible measure has the required strictness and atoms, mix arbitrarily little of it into any measure with strict inequality (7). All the conditions for (10) then hold by continuity, since the norms add under positive mixing. For (1) finite mixtures suffice even when starting from a measure. Keep the correcting atoms and approximate the remaining measure at each $`t`$ by a finite one of the same mass to integral error $`o(t^2)`$ in the profile. This is possible by continuity of the columns. The total weight bound keeps the box, and the peak changes by at most twice that error.

## Applying the estimate and converse

In (1) write $`q=\alpha+\delta`$. For $`0\le s\le1`$ we have $`W_s(q)=V_s`$ and $`W_{40-s}(q)=qV_s`$, so we may fold all parameters above 39 back to $`[0,1]`$ and discard zero. On $`[0,39]`$ all the hypotheses of the estimate follow from (4) and the finite checks. In particular $`\langle B_{V_1}\rangle=0`$ by the first column of the matrix. Continuity into $`L^2`$ follows by translating the finitely many cuts.

Project any admissible measure to integer distances. Its projected coefficients are supported on the zero columns of the averaged slope. More precisely these have indices $`J`$ and $`36,\ldots,39`$, after discarding zero. Combine the latter four with their partners by proportionality. On $`I`$ all ten slopes vanish, and the nullspace is one-dimensional. Norm one therefore forces the combined vector to be $`x/H`$. In particular the means of $`u`$ are exactly $`u_0/H`$. The derivative cost is fixed as well,
```math
 \int \langle B_{T_s}\rangle\,d\rho(s)=\beta/H .
 \tag{11}
```
Indeed the same interpolation applies to this cost. For the proportional pairs both derivative costs vanish, one because $`V_{40-j}=0`$ for $`1\le j\le4`$, the other because $`\langle B_{V_j}\rangle=0`$ at those four indices.

For the integer class the only admissible **profile change** is $`u_0/H`$. It has the required strictness at other active knots and all ten atoms. For the real class we need a measure strict also between adjacent members of $`I`$. Begin with $`x`$ on $`J`$. For each listed $`j`$, put $`c_j/200`$ at $`j+1/2`$ and subtract $`c_j/400`$ at each neighboring integer, ignoring the null distance zero.
```math
 \begin{array}{c|rrrrrrrrr}
 j&0&1&2&3&4&5&30&31&32
 \\ c_j&17&19&23&21&18&9&15&11&5
 \end{array}
```
All original coefficients remain positive and all cell means are preserved. Call the resulting direction $`u_1`$. The checker verifies strict negative slopes at every maximizing half-grid knot outside $`I`$. The slopes interpolate affinely there, so $`u_1/H`$ provides the required witness. It also verifies
```math
 Q(u_1)>Q(u_0),\qquad 23.229\lt H\beta/Q(u_1)\lt23.230 .
 \tag{12}
```

The [separate internal check](https://github.com/1337isnot1337/solved-conjectures/issues/1278#issuecomment-8094751251) supplied a stronger witness $`u_6`$. Start again from $`x`$ and, for the following columns, add $`c/10^5`$ at $`s=i/6`$.
```text
i       2    8    9    15   21   22   27   28  32  33   182  188  195
c    9974 4123 6249 12031 8146 2480 7139   78 921 1816 7520 8103 4620
```
For each $`s=j+h`$ with $`j`$ integral and $`0\lt h\lt1`$, subtract fractions $`1-h,h`$ of that amount at $`j,j+1`$ respectively, again ignoring distance zero. This preserves the cell means by interpolation. The checker verifies positivity of all retained coefficients, strict negativity at every maximizing sixth-grid knot outside $`I`$ and
```math
 Q(u_6)>Q(u_1),\qquad 23.127733\lt H\beta/Q(u_6)\lt23.127734 .
```

For either distance class let $`\Gamma`$ be the maximum of $`Q(u)`$ on its admissible measures. We have proved $`0\lt\Gamma\lt\infty`$. For integers it is $`Q(u_0)/H^2`$, and for reals it is at least $`Q(u_6)/H^2`$. We claim
```math
 \lim_{\delta\downarrow0}\frac{M(\alpha+\delta)}{\delta}
 =\frac{\beta}{H\Gamma}.
 \tag{13}
```

For the upper bound choose any $`0\lt h\lt H\Gamma/\beta`$ and apply (10) with a maximizing measure, mixing in the witness if needed. The strict inequality follows from (11). With $`t=\delta/h`$ the move has norm $`\delta/h+O(\delta^2)`$. Let $`h`$ increase to the stated endpoint. Taking $`h=0`$ in the same construction gives arbitrarily small improvements at equality $`q=\alpha`$.

For the lower bound suppose a sequence of actual improvements has $`X/\delta`$ bounded above by a number strictly below $`\beta/(H\Gamma)`$. Choose a fixed $`h>H\Gamma/\beta`$ with $`hX\le\delta`$ along that sequence. By nesting those very same changes are available at $`q=\alpha+hX`$. Thus (7) and (11) give $`\Gamma\ge h\beta/H`$, impossible. This argument includes the case $`X/\delta\to0`$. Approximating the infimum proves (13) and hence (2). Nesting gives $`M(q)>0`$ at every fixed $`q>\alpha`$.

Finally, for $`q>\alpha`$ even weak first-order descent is impossible for a nonzero move. Otherwise normalize its integral norm to one. In the critical family it must project to $`x/H`$ after the four proportional pairs are combined. In particular the coefficient at 5 is positive and the coefficient at 35 is zero. But
```math
 W_s(q)=\frac{1-\alpha q}{1-\alpha^2} W_s+
        \frac{q-\alpha}{1-\alpha^2} W_{40-s}.
```
Both coefficients are positive. Projecting to integer distances commutes with reflection, so a positive coefficient at 5 forces a positive coefficient at 35. This contradiction proves the assertion, including the fully cyclic case.

## Verification and scope

Run `python3 -I -O -B check_reflected_weights.py` here. The [standard-library checker](check_reflected_weights.py) reuses [the word and lag checks](check_real_exchange_cutoff.py). It verifies the determinant polynomial at eleven integers, sufficient by the degree bound ten, and checks the derivative sign and root bracket by rational intervals. It bisects the bracket sixty times. Cofactors from the last row and column are evaluated by interpolation at ten integers since their degrees are at most nine. Normalizing gives the two positive vectors in (4), and the nonzero cofactors certify rank nine. All strict inequalities, including (5), (12), and the signs at the half-grid and sixth-grid knots, are checked with rational bounds. Exact zeros use the null equations and the projection identity. The finite move is checked with integer heights at denominator eleven, including mass, box and all signed knots.

The [geometric cyclic test](cyclic-slopes.md) and its short-sum checks through twenty cells motivated the question whether cyclic columns alone always permit a small decrease. The unrestricted [range cutoff](real-exchange-cutoff.md) and [integral estimate](local-exchange-mass.md) for this word did not impose reflection ratios. We reuse their input and the short-strip argument. The new conclusions are the local obstruction for the entire cyclic family, the distinction at the critical weight, and the different rates for integer and real distances. The result does not require breaking the pairing for a finite move on this example. It gives no universal finite construction. See the [source comparison](review.md) and [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1278). The internal check was under the same GitHub login. External review remains open.
