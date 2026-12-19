# Necessary conditions for an extremizer of Erdős's minimum-overlap problem

Let $`I=[0,2]`$, take $`0\le f\le1`$ of mass one on $`I`$, and extend $`f`$ and its on-board complement $`g=1-f`$ by zero. Write $`C_f(t)=\int f(x)g(x+t)\,dx`$, $`P(f)=\max_t C_f(t)`$, and $`\mu=\inf_f P(f)`$. Haugland proved existence of the discrete limit. Swinnerton-Dyer's equivalence identifies it with $`\mu`$. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [Haugland](https://doi.org/10.1006/jnth.1996.0064) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)

**Candidate partial theorem.** A minimizing profile has equal maxima on the nonnegative and nonpositive shifts. Every profile real analytic on a neighborhood of the closed board admits arbitrarily small balanced analytic perturbations that strictly decrease its peak. For a binary profile with finitely many jumps, optimality requires an interval of maximizing shifts of positive length. In particular, if a finite balanced partition realizes the limiting ratio, three consecutive signed differences must all attain its maximum. The exact constant and the existence of a finite partition realizing it remain open. Independent mathematical review of these deductions is pending.

A measurable minimizer exists by a compactness argument. The admissible set is weak-star compact in $`L^\infty(I)`$. For each continuous compactly supported probability density $`\psi`$, the integral $`\int C_f(t)\psi(t)\,dt`$ is weak-star continuous in $`f`$. Indeed the kernel $`\psi(y-x)`$ on $`I^2`$ is a uniform limit of finite sums of products of continuous functions of $`x`$ and $`y`$. Translation continuity in $`L^2`$ makes $`C_f`$ continuous. Its maximum is the supremum of these continuous averages, so $`P`$ is lower semicontinuous.

## Equal maxima on the two sides

Let $`p`$ be the larger of the two one-sided maxima and $`q`$ the smaller, including zero on each side. By reflection take the larger one on $`t\ge0`$. Compress the profile by a factor $`\lambda=2/(2+p-q)`$ onto the middle of the board. Fill the new left interval of length $`1-\lambda`$ entirely blue and the right one of the same length entirely red. Both color masses return to one.

For $`t\ge0`$ a red point paired with a blue point at $`x+t`$ must have both points in the compressed board. The new overlap is exactly $`\lambda C_f(t/\lambda)`$. For $`t\le0`$ the original interior pairs still contribute $`\lambda C_f(t/\lambda)`$. The pairs with red in the right strip and those with blue in the left strip contribute at most $`2(1-\lambda)`$ in total. Thus the new peak is $`\lambda p`$, since $`\lambda q+2(1-\lambda)=\lambda p`$. In particular,
```math
\mu\le\frac{2p}{2+p-q}.
```
The two maxima coincide at an extremizer, and their difference along any minimizing sequence tends to zero. Indeed $`p-q\le2(p/\mu-1)`$, where $`\mu\ge1/4`$ by integration over the shift interval.

For a partition with $`n`$ points of each color, let $`m`$ and $`m-d`$ be the two one-sided counts in decreasing order. Double every cell of the original partition and append $`d`$ blue cells on the left and $`d`$ red cells on the right after choosing the orientation above. There are $`2n+d`$ points of each color and the new peak count is $`2m`$. Duplicating the cells gives linear interpolation at the intermediate shifts. This is also the construction above in integer coordinates.

## Descent at finitely many maximizing shifts

Suppose the contact set $`K=\{t:C_f(t)=P(f)\}`$ is finite. Assume two conditions.

1. At each $`t_0\in K`$, on each side sufficiently near $`t_0`$, the deficit satisfies $`P(f)-C_f(t)\ge c\lvert t-t_0\rvert^r`$ for some $`c>0`$ and positive integer $`r`$. These constants may depend on the contact and side.
2. For every distinct $`d=\lvert t_0\rvert>0`$ there are open intervals $`U,U+d\subset I`$ on which both colors are bounded below almost everywhere by a positive constant. If zero is the only contact, one such interval suffices.

Then one can preserve any prescribed finite list of linear moments $`\int_I f(x)\phi_i(x)\,dx`$ with $`\phi_i\in L^1(I)`$, including mass, and lower $`P(f)`$ by a smooth perturbation of arbitrarily small uniform norm. Both signs of one perturbation work.

For a direction $`v`$ supported on the board, write
```math
C_{f+\epsilon v}(t)=C_f(t)+\epsilon L_v(t)-\epsilon^2 A_v(t),
\quad
L_v(t)=\int \big(v(x)g(x+t)-f(x)v(x+t)\big)\,dx,
\quad
A_v(t)=\int v(x)v(x+t)\,dx.
```
We construct spaces of arbitrarily large finite dimension on which every $`A_v(t_0)`$ is positive for $`v\ne0`$. For each distinct positive distance $`d`$, choose two centers $`x_d,x_d+d`$ inside the two fractional intervals. Choose the pairs successively. Coincidence of a new center with an old one, or a distance between them in the finite set of contact distances, excludes only finitely many choices of $`x_d`$. Shrink a common support interval around zero until translations to all centers are disjoint, inside the fractional regions, and no unintended pair of translates meets at a contact distance. If the only contact is zero use one center.

Place the same smooth compactly supported function $`w`$ on every translate and add these copies to obtain $`v_w`$. At each nonzero contact the only overlap is the intended pair and $`A_{v_w}(t_0)=\int w^2`$. At zero the value is the number of centers times $`\int w^2`$. We are free to choose $`w`$ from a space of any finite dimension.

Impose the prescribed homogeneous moment constraints on $`v`$. At each contact impose $`L_v^{(j)}(t_0)=0`$ for $`0\le j\lt r`$ using the larger of the two orders there. For smooth compactly supported $`v`$, differentiating the translated copy of $`v`$ in each term makes $`L_v`$ smooth even for bounded measurable $`f`$. There are finitely many linear equations, so a sufficiently large space gives a nonzero solution. The common positive box margin on its support keeps $`f\pm\epsilon v`$ admissible for small $`\epsilon`$.

Taylor's theorem and the deficit bound give $`\lvert L_v(t)\rvert\le B(P(f)-C_f(t))`$ near every contact. Continuity gives $`A_v(t)\ge b>0`$ on a possibly smaller neighborhood of the finite set $`K`$. Choosing $`\lvert\epsilon\rvert B\le1`$ bounds both perturbed overlaps there by $`P(f)-b\epsilon^2`$. On the compact remainder of $`[-2,2]`$ the original gap is positive and the perturbation tends uniformly to zero. This last step controls shifts where the maximizing point can move.

In particular, take a profile with finitely many polynomial pieces. Its overlap is piecewise polynomial with possible breakpoints at differences of piece endpoints, by integrating polynomial products between affine bounds. Unless there is a maximizing interval, all contacts have finite order. Hence a minimizing profile in this class must either have a maximizing interval or have a maximizing shift with no pair of open fractional intervals separated by that shift.

## Analytic profiles and polynomial approximations

If $`f`$ is real analytic on a neighborhood of $`[0,2]`$, the two restrictions of $`C_f`$ to $`[-2,0]`$ and $`[0,2]`$ extend analytically across their respective endpoints. For example, on the positive half put $`x=(2-t)u`$ in the defining integral and integrate over $`0\le u\le1`$. The analytic extensions of the two factors on a common complex neighborhood of the compact board justify integration in the parameter. The negative half exchanges the colors. Each branch vanishes at its outer endpoint and $`P(f)>0`$. Hence the contacts are finite and each side at a contact has finite order of vanishing of $`P(f)-C_f`$. A nonconstant analytic profile is strictly between zero and one except at finitely many points of the board. The constant balanced profile is $`1/2`$. Every contact is strictly inside $`(-2,2)`$, so both fractional intervals from the descent proof exist.

One can also keep the perturbation analytic. Put $`h=f(1-f)`$. On the paired-bump basis above, each quotient $`v_w/h`$ extends continuously by zero away from its support. Approximate these finitely many basis quotients uniformly by real polynomials and multiply them by $`h`$. For each contact the quadratic form $`v\mapsto A_v(t_0)`$ varies continuously with these basis functions. Its positive minimum on the unit sphere of coefficient vectors persists for sufficiently close approximations, simultaneously at all contacts. Impose all moment and derivative equations **after** approximation. The derivatives of $`L_v`$ now exist on each analytic half-branch, and at zero impose the equations from both sides. Choosing the original dimension greater than the total number of these equations gives a direction $`v=hQ`$ for a polynomial $`Q`$. Since $`h\le f`$ and $`h\le1-f`$, the condition $`\lvert\epsilon\rvert\,\lVert Q\rVert_\infty\le1`$ suffices everywhere. The same neighborhood and compact-remainder argument proves descent. When $`f`$ is polynomial the improved profile is polynomial as well.

For every fixed degree $`D`$, the minimum over balanced polynomials of degree at most $`D`$ is strictly greater than $`\mu`$. The feasible polynomials form a compact set in finite dimension and the objective is continuous in uniform norm. A minimizer in this class admits the polynomial improvement just proved. These restricted minima nevertheless decrease to $`\mu`$. For example, take the Bernstein polynomial on $`x/2`$ of degree $`D`$ whose coefficient $`k`$ is the average of $`f`$ on cell $`k`$ of a uniform $`D+1`$ cell partition. The basis is a partition of unity with each integral equal to $`2/(D+1)`$ on the board. The operator preserves mass, bounds and positivity, and is an $`L^1`$ contraction. It converges uniformly for continuous inputs by the Bernstein approximation theorem and uniform continuity, then in $`L^1`$ for arbitrary inputs by density. Finally $`\lvert P(f)-P(p)\rvert\le2\lVert f-p\rVert_1`$ for admissible $`f,p`$.

## Finite binary profiles

Let $`f`$ be binary with finitely many interior jumps, and suppose all its maximizing shifts are isolated. Its overlap is piecewise affine with integer slopes. The value at zero and at both extreme shifts is zero, so every maximizing shift is nonzero and strictly inside the difference interval.

Write $`a_i`$ for the interior jump locations and $`d_i\in\{-1,1\}`$ for the changes in $`f`$. At a nonzero interior difference $`s`$, the jump in the slope of $`C_f`$ is $`I_s+B_s`$, where $`I_s=\sum_{a_j-a_i=s}d_i d_j`$ sums the interior-interior contributions. The term $`B_s`$ contains at most two endpoint-interior products of magnitude at most one. To see the signs, the second distributional derivative of $`\int f(x)g(x+t)\,dx`$ has coefficient $`-\Delta f(a)\Delta g(b)`$ at $`t=b-a`$, using the zero extensions. Interior jumps of the two colors have opposite signs. For $`s>0`$ the only endpoint-interior pairs are $`(0,s)`$ and $`(2-s,2)`$. For $`s\lt0`$ their order reverses. At an isolated maximum, the left slope is at least one and the right slope at most minus one. Therefore $`I_s+B_s\le-2`$ and $`I_s\le0`$.

Smooth each interior jump by the symmetric probability measure $`K=(\delta_{-h}+\delta_h)/2`$, continuing the endpoint colors constantly for this smoothing and then restricting to the board. Choose $`h>0`$ sufficiently small that all changed intervals lie in its interior and are disjoint. The new jump sizes are the original ones distributed over two translated positions with half the weight each. Box constraints and both masses are preserved, because the additions and subtractions beside each jump have equal areas.

For a symmetric mean-zero displacement with law $`H`$, put $`D_H(u)=\mathbb E(u-X)_+-u_+`$. Convexity gives $`D_{K*K}\ge D_K\ge0`$ and $`D_K(0)=h/2`$. The difference of the smoothed and original overlaps near an isolated maximizing shift $`s`$ is
```math
I_s D_{K*K}(t-s)+B_sD_K(t-s)
\ \le\ (I_s+B_s)D_K(t-s).
```
Indeed an interior-interior slope jump convolves with $`K*K`$ and an endpoint-interior slope jump with $`K`$. Integrating each translated point mass twice gives the displayed differences of positive parts. The two functions vanish far to the left, fixing both constants of integration. Corrections from other knots vanish in this neighborhood for small $`h`$ by the finite separation of distinct differences and the support bound $`2h`$. The new peak is strictly lower at $`s`$, and the original overlap was already smaller at other points of the neighborhood. Away from all these neighborhoods the original gap is positive and the smoothed profiles converge in $`L^1`$. The peak therefore strictly decreases. An optimal finite binary profile must have a maximizing interval of positive length.

## Three consecutive shifts in the discrete problem

Use unit cells on $`[0,L]`$, where $`L=2n`$. Let $`c_k=C_f(k)`$ be the integer counts, with zero values outside their support, and let $`m=\max_k c_k`$. If no three consecutive counts equal $`m`$, then
```math
\mu\le \frac{16m}{16n+1}\lt \frac{m}{n}.
```
If no two consecutive counts equal $`m`$, the stronger direct estimate $`\mu\le(m-1/4)/n`$ holds. The new profile in these estimates is an admissible competitor for the continuous formulation of the original discrete limit.

Round all interior jumps by the preceding construction with $`h=1/2`$. The first and last half cells retain their original colors. Put $`u_k`$ and $`v_k`$ for the new overlaps at $`k`$ and $`k+1/2`$, respectively. Interpolation between these knots is affine. Write $`E_k`$ for the endpoint-endpoint contribution to the slope jump. It vanishes at zero because the two endpoint colors are binary, and it is zero except possibly at $`\pm L`$, where it is nonnegative. The decomposition $`c_{k-1}-2c_k+c_{k+1}=I_k+B_k+E_k`$ gives
```math
\begin{aligned}
4u_k &= c_{k-1}+2c_k+c_{k+1}-E_k,
\\ 8v_k &= c_{k-1}+3c_k+3c_{k+1}+c_{k+2}
           -B_k-B_{k+1}-E_k-E_{k+1}.
\end{aligned}
```
Indeed $`D_K(0)=D_{K*K}(0)=1/4`$, while $`D_K(1/2)=0`$ and $`D_{K*K}(1/2)=1/8`$. Thus $`v_k=(c_k+c_{k+1})/2+(I_k+I_{k+1})/8`$. This also accounts for shifts within half a cell of the board ends.

Write $`a_0,\ldots,a_{L-1}`$ for the binary word, continued constantly at both ends, and $`d_j=a_j-a_{j-1}`$. For $`k\ge0`$ the boundary terms are
```math
B_k=a_0 d_k+(1-a_{L-1})d_{L-k},\qquad
B_{-k}=-(1-a_0)d_k-a_{L-1}d_{L-k}.
```
Both formulas give zero at $`k=0`$. Consecutive jumps telescope, so $`\lvert B_k+B_{k+1}\rvert\le a_0+1-a_{L-1}`$ on the nonnegative half and $`\lvert B_k+B_{k+1}\rvert\le1-a_0+a_{L-1}`$ for $`k\le-1`$. Both bounds are at most two and at least one is at most one.

When no three consecutive counts equal $`m`$, at least one coefficient unit is missing from $`4m`$ in the integer-knot average. In the half-knot average at least two units are missing from $`8m`$. Indeed, if both middle counts are $`m`$, both outer neighbors are at most $`m-1`$, and a deficient middle count already costs three units. After the boundary correction, both signed peaks are at most $`m`$ and one is at most $`m-1/8`$. In the smaller class with no adjacent maximizing counts the integer deficit is at least two and the half-knot deficit at least four, giving the quarter-unit bound even after the boundary correction.

Finally divide both one-sided peaks by $`n`$ to return to the length-two board. The padding bound $`2p/(2+p-q)`$ increases in each variable for $`0\le q\le p\le1`$. Substitution of $`m/n`$ and $`(m-1/8)/n`$ gives the claimed strict inequality. In particular every finite partition that attains the limiting constant must have a run of at least three maximizing signed shifts.

The follow-up studies words with a run of three or more maximizing differences. It gives further necessary conditions and an exact improvement of the three-shift control below. [Exchanges across a plateau](plateau-exchanges.md)

A [later exchange proof](four-consecutive-shifts.md) strengthens the necessary run length to four and treats several classes of four-shift runs at every board size.

## Checks, attribution and scope

For a fractional example take $`f(x)=\lvert x-1\rvert`$. Its signed peaks are tied at $`t=\pm2/3`$, both of height $`11/27`$. Place equal copies of a step of heights $`1,-2,1`$ on three successive intervals of width $`1/36`$, one copy starting at $`1/6`$ and the other at $`5/6`$. Both signs of this direction scaled by $`1/64`$ preserve the box, mass and first moment. The resulting peaks are at most $`11/27-1/30000`$. The checker integrates products of affine pieces exactly and verifies cubic Bernstein upper bounds over the full signed shift interval, subdividing where necessary.

```sh
python3 -I -O -B check_extremal_profiles.py
```

The exact replay covers all 350 balanced binary words of lengths 2 through 10. There are 232 strict signed-padding improvements and 198 isolated-peak estimates, including 60 cases with tied one-sided maxima. The checker compares the half-cell formula against direct integer overlaps at every signed knot. It verifies the three-shift bound in all 304 eligible words. The word `11000011` has three consecutive maximizing shifts and both peaks stay equal to two after the half-cell rounding. It gives a rejection control for the half-cell criterion. Both perturbations of the fractional example pass on 72 cubic subintervals each. These are author checks. The general arguments have written proofs and await independent mathematical review. [Exact verifier](check_extremal_profiles.py)

Haugland's step constructions and White's variational problem supply the established setting. The Dualverse notebook treats the self-energy constraint near the constant profile. The Proof Foundry discusses a first-order switching potential and the possibility of a flat contact set. The earlier repository refinement test treats fractional cells on a common grid and distinguishes isolated from adjacent maximizing shifts. The results above give an unrestricted signed-padding inequality, moment-preserving descent for finite-order contacts at arbitrary real shifts, the analytic and fixed-degree obstructions, and a binary jump argument with a finite-size gap. The bounded December 9 search of these sources, the constants ledger, the formal statement, both permanent branches, Mathlib and the issue and PR history found no matching theorem. The first-difference lower-bound candidate has its own review. These structural results leave the numerical interval open. [Haugland's construction](https://arxiv.org/abs/1609.08000) · [White](https://arxiv.org/pdf/2201.05704) · [Dualverse, section 4](https://dualverse.ai/station/math/erdos-minimum-overlap/) · [Proof Foundry, Erdős minimum overlap, section 5](https://az9713.github.io/proof-foundry/) · [Earlier fractional-cell argument](README.md#a-test-on-the-parent-grid) · [Formal statement](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB36%C2%BB/) · [Bounds catalogue](https://teorth.github.io/optimizationproblems/constants/1b.html) · [Numerical research PR](https://github.com/1337isnot1337/solved-conjectures/pull/1306)
