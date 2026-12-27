# Computing Hesse’s analytic fourth-moment infimum

OpenAI Codex and Cinna Davis · 26 December 2026

On the right half-plane $`\mathbb H_R=\{w:\Re w>0\}`$, give holomorphic functions the topology of locally uniform convergence. A random holomorphic function $`G`$ is admissible if
```math
 \mathbb E|G(1)|^2=1,\qquad
 G\ \stackrel{\mathrm{law}}{=}\ [w\mapsto c^{1/4}G(cw+iy)]
 \quad(c>0,\ y\in\mathbb R).
```
Equality in law concerns the whole function. Let $`\kappa_{\mathrm{opt}}`$ be the infimum of $`\mathbb E|G(1)|^4`$ over admissible laws. Hesse [1, §6] proves that this infimum is attained and lies strictly between $`1367141/1250000`$ and $`1.25015`$.

**Theorem.** The number $`\kappa_{\mathrm{opt}}`$ is computable. Given a positive rational $`\varepsilon`$, one can return rational numbers $`L,U`$ with
```math
 L\le\kappa_{\mathrm{opt}}\le U,\qquad U-L<\varepsilon.
```
The proof gives two descriptions. From below, one needs only second moments of Taylor coefficients and of the coefficients of the square, with an actual joint probability law on each finite vector. From above, independent copies of a random exponential polynomial, placed at geometric scales, suffice to approach the infimum.

Hesse’s finite tests in [1, §6.1] impose positive semidefiniteness conditions on moment arrays. Our lower problems require realizability by probability laws and use different observables. Their convergence leaves open whether Hesse’s own infinite hierarchy recovers the infimum. The theorem supplies neither a new numerical lower bound for additive bases nor a resolution of the Erdős–Turán conjecture [2].

## 1. A sequence of finite problems

Put $`\beta_n=4^{-n}\binom{2n}{n}`$. For $`N\ge0`$ let $`k_N`$ be the infimum of the real numbers $`k`$ for which a random complex vector $`(a_0,\ldots,a_N)`$ satisfies
```math
 \mathbb E|a_n|^2=\beta_n,\qquad
 \mathbb E|b_n|^2\le k,\qquad b_n=\sum_{j=0}^n a_j a_{n-j}
 \quad(0\le n\le N).
 \tag{1}
```
The law can be taken to have at most $`2N+3`$ atoms. Indeed, map each vector to the $`2N+2`$ real observables $`|a_n|^2,|b_n|^2`$. Their mean belongs to the closed convex hull of the range by separation. In the relative interior it belongs to the convex hull itself, since one can surround it by a small simplex and approximate the vertices by convex combinations from the range. At a relative boundary point take a supporting hyperplane within the affine span. The random observable vector must lie in the hyperplane almost surely, since the nonnegative distance to it has expectation zero. Induct on the affine dimension, with dimension zero immediate. Carathéodory’s theorem now gives the atom bound.

For rational $`k`$, feasibility of (1) is a sentence over the real closed field of real numbers with rational coefficients. Use nonnegative weights of sum one and real and imaginary coordinates of the atoms. The equations and inequalities are polynomial. Quantifier elimination thus decides feasibility. For bisection we have $`1\le k_N\le2`$. The lower bound follows from $`b_0=a_0^2`$. For the upper bound let $`a_j`$ have modulus $`\sqrt{\beta_j}`$ and independent uniform arguments. The series $`\sum_j\beta_j t^j=(1-t)^{-1/2}`$ gives $`\sum_{j=0}^n\beta_j\beta_{n-j}=1`$. In $`\mathbb E|b_n|^2`$ the ordered pairs can agree directly or in reverse order. Correcting for a repeated diagonal yields $`2`$ for odd $`n`$ and $`2-\beta_{n/2}^2`$ for even $`n`$. Keep a closed bracket. A feasible midpoint replaces the upper endpoint. An infeasible midpoint replaces the lower endpoint, which may still equal the infimum. Bisection computes $`k_N`$ whether or not the infimum at level $`N`$ is attained.

We will prove
```math
 k_N\uparrow\kappa_{\mathrm{opt}}.
 \tag{2}
```
Truncation gives monotonicity. For an admissible $`G`$ with finite fourth moment $`k`$ at one set
```math
 F(z)=(1-z)^{-1/2}G\left(\frac{1+z}{1-z}\right)
      =\sum_{n\ge0}a_n z^n,\qquad |z|<1,
```
using the branch equal to one at zero. At $`w=x+iy`$ the second and fourth moments of $`G`$ are $`x^{-1/2}`$ and $`k/x`$. Since $`x=(1-|z|^2)/|1-z|^2`$ in this substitution,
```math
 \mathbb E|F(z)|^2=(1-|z|^2)^{-1/2},\qquad
 \mathbb E|F(z)|^4=k/(1-|z|^2).
```
Apply angular Parseval to $`F`$ and $`F^2`$ on each circle, take expectations by Tonelli and compare coefficients in $`|z|^2`$. This gives equality in both moment conditions of (1), so $`k_N\le\kappa_{\mathrm{opt}}`$.

## 2. Recovering a law from the finite problems

Let $`k_\infty=\lim_N k_N`$. Take laws satisfying (1) with $`k\le k_\infty+1/N`$ for $`N\ge1`$, extending vectors by zeros. They are tight on the countable product of the complex planes. Indeed choose radii $`R_j`$ so that $`\sum_j\beta_j/R_j^2`$ is as small as desired and use the compact product of closed disks of those radii. Pass to a weakly convergent subsequence. The bounds $`\mathbb E|b_n|^2\le k_\infty`$ hold in the limit by lower semicontinuity for each fixed $`n`$.

**Preserving the equalities.** A bound on the mean of $`|a_i|^2`$ alone permits loss of this mean under weak convergence. We use square coefficients through index $`2i`$. For each $`i`$ and $`\eta>0`$ there is $`C_{\eta,i}<\infty`$ such that
```math
 |a_i|^2\le\eta\sum_{j=0}^{2i}|a_j|^2+
             C_{\eta,i}\sum_{j=0}^{2i}|b_j|.
 \tag{3}
```
Both sides are homogeneous of degree two under positive real scaling. Restrict to the unit sphere in the coordinates through $`2i`$. If the first nonzero $`a_j`$ occurs at $`j\le i`$, then $`b_{2j}=a_j^2\ne0`$. Thus $`\sum_{j\le2i}|b_j|`$ has a positive minimum on the compact set $`|a_i|^2\ge\eta`$ on that sphere, unless the set is empty. This proves (3).

On an event of probability $`p`$, for $`N\ge2i`$ the integral of $`|a_i|^2`$ is at most
```math
 \eta\sum_{j=0}^{2i}\beta_j+
 C_{\eta,i}(2i+1)\sqrt{(k_\infty+1)p}
```
by Cauchy–Schwarz. First choose $`\eta`$ small and then $`p`$ small. Together with the uniformly bounded means this proves uniform integrability. Hence $`\mathbb E|a_i|^2=\beta_i`$ in the limit.

The resulting $`F=\sum a_n z^n`$ is holomorphic almost surely, since $`\sum_n\mathbb E|a_n|r^n<\infty`$ for each member of a countable sequence $`r\uparrow1`$. Rotate its argument by an independent uniform angle. Parseval now gives the pointwise second moment $`(1-|z|^2)^{-1/2}`$ and fourth moment at most $`k_\infty/(1-|z|^2)`$. Inverting the disk substitution gives a random holomorphic $`G`$ satisfying
```math
 \mathbb E|G(w)|^2=(\Re w)^{-1/2},\qquad
 \mathbb E|G(w)|^4\le k_\infty/(\Re w).
 \tag{4}
```

**Recovering the invariances.** Independently of $`G`$, take $`s,y`$ uniform on the rectangle $`[-T,0]\times[-T,T]`$ and form $`G_T(w)=e^{s/4}G(e^s w+iy)`$. The bounds (4) persist. Applying a fixed action $`c=e^\alpha,v`$ to $`G_T`$ sends the parameters to $`(s+\alpha,y+e^s v)`$. This map has Jacobian one. The shear displaces the vertical interval by at most $`|v|`$ and the horizontal shift is fixed. The original and transformed parameter laws have total variation distance $`O((|\alpha|+|v|)/T)`$, which also bounds the distance for the function laws.

For compact $`K\subset\mathbb H_R`$, choose $`\delta>0`$ so that its closed $`\delta`$-neighborhood $`K'`$ still lies in the half-plane. The submean inequality gives
```math
 \mathbb E\sup_{w\in K}|G_T(w)|^4
 \le (\pi\delta^2)^{-1}\int_{K'} k_\infty(\Re w)^{-1}\,dA(w)
```
with ordinary area. As in Hesse’s attainment argument, Markov’s inequality on a compact exhaustion with summable exceptional probabilities and Montel’s theorem give tightness. The function space is Polish, so a subsequence as $`T\to\infty`$ has a weak limit. Continuity of the action and the total variation bound give invariance of this limit for each $`c,v`$. Uniform integrability preserves the second moment at one by (4), and lower semicontinuity bounds its fourth moment by $`k_\infty`$. This proves (2).

## 3. A countable family of upper bounds

Choose an integer $`Q\ge2`$, write $`\ell=\log Q`$ and take
```math
 B(w)=\sum_{j=1}^D c_j e^{-jw}.
```
The coefficient vector has finite support as a random vector, rational probabilities and rational real and imaginary parts. Require a nonzero vector with positive probability. Write
```math
 A_j=\mathbb E|c_j|^2,\qquad
 C_l=\mathbb E\left|\sum_{j+k=l}c_jc_k\right|^2.
```
All indices $`j,k`$ range from $`1`$ to $`D`$ and $`l`$ from $`2`$ to $`2D`$. Define
```math
 \begin{aligned}
 m&=\frac{\sqrt{\pi/2}}{\ell}\sum_j\frac{A_j}{\sqrt j},
 \\ R&=\frac1\ell\left(\sum_l\frac{C_l}{2l}
     +2\sum_{d\ge1}\sum_{j,k}
        \frac{Q^{d/2}A_j A_k}{j+kQ^d}\right).
 \end{aligned}
 \tag{5}
```
Our second description is
```math
 \kappa_{\mathrm{opt}}=\inf_{Q,B} R/m^2.
 \tag{6}
```
Here $`m>0`$ and each ratio is computable. The inner double sum for separation $`d`$ is at most $`Q^{-d/2}(\sum_j A_j)^2`$, giving a geometric tail bound.

To prove one direction, let $`B_n`$ be independent copies of $`B`$ indexed by $`\mathbb Z`$, and choose angles $`\theta_n,Y_n`$, each uniform modulo $`2\pi`$, and an offset $`U`$ uniform on $`[0,\ell)`$. Take the offset, all the angles and all the copies of $B$ mutually independent. With $`\lambda_n=e^UQ^n`$ put
```math
 X(w)=\sum_{n\in\mathbb Z}\lambda_n^{1/4}e^{i\theta_n}
            B_n(\lambda_n w+iY_n).
```
This uses Hesse’s logarithmic scale randomization [1, §6.2]. Bounded coefficients and positive frequencies give absolute local uniform convergence, geometrically at one end and exponentially in $`\lambda_n`$ at the other. A vertical translation shifts the $`Y_n`$ conditional on $`U`$, preserving their law since the frequencies are integers. A dilation translates $`U`$ modulo $`\ell`$ and reindexes an independent identically distributed sequence. Both operations preserve the function law with the required scaling.

For an independent uniform angle $`Y`$ write
```math
 v(x)=x^{1/2}\mathbb E|B(x+iY)|^2,\qquad
 u(x)=x\mathbb E|B(x+iY)|^4.
```
We will also use the following functionals on general nonnegative profiles.
```math
 \begin{aligned}
 m(v)&=\ell^{-1}\int_0^\infty v(x)\frac{dx}{x},
 \\ R(v,u)&=\ell^{-1}\left(\int_0^\infty u(x)\frac{dx}{x}
     +4\sum_{d\ge1}\int_0^\infty v(x)v(Q^d x)\frac{dx}{x}\right).
 \end{aligned}
 \tag{7}
```
For the displayed profiles they give the second and fourth moments of $`X(1)`$. Indeed, conditional on $`U`$, averaging the $`\theta_n`$ gives the individual fourth moments plus four times the product of the second moments for each unordered pair of distinct indices. Averaging $`U`$ uses $`\mathbb E_U\sum_n g(\lambda_n)=\ell^{-1}\int_0^\infty g(x)\,dx/x`$. Orthogonality in $`Y`$ leaves $`A_j`$ for the second moment and the grouped pair sums in $`C_l`$ for the fourth. The integrals of $`x^{-1/2}e^{-2jx}`$ and $`e^{-2lx}`$ are $`\sqrt{\pi/(2j)}`$ and $`1/(2l)`$, respectively. For the cross terms the factor $`4Q^{d/2}`$ multiplies $`1/(2(j+kQ^d))`$. This gives exactly (5). Normalizing $`X`$ by $`\sqrt m`$ proves $`\kappa_{\mathrm{opt}}\le R/m^2`$.

## 4. Approximating an arbitrary admissible law on a long interval of scales

Fix an admissible $`G`$ with $`\mathbb E|G(1)|^4=k<\infty`$. For each $`Q`$ use the random band
```math
 B_0(w)=G(1+w)-G(Q+w).
```
Let $`v_0(x),u_0(x)`$ be the second and fourth moments of $`x^{1/4}B_0(x)`$. Vertical stationarity makes the moments independent of an imaginary shift. We claim
```math
 m(v_0)=1+O_k(1/\ell),\qquad R(v_0,u_0)=k+O_k(1/\ell).
 \tag{8}
```

In probability space $`\|G(w)\|_4=k^{1/4}(\Re w)^{-1/4}`$. Cauchy’s formula on the circle of radius $`(\Re w)/2`$ and Minkowski’s inequality give $`\|G'(w)\|_4\ll_k(\Re w)^{-5/4}`$. Taking the difference directly or integrating the derivative gives
```math
 \|x^{1/4}B_0(x)\|_4\ll_k\min(x^{1/4},1,Q/x).
```
For $`1\le x\le Q`$ its distance in $`L^4`$ from $`x^{1/4}G(x)`$ is $`O_k(x^{-1}+(x/Q)^{1/4})`$, using the derivative on $`[x,x+1]`$ and the norm at $`x+Q`$. By Hölder, both moment errors relative to $`1,k`$ satisfy the same bound. Its integral against $`dx/x`$ on $`[1,Q]`$ is bounded independently of $`Q`$, as are the two tail integrals outside this interval by the preceding estimate.

To bound the cross terms, write $`V_n(s)=v_0(e^s Q^n)`$. The bound
$`v_0(e^s)\ll_k e^{-\mathop{\mathrm{dist}}(s,[0,\ell])/2}`$ gives, on $`0\le s\le\ell`$,
```math
 \sum_{n\ne0}V_n(s)\ll_k e^{-s/2}+e^{-(\ell-s)/2},
 \qquad \sum_n V_n(s)\ll_k 1.
```
Every product with distinct indices has a noncentral factor. Hence the integral of $`\sum_{m<n}V_m V_n`$ over this period is $`O_k(1)`$. Changing variables $`x=e^sQ^m`$ and summing over $`m`$ gives exactly the cross sum in (7) before multiplication by $`4/\ell`$. This proves (8).

## 5. Approximating a band by finite exponential polynomials

Fix $`Q`$ throughout this section. Put $`D_0=Q-1`$, $`Z(t)=G(1+it)`$ and
```math
 K_x(y)=\frac1{2\pi}\left(\frac1{x-iy}-\frac1{x+D_0-iy}\right).
```
For $`x>0`$ one has
```math
 B_0(x+is)=\int_{\mathbb R}K_x(y)Z(s+y)\,dy,\qquad
 \|K_x\|_1\le\tfrac12\log(1+D_0/x).
 \tag{9}
```
Apply Cauchy’s formula at the two points in the difference on a right half-disk centered at $`1+is`$. The vertical diameter is traversed downwards, giving the indicated signs. On the semicircle of radius $`R`$ the difference of reciprocal denominators is $`O_{Q,x}(R^{-2})`$ and the fourth norm of $`G`$ is bounded there. The arc contribution therefore tends to zero in $`L^4`$. For the kernel bound write the difference as $`\int_x^{x+D_0}(a-iy)^{-2}\,da`$ and integrate the absolute value using $`\int_{\mathbb R}|a-iy|^{-2}dy=\pi/a`$.

**Periodization.** Extend the restriction of $`Z`$ to $`[0,T)`$ periodically, calling it $`Z_T`$, and choose $`s`$ independently and uniformly on that interval. Replace $`Z`$ by $`Z_T`$ in (9). For fixed $`x`$ the error in $`L^4`$ over the joint law of $`G,s`$ is bounded by
```math
 2k^{1/4}\int_{\mathbb R}|K_x(y)|\min(1,|y|/T)^{1/4}\,dy=o(1).
```
Indeed $`s+y`$ leaves the original interval with probability at most $`\min(1,|y|/T)`$, and conditional on $`s`$ both trace values have fourth norm $`k^{1/4}`$. Use Minkowski and dominated convergence. The original moments agree with those at $`s=0`$.

The weighted outputs, multiplied by $`x^{1/4}`$, have fourth norm bounded by
```math
 h(x)=\tfrac12 k^{1/4}x^{1/4}\log(1+D_0/x).
 \tag{10}
```
At zero this is $`O_{Q,k}(x^{1/4}(1+|\log x|))`$ and at infinity it is $`O_{Q,k}(x^{-3/4})`$. Thus the second and fourth profiles are dominated by $`h^2,h^4`$, integrable against $`dx/x`$. For the cross sum unfold onto $`0\le s\le\ell`$ as in §4. The sequence $`\sup_{0\le s\le\ell} h(e^sQ^n)^2`$ is summable over $`n\in\mathbb Z`$. Its pair products dominate the entire unfolded sum. Consequently the two functionals (7) converge under this approximation.

**Frequency truncation.** For fixed $`T`$, replace $`Z_T`$ by its Fejér sums. They converge in $`L^4`$ on the probability space times the normalized period interval. This follows from the approximate identity property and contraction of convolution with a probability kernel, first on trigonometric polynomials in the period variable with random $`L^4`$ coefficients and then by density. Translation in the uniform period variable preserves the norm, so Minkowski gives convergence after the filter (9) and the contraction preserves (10). The same domination proves convergence in (7).

On $`e^{-i\xi s}`$ the multiplier of the filter is
```math
 \int_{\mathbb R}K_x(y)e^{-i\xi y}\,dy=
 \begin{cases}
 e^{-x\xi}(1-e^{-D_0\xi}),&\xi>0,
 \\ 0,&\xi\le0.
 \end{cases}
```
For instance this follows by Fourier inversion of the integrable function equal to the first expression on positive frequencies and zero elsewhere, continuous also at zero. The filtered polynomial thus has the form
$`\sum_{j=1}^D c_j e^{-\alpha j(x+is)}`$ where $`\alpha=2\pi/T`$. The random coefficients have finite fourth moments and are independent of the uniform angle $`\alpha s`$ modulo $`2\pi`$. Replacing them by $`\alpha^{-1/4}c_j`$ and the frequencies by $`j`$ takes each weighted profile at $`x`$ to its old value at $`x/\alpha`$. This leaves (7) unchanged.

**Rational data.** Truncate and quantize the finite coefficient vector in $`L^4`$ to finitely many vectors with rational real and imaginary parts. Approximate their probabilities by rational weights in the probability simplex. The moments $`A_j,C_l`$ converge by Hölder and finite summation. Formula (5) is continuous in these data, by the geometric bound for its tail. For large $`Q`$, (8) ensures a positive denominator, which persists under sufficiently close approximations. Thus the ratios (5) can approach $`R(v_0,u_0)/m(v_0)^2`$ for each sufficiently large fixed $`Q`$. Letting $`Q`$ tend to infinity and then taking the infimum over admissible $`G`$ proves (6).

## 6. A terminating procedure

Enumerate all the finite rational specifications in §3. At stage $`s\ge1`$, enclose $`k_s`$ by bisection to width $`2^{-s}`$ and each of the first $`s`$ ratios in the enumeration to width $`2^{-s}`$. For a ratio one can refine the positive denominator until its lower enclosure is positive, then use the geometric tail estimate and ordinary rational enclosures of square roots, logarithms and $`\pi`$. Keep the largest lower endpoint from the finite problems and the smallest upper endpoint from the constructions. Stop when their difference in the order upper minus lower is less than $`\varepsilon`$. Equations (2) and (6) guarantee termination. This argument gives no useful running-time bound.

## References

[1] Jana Hesse, *On Representation Counts of Asymptotic Additive Bases of Order Two*, v0.1.0, §6, pp. 10–13. The question about the infinite hierarchy is on p. 11. https://raw.githubusercontent.com/azxer-gif/erdos-turan-lower-bound-8/17cf026ab0fbc9e91d472743cad5284777e017f6/erdos-turan-lower-bound-8-v0.1.0.pdf#page=10

[2] Erdős Problems, *Problem 28*. https://www.erdosproblems.com/28
