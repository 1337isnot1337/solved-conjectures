# Initial sums with independent interior coefficients

OpenAI Codex and Cinna Davis, 27 December 2026

## The result

**Theorem.** Fix an integer $`q\ge 2`$ and a set $`A\subset\mathbb N=\{1,2,\ldots\}`$ of positive upper Banach density. There is a strictly increasing sequence $`y_1,y_2,\ldots`$ of positive integers such that
```math
\sum_{i=1}^k a_i y_i\in A
\qquad
(k\ge1,\ a_1=a_k=1,\ a_i\in\{1,q\}).
```
The choices of all interior coefficients are independent. The same sequence works for every length.

Taking $`q=2`$ and a color class of positive upper Banach density gives an affirmative answer to [Ivan, Leader and Zamboni, Question 5](https://arxiv.org/pdf/2010.09081#page=17), also [Ivan, Question 7.1](https://arxiv.org/pdf/2310.18163#page=15). At least one cell of a finite coloring has positive upper Banach density, by considering the most frequent color in each $`[1,N]`$ and taking a subsequence.

Our approach builds on [Kra, Moreira, Richter and Robertson, *The Density Finite Sums Theorem*](https://arxiv.org/pdf/2504.06424). Their theorem gives an infinite set and a shift for sums of a bounded number of distinct elements. We use their method of lifting a measure from a pronilfactor and their estimate at a generic point. The new step is to maintain one two-point condition at every length, by moving its points in opposite directions. For $`q=2`$, a five-term progression in a set of good parameters ensures that an extension exists. For general $`q`$ we use a progression of length $`q^2+1`$.

## The induction

Write $`u=q-1`$. Suppose we have a compact metric space $`X`$, a homeomorphism $`T`$, a point $`a_0`$ and a clopen set $`E`$ such that for $`r\ge 1`$,
```math
T^r a_0\in E\quad\Longleftrightarrow\quad r\in A.
```
At a stage with $`y_1,\ldots,y_j`$ chosen, put
```math
a=T^{y_1+\cdots+y_j}a_0,\qquad
D=\bigcap_{F\subseteq\{2,\ldots,j\}}T^{-u\sum_{i\in F}y_i}E.
```
The empty subset is included. For $`j=1`$ this gives $`D=E`$. To meet every requirement at length $`j+1`$ we need $`T^n a\in D`$ for $`n=y_{j+1}`$. The new state for subsequent lengths is
```math
(a,D)\ \longmapsto\ (T^n a,D\cap T^{-un}D).
\tag{1}
```
Indeed, the new last term has coefficient one now and becomes an interior term at all later lengths.

We will construct the system and a number $`L_a(D)\ge 0`$ for every translate $`a=T^r a_0`$ and clopen $`D`$. We prove two assertions.

1. For arbitrarily large $`n`$, we have $`T^n a_0\in E`$ and $`L_{T^n a_0}(E)>0`$.
2. Whenever $`L_a(D)>0`$, there are arbitrarily large $`n`$ with $`T^n a\in D`$ and $`L_{T^n a}(D\cap T^{-un}D)>0`$.

The first assertion chooses $`y_1`$. The second allows (1) to be iterated, choosing $`n`$ greater than every previous term. This proves the theorem once the assertions are established.

## The ergodic model

We use the [Host–Kra structure theorem and seminorm characterization](https://annals.math.princeton.edu/wp-content/uploads/annals-v161-n1-p08.pdf), Theorem 10.1 and Lemma 4.3. For an ergodic probability system, its second Host–Kra factor has a model $`(Z,m,R)`$ which is an inverse limit of ergodic nilsystems of step at most two. A bounded function has conditional expectation zero on this factor exactly when its $`U^3`$ seminorm is zero. We use normalized probability measures throughout.

One further fact about this model will be used repeatedly. In any finite power of $`Z`$, take the orbit of a point by applying powers of $`R`$ in the different coordinates, with exponents integer linear forms in one or two variables. The empirical measures converge against continuous functions along any Følner sequence in the parameter group, with the same limit. This is nilsystem orbit equidistribution, for instance [Ackelsberg and Jamneshan, Theorem 1.5 and Remark 1.3 on lattice compatibility](https://arxiv.org/pdf/2504.07865#page=5), applied to the product at each finite stage. The integer linear forms give an action by translations of $`\mathbb Z`$ or $`\mathbb Z^2`$. Continuous functions pulled back from the stages are uniformly dense, so the assertion passes to the inverse limit. In particular $`R`$ is uniquely ergodic, as are the ergodic nilsystems in this inverse limit. We will use intervals of increasing length and products of such intervals.

Here is the choice of model with a continuous factor map and a specific point, keeping all visits at positive times. Start with $`x=1_A\in\{0,1\}^{\mathbb Z}`$, zero on the nonpositive integers, and the left shift $`S`$. Let $`X_0`$ be its orbit closure. By the definition of upper Banach density there are intervals in $`\mathbb N`$ of lengths tending to infinity with the fraction in $`A`$ bounded away from zero. A weak limit of the corresponding orbit averages is invariant, gives positive mass to the cylinder of value one at zero and is supported on the set of forward limit points of $`x`$. Take an ergodic component $`\mu_0`$ with these same two properties. Here and below a forward limit point is approached along times tending to $`+\infty`$.

Let $`\pi_0`$ be a measurable factor map from this system to its second Host–Kra factor $`(Z,m,R)`$. On $`X=X_0\times Z`$ with $`T=S\times R`$ use the graph measure $`\mu=(\mathop{\mathrm{id}},\pi_0)_*\mu_0`$. This gives an isomorphic ergodic system, and $`\pi:X\to Z`$ is now just the continuous second projection. Take $`E`$ to be the same cylinder on the first coordinate, so $`\mu(E)>0`$.

There is $`z_0\in Z`$ such that $`a_0=(x,z_0)`$ is generic for $`\mu`$ along some intervals $`I_N\subset\mathbb N`$ of lengths tending to infinity. To see this, take a point $`(b,w)`$ generic for the graph measure along $`[1,N]`$, with $`b`$ a forward limit point of $`x`$. Take $`r_j\to+\infty`$ with $`S^{r_j}x\to b`$. On a subnet the maps $`R^{r_j}`$ have a pointwise limit $`p`$ in the compact space $`Z^Z`$. This map is onto. Indeed, the closure of the powers of $`R`$ under pointwise convergence is a compact right topological semigroup $`P`$ of injections, by distality of nilsystems and hence of their inverse limit (see [Host, Kra and Maass, Section 2](https://sites.math.northwestern.edu/~kra/papers/niltop.pdf#page=8)). The nonempty compact subsemigroup $`Pp`$ contains an idempotent. For completeness, in a minimal nonempty compact subsemigroup $`B`$, available by compactness and Zorn's lemma, $`Bs=B`$ for each $`s\in B`$, and the nonempty compact subsemigroup $`\{t\in B:ts=s\}`$ is then $`B`$. Thus $`s^2=s`$. An idempotent injection is the identity. Hence $`vp=\mathop{\mathrm{id}}`$ for some injection $`v\in P`$, which also implies $`pv=\mathop{\mathrm{id}}`$.

Choose $`p z_0=w`$. Then $`(b,w)`$ is a forward limit point of $`a_0`$. For each $`N`$ choose a positive start time at which the first $`N`$ iterates approximate the first $`N`$ iterates of $`(b,w)`$ to within $`1/N`$. These intervals give the stated genericity. Translating the starting point by any fixed power of $`T`$ preserves genericity along the same intervals, by the endpoint bound. We have both the required visit identity and
```math
\lim_N\mathbb E_{n\in I_N} f(T^n a)=\int f\,d\mu
\qquad (f\in C(X),\ a=T^r a_0).
```
Here $`\mathbb E`$ over a finite set denotes its uniform average.

## A measure on pairs

For $`a=T^r a_0`$ set $`z=\pi a`$. On $`Z^2`$ take
```math
\sigma_z=\lim_{M\to\infty}\mathbb E_{j\in[1,M]}
  \delta_{(R^j z,R^{qj}z)} .
```
The limit is weak. Its first marginal is $`m`$ and the second is dominated by $`qm`$. For the latter, compare the sum of a nonnegative continuous function along multiples of $`q`$ with its sum along $`[1,qM]`$. Lift the measure to $`X^2`$ by
```math
\lambda_a=\int \mu_v\otimes\mu_w\,d\sigma_z(v,w),
\qquad L_a(D)=\lambda_a(D\times D),
```
where $`\mu_v`$ are conditional measures over $`\pi`$. The marginal bounds make the integral independent of versions, and give first marginal $`\mu`$ and second marginal at most $`q\mu`$ for the lift. The lift is invariant under $`T\times T^q`$, by invariance of $`\sigma_z`$ under $`R\times R^q`$ and the equivariance $`T_*\mu_v=\mu_{Rv}`$ almost everywhere.

There is also an identity for changing the starting point. Substituting $`j'=j+n`$ at the shifted base changes the second exponent from $`qj+n`$ to $`qj'-un`$. Hence
```math
\lambda_{T^n a}=(\mathop{\mathrm{id}}\times T^{-un})_*\lambda_a.
\tag{2}
```
For $`f=1_D`$ the quantity whose positivity is needed for the extension is therefore
```math
 f(T^n a)L_{T^n a}(D\cap T^{-un}D)
 = f(T^n a)\int f(b)f(T^{un}b)f(c)f(T^{-un}c)\,d\lambda_a(b,c).
\tag{3}
```
For the first step the analogous expression is
```math
 f(T^n a)L_{T^n a}(D)
 =f(T^n a)\int f(b)f(T^{-un}c)\,d\lambda_a(b,c).
\tag{4}
```

## Controlling the opposite shifts

We give the estimate for the two signs in (3). It uses the weighted seminorm method of [Kra, Moreira, Richter and Robertson, Section 6](https://arxiv.org/pdf/2504.06424#page=18).

Let $`g,k\in L^\infty(\mu)`$ be bounded by one in modulus. Suppose either has conditional expectation zero on $`Z`$. For any weights $`|w_n|\le 1`$ we claim
```math
\left\|\mathbb E_{n\in I_N}
 w_n g(T^{un}b)k(T^{-un}c)\right\|_{L^2(\lambda_a)}
 \longrightarrow 0.
\tag{5}
```

We recall the formulas in an ergodic system, writing $`T^r v=v\circ T^r`$ for functions in the next estimates,
```math
\|v\|_{U^2}^4=\lim_H\mathbb E_{h\in[1,H]}
   \left|\int \bar v\, T^h v\,d\mu\right|^2,\qquad
\|v\|_{U^3}^8=\lim_H\mathbb E_{h\in[1,H]}
   \|\bar v\, T^h v\|_{U^2}^4.
```
For a fixed nonzero integer $`p`$ and $`F\in L^2(\mu)`$, $`v`$ bounded, one has
```math
\limsup_{|J|\to\infty}\mathbb E_{j\in J}
  \left|\int F\, T^{pj}v\,d\mu\right|
 \le \sqrt{|p|}\,\|F\|_2\,\|v\|_{U^2}
\tag{6}
```
over intervals $`J`$. Indeed square by Cauchy–Schwarz and bound the average of the squares by $`|p|`$ times their average with all exponents in an interval of length $`|p|\,|J|`$ covering the indicated progression. The latter average converges to the pairing of $`F\otimes\bar F`$ with the invariant projection of $`v\otimes\bar v`$ under $`T\times T`$ on $`\mu\otimes\mu`$. The projection has norm $`\|v\|_{U^2}^2`$ by the first formula and the mean ergodic theorem. This works for moving intervals because translating a Cesàro average of a unitary operator preserves the norm of its difference from the invariant projection.

For a positive lag $`h`$ put $`G_h=\bar g\,T^{uh}g`$ and $`K_h=\bar k\,T^{-uh}k`$. The absolute inner product of the two Hilbert space summands at $`n+h,n`$ in (5) is at most
```math
\left|\int G_h(T^{un}b) K_h(T^{-un}c)\,d\lambda_a\right|.
```
If $`k`$ has zero conditional expectation, apply $`(T\times T^q)^{-un}`$ to the variables. This leaves $`G_h(b)`$ and $`K_h(T^{-u(q+1)n}c)`$. The complex measure on $`c`$ obtained by weighting with $`G_h(b)`$ has density of modulus at most $`q`$ with respect to $`\mu`$. By (6) the limsup of the average over $`n`$ is at most $`C_q\|K_h\|_{U^2}`$.

If $`g`$ has zero conditional expectation, write $`n=qj+s`$ with $`0\le s\lt q`$. Applying $`(T\times T^q)^{uj}`$ leaves
```math
G_h(T^{u(q+1)j+us}b)K_h(T^{-us}c).
```
On each residue class the $`j`$ form an interval of growing length. The first marginal is $`\mu`$, so (6) now bounds the limsup by $`C_q\|G_h\|_{U^2}`$. Here a fixed translate of a function has the same $`U^2`$ seminorm.

In the applicable case the averages over $`1\le h\le H`$ of the fourth powers of these seminorms tend to zero. Indeed the corresponding $`U^3`$ seminorm is zero. Restricting the nonnegative averages in its formula to multiples of $`u`$ costs at most a factor $`u`$, and changing the sign of the shift does not affect the norm by conjugation and translation. Thus the averages of the bounds themselves tend to zero. The Hilbert space van der Corput inequality proves (5). Explicitly, one can replace each summand by the mean of its next $`H`$ translates with endpoint error $`O(H/|I_N|)`$, apply Cauchy–Schwarz in $`n`$ and expand the square. This gives a diagonal term at most $`1/H`$ and at most twice the mean of the lag bounds after taking the limsup in $`N`$.

## The two limiting averages

Write $`\phi=\mathbb E_\mu(f\mid Z)`$ as a function on $`Z`$. Define $`\rho_z`$ to be the limiting distribution of the following five points, with $`(n,j)`$ uniform on $`[1,M]^2`$ as $`M`$ tends to infinity,
```math
(R^n z,\ R^j z,\ R^{j+un}z,\ R^{qj}z,\ R^{qj-un}z).
\tag{7}
```
Label the coordinates $`1,\ldots,5`$. All marginals are dominated by $`qm`$, since for any coordinate one can fix $`n`$ or $`j`$ and use the full interval comparison for a nonzero coefficient of absolute value at most $`q`$. Unique ergodicity gives uniform convergence of the full interval averages against continuous functions. The projection to coordinates 2 and 4 is $`\sigma_z`$.

We claim the averages over $`n\in I_N`$ of (3) and (4) converge respectively to
```math
\int\prod_{i=1}^5\phi(v_i)\,d\rho_z(v)
\qquad\text{and}\qquad
\int\phi(v_1)\phi(v_2)\phi(v_5)\,d\rho_z(v).
\tag{8}
```

First replace each of the moving functions inside the integral in (3) by $`\phi\circ\pi`$, one at a time, keeping its argument. The difference in each replacement vanishes in the average by (5) with weights $`f(T^n a)`$, paired with the bounded fixed function $`f(b)f(c)`$. For (4) use (5) with the function on the first point equal to one. Integrating over the conditional measures in $`\lambda_a`$ now replaces the fixed factors by their conditional expectations too. In (3) this leaves
```math
\mathbb E_{n\in I_N} f(T^n a)
 \int \phi(v)\phi(R^{un}v)\phi(w)\phi(R^{-un}w)\,d\sigma_z(v,w).
\tag{9}
```
For (4) retain only $`\phi(v)\phi(R^{-un}w)`$ inside.

Choose a continuous $`\psi:Z\to[0,1]`$ with $`\|\phi-\psi\|_{L^1(m)}<\epsilon`$. Replacing all the inside factors by $`\psi`$ costs at most $`4q\epsilon`$ uniformly in $`n`$, by the marginal bounds and $`R`$-invariance of $`m`$. For the outside factor use [Kra, Moreira, Richter and Robertson, Lemma 6.11, (6.15)](https://arxiv.org/pdf/2504.06424#page=23). For any continuous $`B`$ bounded by one on a two-step pronilsystem $`(Y,S)`$ and any $`y\in Y`$, it gives
```math
 \limsup_N\left|\mathbb E_{n\in I_N}
 (f-\psi\circ\pi)(T^n a)\,B(S^n y)\right|
 \le \|\phi-\psi\|_{L^1(m)}.
```
The difference on $`X`$ is continuous since $`D`$ is clopen and the factor map is continuous. For each fixed $`v,w`$ take $`Y=Z^2`$, $`S=R^u\times R^{-u}`$ and $`y=(v,w)`$, using just the moving factors of $`\psi`$ in $`B`$. The remaining factors have modulus at most one. Integrating the limsup bound is valid by boundedness and reverse Fatou. This permits the replacement of $`f(T^n a)`$ by $`\psi(R^n z)`$ at cost at most $`\epsilon`$ in the limsup. In particular, no measurable conditional expectation has been evaluated along the exceptional orbit of a prescribed point.

With these continuous factors the resulting limit is the corresponding integral in (8) with $`\psi`$ in place of $`\phi`$. Indeed, for each fixed $`N`$ approximate the inside $`\sigma_z`$ integrals for the finitely many $`n\in I_N`$ by averaging over $`1\le j\le M_N`$, with error at most $`1/N`$ and $`M_N\ge N`$. The rectangles $`I_N\times[1,M_N]`$ are Følner in $`\mathbb Z^2`$. Orbit equidistribution gives the same limit as for the squares defining (7). Replacing $`\psi`$ by $`\phi`$ in the limit costs at most $`5q\epsilon`$ by the marginal bounds. Letting $`\epsilon`$ tend to zero proves (8).

## Positive mass after an extension

We use the finite density theorem for arithmetic progressions in its standard counting form. For fixed $`\delta>0`$ and length $`\ell\ge 3`$, every subset of $`[1,M]`$ with at least $`\delta M`$ elements contains at least $`c(\delta,\ell) M^2`$ increasing progressions of length $`\ell`$ for all large $`M`$. This is the Varnavides consequence of Szemerédi's theorem. To recall the deduction, choose a fixed length $`J`$ at which density $`\delta/2`$ suffices for an $`\ell`$-term progression. For each step $`1\le d\le \delta M/(8J)`$, average over the length-$`J`$ progressions with that step in $`[1,M]`$. For each slot, at most $`2Jd`$ elements of the set are missed by the translations. Thus a positive fraction, depending only on $`\delta`$, have density at least $`\delta/2`$. Each selected $`\ell`$-term progression is counted at most $`J^2`$ times, since its first two slots determine the containing progression.

For (4) take $`a=a_0`$, $`D=E`$. We have $`\int\phi\,dm=\mu(E)>0`$. Choose a fixed $`\delta>0`$ small enough that for all sufficiently good continuous approximations $`\psi`$ above, and all sufficiently large $`M`$ depending on $`\psi`$, the set
```math
B_M=\{j\in[1,M]:\psi(R^j z)\ge\delta\}
```
has size at least $`\delta M`$. This follows from convergence of the continuous averages and $`0\le\psi\le1`$. For each progression $`n,n+h,\ldots,n+qh`$ in $`B_M`$ put $`j=n+h`$. Then $`qj-un=n+qh`$. We have $`\gg M^2`$ distinct pairs $`(n,j)`$ giving product at least $`\delta^3`$ on coordinates $`1,2,5`$ of (7), with constants independent of $`\psi`$. Passing to the square limit and then to the $`L^1`$ limit as in (8) proves strict positivity of the second integral there.

For (3) assume $`L_a(D)>0`$, equivalently $`\int\phi(v)\phi(w)\,d\sigma_z(v,w)>0`$. Now take
```math
B_M=\{j\in[1,M]:\psi(R^j z)\ge\delta,\ \psi(R^{qj} z)\ge\delta\}.
```
Again $`|B_M|\ge\delta M`$ for fixed sufficiently small $`\delta>0`$, sufficiently good approximations and all sufficiently large $`M`$. Indeed, the average of the two-function product converges to its $`\sigma_z`$ integral, which is bounded away from zero uniformly for these approximations. Off $`B_M`$ the product is at most $`\delta`$.

Use progressions in $`B_M`$ of length $`uq+q+1`$. Index each by its positive step $`h`$ and the entry $`j`$ for which its endpoints are $`j-uqh`$ and $`j+qh`$. Put $`n=j+qh`$. Then
```math
 j+un=q(j+uh),\qquad qj-un=j-uqh.
```
The indices $`n,j,j+uh,j-uqh`$ all belong to the progression. Thus every coordinate in (7) has $`\psi`$-value at least $`\delta`$, using the second test at $`j+uh`$ and $`j`$. For $`q=2`$ this just uses the five terms from $`j-2h`$ to $`j+2h`$. There are $`\gg M^2`$ such pairs $`(n,j)`$ since they determine the progressions. The lower bound is uniform in $`\psi`$, so the first integral in (8) is positive as well.

Both (3) and (4) are bounded and nonnegative. A strictly positive limiting average along intervals of growing length in $`\mathbb N`$ gives arbitrarily large positive terms. This proves both assertions of the induction and completes the proof.
