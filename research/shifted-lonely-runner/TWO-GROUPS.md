# Optimizing the phases of two groups of shifted runners

OpenAI Codex and Cinna Davis · 27 December 2026 · [Zhang, Question 8.5](https://arxiv.org/pdf/2608.13599v3#page=18) · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/110)

For a nonempty list $`A=(a_i)`$ of distinct positive integers, define
```math
 F_A(t;s)=\min_i\|a_i t+s_i\|,\qquad
 G(A)=\min_{s\in[0,1]^{|A|}}\max_{t\in[0,1]}F_A(t;s).
```
Here the norm is distance to the nearest integer. Extrema exist by continuity and compactness. Every phase vector has positive maximum since only finitely many times in a period give distance zero.

Take two such lists $`A,B`$. Consider the concatenation of $`dA`$ and $`mB`$ for **all** coprime positive integers $`d,m`$ with no speed in common between the two groups. A common multiplier can always be removed by rescaling time. Put
```math
 \mu=\min(G(A),G(B)),\qquad
 D(d,m)=\mu-G(dA,mB).
```

**Theorem.** There is an effective finite partition by Boolean combinations of linear inequalities and congruences in $`d,m`$ on which each part has one of the formulas
```math
 D(d,m)=0,\qquad
 D(d,m)=\frac{1}{a m+b d},
 \qquad a,b\in\mathbb Q_{\ge0},\quad a+b\gt 0.                 \tag{1}
```
The partition is applied on the stated coprime domain. All phases may be optimized anew for every pair.

In particular, with $`d=1`$ and $`B=(1)`$, there is a computable period such that in each residue class, for every sufficiently large new speed $`m`$,
```math
 G(A,m)=G(A)-\frac{c}{m+e},\qquad c,e\in\mathbb Q_{\ge0}.    \tag{2}
```
Thus for any fixed old speed list, the set of single replacements or additions giving a strict cover at a rational target is effectively eventually periodic, allowing changes to **every** old phase. For a replacement apply (2) to the nonempty list left after the deletion. Replacing the only runner gives the constant $`1/2`$. A finite set of forbidden new speeds can also be excluded.

For the two groups together, the set of **positive** deficits $`D(d,m)`$ agrees up to a finite set with a finite union of reciprocals of arithmetic progressions with positive rational initial terms and steps. The union may be empty.

The proof gives finite descriptions, potentially very large. It does not evaluate the unrestricted minimum over speed lists for the remaining sizes in Zhang's question.

### Relation to earlier results

[Hare and Ramsey, Theorem 1](https://arxiv.org/pdf/1503.09071#page=2) give the angular Kronecker constant for two fixed coprime speeds and a large third speed, including the residue dependence. The angular constant is $`1/2-G`$. [Aoireumhal, Section 3](https://github.com/Aoireumhal/shifted-five-runners/blob/973f2f117569bfc53efcd0c5332ed3f671a74577/paper/shifted-spectrum-topology.tex) gives upper and lower bounds of order $`1/m`$ on the deficit along sufficiently divisible speeds, and an exact answer there for a prescribed minimizing phase with new phase zero. The [repository recursion](https://github.com/1337isnot1337/solved-conjectures/blob/da6be74235cf4fab31d372bd4c4cb1e5bdf94ab9/results/shifted-lonely-runner-counterexamples/MINIMIZERS.md) determines minimizers over rational speed spaces. Here we seek the **value for each pair of multipliers**.

[Jain and Kravitz](https://arxiv.org/abs/2411.12684) and [Trakulthongchai, Theorems 1.3 and 1.7](https://arxiv.org/pdf/2611.38398#page=5) give arithmetic structure for relative spectra with a fixed target, including a fixed rational shift in the latter work. Section 4 below is a two-dimensional instance of the arithmetic step in [Trakulthongchai, Lemma 2.7](https://arxiv.org/pdf/2611.38398#page=9). Our additional step is to let all phases vary in the projection that gives (1). A fixed-shift spectrum alone does not justify that optimization.

## 1. Time intervals and the size of the deficit

Write $`H_A=\max_i a_i`$ and define $`H_B`$ in the same way. Ignoring one group gives $`G(dA,mB)\le\mu`$. In the other direction, for arbitrary phases take times $`u,v`$ of the individual maxima in the two groups. Among the $`m`$ solutions of $`mt=v`$ modulo one, the points $`dt`$ modulo one are a grid of spacing $`1/m`$ because the multipliers are coprime. One comes within $`1/(2m)`$ of $`u`$. By the $`H_A`$-Lipschitz bound and the symmetric argument,
```math
 0\le D(d,m)\le\min\{H_A/(2m),H_B/(2d)\}.                     \tag{3}
```

At radius $`g\in[0,1/2]`$, the times $`0\lt u\lt 1`$ with $`F_A(u;s)\gt g`$ are the union of the open intervals with endpoints
```math
 L_j=\max\left(0,\max_i\frac{j_i+g-s_i}{a_i}\right),
 \qquad
 U_j=\min\left(1,\min_i\frac{j_i+1-g-s_i}{a_i}\right),
 \qquad 0\le j_i\le a_i,                                      \tag{4}
```
where the $`j_i`$ are integers. This is the conjunction of $`j_i+g\lt a_i u+s_i\lt j_i+1-g`$ over the runners. Discard intervals with $`L_j\ge U_j`$. The phases give an individual cover if and only if all these intervals are discarded. A strict failure of coverage at the period boundary persists inside it. Hence $`G(A)`$ is rational and computable. Indeed after choosing which affine terms realize the extrema in (4), emptiness of all intervals gives a finite union of closed rational polyhedra in $`s,g`$. Projecting onto $`g`$ by elimination of real variables gives its least feasible value. The same holds for $`B`$ and $`\mu`$.

Let $`(P_k,Q_k)`$ denote the corresponding intervals for $`B`$ with phases $`r`$. A simultaneous failure of coverage occurs if and only if for some pair of nonempty intervals
```math
             (mL_j-dQ_k,\ mU_j-dP_k)
             \quad\text{contains an integer}.                 \tag{5}
```
Indeed a strict failure persists on an open set of times, so both $`u=dt\bmod 1`$ and $`v=mt\bmod 1`$ may be taken in $`(0,1)`$. Such a pair satisfies $`mu-dv\in\mathbb Z`$. Conversely this integer condition suffices for a common time. If $`mu-dv=h`$, take integers $`l,q`$ with $`dq-ml=h`$ and put $`t=(u+l)/d=(v+q)/m`$. The range of $`mu-dv`$ on the open rectangle is exactly (5).

## 2. Separating the integers from two bounded variables

For a proposed improvement $`\delta\in[0,\mu]`$ set
```math
 g=\mu-\delta,\qquad x=m\delta,\quad y=d\delta,
 \qquad S_i=ms_i,\quad R_i=dr_i .
```
By (3) it suffices to work in the fixed rectangle
```math
                 K=[0,H_A/2]\times[0,H_B/2]
```
for $`(x,y)`$. Regard these two variables as independent for the moment. The scaled endpoints $`\ell_j=mL_j`$ and $`u_j=mU_j`$ become
```math
 \ell_j=\max\left(0,\max_i\frac{m(j_i+\mu)-x-S_i}{a_i}\right),
 \qquad
 u_j=\min\left(m,\min_i\frac{m(j_i+1-\mu)+x-S_i}{a_i}\right).
```
Use $`p_k=dP_k`$ and $`q_k=dQ_k`$ with $`d,y,R,B`$ in the analogous formulas. Require $`0\le S_i\le m`$ and $`0\le R_i\le d`$. For every $`j,k`$ impose the disjunction
```math
 \ell_j\ge u_j\quad\text{or}\quad p_k\ge q_k
 \quad\text{or}\quad
 \bigl(h_{jk}\le\ell_j-q_k\ \text{ and }\ u_j-p_k\le h_{jk}+1\bigr)
                                                               \tag{6}
```
with integer variables $`h_{jk}`$. This allows equality at either end of an open interval avoiding integers. On the ray $`(x,y)=\delta(m,d)`$ the feasibility of (6) for some $`S,R,h`$ is exactly the existence of a cover at radius $`g`$.

The feasible set in $`K`$ is decreasing in each coordinate. Decreasing $`x`$ raises the lower endpoints in the first group and lowers the upper ones, weakly. This preserves every successful disjunct in (6). The same holds for $`y`$.

Choose the attaining affine terms and the disjuncts, and eliminate the real variables $`S,R`$ separately in every choice. All inequalities are weak and rational. Clearing denominators gives rows of the form
```math
              L(m,d,h)\le c+\alpha x+\beta y
```
where $`L`$ is integral on integer inputs. The floor of the right hand side has a finite computable range on $`K`$. Thus each row is equivalent there to a finite disjunction
```math
             L(m,d,h)\le z,\qquad z\le c+\alpha x+\beta y
```
over the integers $`z`$ in that range. The first inequality has only integer variables, the second only the two bounded real variables.

For clarity, the remaining integer projection needs only inequalities and congruences. To eliminate one integer variable $`h_0`$ from a conjunction, let $`C`$ clear all moduli and split $`h_0`$ into residue classes modulo $`C`$. Substituting $`h_0=Ct+r`$ leaves the congruences independent of $`t`$. The inequalities with nonzero coefficient of $`t`$ impose lower or upper bounds rounded to integers. Split the other variables into residue classes modulo the product of the absolute values of these coefficients, using one for an empty product. The bounds are now affine on each class. All lower bounds must be at most all upper bounds, with no condition if one side is absent. Clear denominators and repeat. This proves effectivity, including in the presence of the auxiliary $`h_{jk}`$.

We have obtained finitely many pairs $`(E,P)`$ consisting of a condition $`E`$ on $`m,d`$ expressed by linear inequalities and congruences and a closed rational polygon $`P\subseteq K`$, possibly lower dimensional. For fixed $`m,d`$ the feasible set is the union of those $`P`$ with $`E`$ true. Discard empty polygons. By monotonicity we may replace each $`P`$ by
```math
    \{(x,y)\in K:\ (x,y)\le(x',y')\text{ coordinatewise for some }(x',y')\in P\}.
```
This replacement leaves the union unchanged. In the nonnegative quadrant each new polygon can be given by finitely many inequalities $`a x+b y\le c`$ with $`a,b,c\ge0`$ rational and $`a+b\gt 0`$. Indeed first project $`x\le x'`$, $`y\le y'`$, $`(x',y')\in P`$ without the lower bounds on $`x,y`$. The projection is closed under subtraction of the nonnegative quadrant, so every valid inequality has nonnegative coefficients on the left. It contains the origin. Drop tautologies and include the bounds from $`K`$.

## 3. Exact values

On the ray in Section 2, the furthest feasible parameter in an active polygon is
```math
                  \min_{\text{rows}}\frac{c}{a m+b d}.
```
Take the maximum over the active polygons. There is at least one at $`\delta=0`$. This maximum is strictly less than $`\mu`$. Otherwise monotonicity gives feasibility at $`\delta=\mu`$, or a radius-zero cover, impossible for finitely many positive speeds. Thus the maximum is exactly $`D(d,m)`$.

Comparisons of these quotients are linear inequalities in $`m,d`$ after multiplication by the positive denominators. Splitting into the resulting cases and dividing through by a positive numerator gives (1). For a fixed $`d`$, the inequalities stabilize as $`m`$ grows, and only congruences remain. A positive deficit with $`a=0`$ cannot persist on an infinite class by (3). This gives (2). Comparing (1) with any fixed rational target gives the stated decision for strict covers.

## 4. The spectrum of the deficits

Here is an elementary argument accounting for the coprimality restriction in (1). Fix a positive formula there. By extracting a positive rational factor from its denominator write the remaining linear form as
```math
             h=A_0m+B_0d,\qquad A_0,B_0\in\mathbb Z_{\ge0},
             \qquad \gcd(A_0,B_0)=1.
```
Complete this form to a unimodular change of variables $`(m,d)\mapsto(h,t)`$. Then $`\gcd(h,t)=1`$ is equivalent to the original coprimality condition.

Split the partition condition into finitely many conjunctions, including positivity of $`m,d`$ and exclusion of collisions. Strict integer inequalities can be made weak. Split into residue classes $`h\equiv h_0,\ t\equiv t_0\pmod M`$ for a common modulus. All remaining tests except coprimality are linear inequalities. At sufficiently large $`h`$, those on $`h`$ alone stabilize, and each of the largest lower and smallest upper bounds on $`t`$, when present, is a single rational affine function of $`h`$. Discard eventually empty cases.

If the interval is unbounded in one direction or its length grows linearly, fix a subinterval of length at least $`\eta h`$ for some rational $`\eta\gt 0`$ and all sufficiently large $`h`$. A necessary condition is $`\gcd(h_0,t_0,M)=1`$. It suffices eventually. Primes dividing both $`h`$ and $`M`$ cannot divide $`t`$. For each remaining prime divisor of $`h`$, one residue of the index in $`t=t_0+Mj`$ is forbidden. For a run of $`H`$ consecutive indices, inclusion-exclusion and the Chinese remainder theorem give at least
```math
                   H\,2^{-\omega(h)}-2^{\omega(h)}
```
admissible indices, where $`\omega(h)`$ counts distinct prime factors. Indeed the main factor is the product of $`1-1/p`$ over the remaining primes, and each subset contributes an error of at most one. This is positive for all large $`h`$ since $`H`$ can be taken at least $`\eta h/M-1`$ and $`4^{\omega(h)}\le 4^6\sqrt h`$ by separating primes below $`16`$.

In the bounded-width case the two endpoints have the same slope, say $`p/q`$ with $`q\gt 0`$. Then $`qt-ph`$ ranges over a fixed finite set of integers. On a line $`qt-ph=z\ne0`$, a common divisor of $`h,t`$ must divide $`z`$. Integrality of $`t`$, its prescribed residue, and exclusion of common prime divisors of $`z`$ are all periodic tests on $`h`$. The line with $`z=0`$ contains at most one primitive point with $`h\gt 0`$.

Consequently the set of positive $`h`$ that occur is eventually periodic. Rescaling and taking reciprocals proves the spectrum assertion. All bounds in this argument are effective.

## 5. Two special cases

If $`G(A)\lt G(B)`$, the same grid argument gives
```math
 G(dA,mB)\ \ge\ \min\{G(A),\,G(B)-H_B/(2d)\}.
```
Hence the value is exactly $`G(A)`$ as soon as $`2d(G(B)-G(A))\ge H_B`$, independent of $`m`$. If $`G(A)=G(B)`$, the deficit is positive for every admissible pair. Take minimizing phases in each group. The finite sets of maximizing times, pulled back under multiplication by $`d`$ and $`m`$, can be made disjoint by translating one group in time. Finiteness follows because each maximizing time belongs to a level set of an individual runner. The maximum of the joint minimum is then strictly smaller by compactness.

For $`A=(u)`$ and $`B=(v)`$, write $`i=du,\ j=mv`$ and $`c=\gcd(i,j)`$. Here $`D(d,m)=c/(2(i+j))`$. Indeed a pair of positions lies on a fixed translate of the orbit exactly when their values under the primitive form $`(j/c,-i/c)`$ agree modulo one with the value at the starting pair. The open square about $`(1/2,1/2)`$ of radius $`r`$ projects to an open interval of length $`2r(i+j)/c`$ modulo one. Some translate avoids the square exactly when that length is at most one. Since $`c`$ divides $`uv`$ for coprime $`d,m`$, this familiar two-speed formula also illustrates the congruence classes in (1).
