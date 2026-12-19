# Bounded Fourier correction gives finitely many marks modulo the trace dual

Fix a Salem number $`\lambda`$, its minimal polynomial $`P\in\mathbb Z[X]`$, the field $`E=\mathbb Q(\lambda)`$, the order $`O=\mathbb Z[\lambda]`$ and its trace dual $`O^\vee`$. For $`A\in E`$ write $`q_A(k)=\mathrm{Tr}_{E/\mathbb Q}(A\lambda^k)\bmod\mathbb Z`$. This sequence has finite period. For a real periodic function $`g`$ let $`\|g\|_{\mathrm W}`$ be the sum of the absolute values of its normalized discrete Fourier coefficients. Define its least additive correction cost by
```math
  c(A)=\inf\{\|g\|_{\mathrm W}:\ g\text{ real and periodic},
                       \quad g(k)\equiv q_A(k)\pmod{\mathbb Z}\}.
```

**For each finite budget and each fixed Salem number only finitely many classes of $`A\bmod O^\vee`$ have cost within budget, with arbitrary denominator primes.** In particular, let $`c_\lambda(\epsilon)`$ be the infimum of $`c(A)`$ for nonzero $`A`$ with $`\max_\sigma |\sigma A|\le\epsilon`$. Then
```math
 c_\lambda(\epsilon)\longrightarrow\infty,\qquad
 c_\lambda(\epsilon)\le
       \frac12\sqrt{\frac{[E:\mathbb Q]}{\log\lambda}
                         \log(1/\epsilon)+O_\lambda(1)}
       \qquad (\epsilon\downarrow0).                                    \tag{UC1}
```

The [one-sided torsion-atom argument](the-cost-of-cyclotomic-corrections-to-a-salem-mark.md#forced-atoms-of-a-general-correction) identifies this infimum for a fixed mark with the infimum of the torsion-atom variation of measures correcting $`A\lambda^k`$ to integers for all $`k\ge0`$. It supplies a real periodic lift from any such measure. Conversely, use the Fourier atoms of a lift of $`-q_A`$, add the prescribed atoms at the compact Salem conjugates and a multiple of Poisson probability for the contracting real conjugate. These last terms have no torsion atoms. The lower bound in UC1 concerns the additive cost. The [prime-power estimate](prime-power-fourier-cost-of-salem-marks.md) controls the Wiener norm of the exponentiated phase as well when the allowed denominator primes form a fixed finite set.

## Periods of bounded lifts of an integral recurrence

Let $`P`$ be a monic irreducible integer polynomial having a unit-circle root $`\beta`$ that is not a root of unity. Write $`Sg(k)=g(k+1)`$. Given $`C<\infty`$, the functions $`g\bmod\mathbb Z`$ arising from **all** real periodic $`g`$ with $`\|g\|_{\mathrm W}\le C`$ and $`P(S)g`$ integer-valued form a finite set.

To prove this, take any sequence of such functions, with respective periods $`N`$. It suffices to obtain a subsequence taking finitely many values modulo integers. The integer function $`d=P(S)g`$ has Wiener norm at most $`C\|P\|_1`$, where $`\|P\|_1`$ sums absolute coefficient values. Sanders's quantitative idempotent theorem on the finite abelian group $`\mathbb Z/N\mathbb Z`$ gives a representation of $`d`$ as a sum of a bounded number of signed indicators of cosets. The bound depends only on $`C\|P\|_1`$. After passing to a subsequence the number of summands and the signs are fixed. In a cyclic group each coset is a residue class $`k\equiv b_i\pmod {m_i}`$ with $`m_i\mid N`$. [Sanders, *Bounds in Cohen's idempotent theorem*](https://doi.org/10.1007/s00041-020-09732-y).

Suppose the maximum $`m`$ of these periods tends to infinity on a subsequence, attained at a fixed index. Pass to a further subsequence on which each ratio $`m/\gcd(m,m_i)`$ is either bounded or tends to infinity. Keep the bounded-ratio indices in $`I`$, which contains the maximizing index, and write $`L=\mathrm{lcm}_{i\in I}m_i`$. For $`i\in I`$, both $`m/\gcd(m,m_i)`$ and $`m_i/\gcd(m,m_i)`$ are bounded. Consequently $`L/m`$ and all $`K_i=L/m_i`$ are bounded integers and can be fixed on another subsequence. For $`j\notin I`$ one has
```math
 \frac{\gcd(L,m_j)}{L}\le\frac{\gcd(m,m_j)}m\longrightarrow0 .
                                                                    \tag{UC2}
```

Write $`d_I`$ for the sum of the kept indicators with their signs $`s_i`$. In the convention $`g(k)=\sum_{z^N=1}\widehat g(z)z^k`$, taking Fourier coefficients commutes with passing to a multiple period by extending the coefficient vector by zero. For $`z^L=1`$ we have
```math
  L\widehat d_I(z)
   =\sum_{i\in I}s_i z^{-b_i}\sum_{e=0}^{K_i-1}z^{e m_i}
   =\sum_{j=1}^u c_j z^{a_j}=:D_L(z),\qquad c_j\in\{-1,1\}.           \tag{UC3}
```
The count $`u`$ is fixed. By UC2, on this grid all other indicators together have Fourier support on a set of $`o(L)`$ points. Away from them $`D_L(z)=L P(z)\widehat g(z)`$. Thus for every fixed $`B>0`$
```math
 \limsup\frac1L\sum_{z^L=1}|D_L(z)|\min(B,|P(z)|^{-1})\le C.         \tag{UC4}
```
Indeed the omitted contribution is at most $`uB\,o(L)/L`$ and $`P`$ has no torsion zero.

## Cancellation at an actual unit-circle conjugate

Consider Haar probabilities on the graphs $`(z,z^{a_1},\ldots,z^{a_u})`$ for $`z^L=1`$. Along a subsequence they converge weakly to Haar probability on a compact subgroup $`H\subseteq\mathbb T^{u+1}`$. Explicitly, diagonalize over all integer characters so each relation $`h_0+\sum_j h_j a_j\equiv0\pmod L`$ is eventually always true or eventually always false. The true relations form a subgroup of the character lattice, and its annihilator is $`H`$. Orthogonality and trigonometric approximation identify the weak limit. The first coordinate projects $`H`$ onto the entire circle since $`L\to\infty`$.

Write $`z`$ for that first coordinate, $`u_j`$ for the others and $`K=\ker(z:H\to\mathbb T)`$. UC4 and monotone convergence yield
```math
                \int_H\frac{|\sum_j c_j u_j|}{|P(z)|}\,dH\le C .       \tag{UC5}
```
Values on the finite collection of zero fibers may be omitted. The average of $`|\sum_j c_j u_j|`$ over a coset of $`K`$ is a continuous function of its image $`z`$, by uniform continuity and the compact quotient $`H/K=\mathbb T`$. If this average were positive at $`\beta`$, integrating with respect to Haar probability on the circle would contradict UC5, since $`1/|P(z)|`$ is not locally integrable at $`\beta`$. Hence $`\sum_j c_j u_j`$ vanishes everywhere on the fiber of $`\beta`$.

Group the coordinate characters $`u_j`$ by equality of their restrictions to $`K`$. In each group choose an index $`j_0`$. Every quotient $`u_j/u_{j_0}`$ in the group factors through a character of the circle, and equals $`z^{h_j}`$ on $`H`$ for a fixed integer $`h_j`$. Thus $`a_j-a_{j_0}\equiv h_j\pmod L`$ eventually by the relation criterion. On the fiber of $`\beta`$, distinct groups have distinct characters of $`K`$, which are orthogonal. The vanishing there gives, group by group,
```math
  Q(X)=\sum_{j\ \mathrm{in\ group}}c_j X^{h_j},\qquad Q(\beta)=0.
```
Irreducibility and monicity imply $`Q=P V`$ with $`V\in\mathbb Z[X,X^{-1}]`$, including the case $`Q=0`$. Both polynomials are fixed on the subsequence. Equation UC3 on the entire grid now reads $`D_L(z)=P(z)\sum z^{a_{j_0}}V(z)`$, with the sum over groups. A monomial $`z^a/L`$ on this grid is the Fourier coefficient vector of the single residue indicator $`1_{k\equiv-a\bmod L}`$. The integral coefficients of the quotients therefore give
```math
  d_I=P(S)v,\qquad v\text{ integer-valued and }L\text{-periodic},
       \qquad \|v\|_{\mathrm W}\le\sum_{\mathrm{groups}}\|V\|_1
```
on this subsequence. This bound is independent of $`L`$.

Replace $`g`$ by $`g-v`$. Its residue modulo integers is unchanged, its Wiener norm remains bounded on the subsequence, and its defect now consists exactly of the complementary indicators. Repeating removes at least one original indicator each time. When all remaining periods are bounded, there are only finitely many remaining integer defects. Each has a unique periodic preimage under $`P(S)`$, since $`P`$ has no root of unity among its zeros, as can be seen on a common multiple of any two periods. The zero defect also has only the zero periodic preimage. This proves finiteness of the residues.

## Arithmetic denominator and an upper bound from periodic points

A periodic lift of $`q_A`$ satisfies the hypotheses because the trace sequence solves $`P(S)q_A=0`$ modulo integers. For a class of cost at most $`C`$, take a lift of norm at most $`C+1`$. If $`q_A=q_{A'}`$, evaluation at $`k=0,\ldots,[E:\mathbb Q]-1`$ gives $`A-A'\in O^\vee`$. Hence bounded cost gives finitely many classes and bounds their exact rational denominators. In Minkowski space the union of these finitely many translates of $`O^\vee`$ is discrete, giving the divergence in UC1.

For the other direction write $`n=[E:\mathbb Q]`$, $`h=\log\lambda`$. There is a relatively dense set of positive integers $`T`$ on which
```math
             |\mathrm N_{E/\mathbb Q}(\lambda^T-1)|\gg_\lambda e^{Th}.
```
Indeed, the orbit of the tuple of compact conjugates returns with bounded gaps to a neighborhood of that tuple where all coordinates stay away from one. This follows by covering the compact orbit closure by finitely many translates of that neighborhood under the rotation. The expanding and contracting real factors give the stated exponential term. The lattice $`(\lambda^T-1)^{-1}O^\vee`$ has covolume equal to that of $`O^\vee`$ divided by this absolute norm. A symmetric box with all real coordinates bounded by $`\epsilon`$ and complex coordinates in disks of radius $`\epsilon`$ has volume a field-dependent constant times $`\epsilon^n`$. By Minkowski's convex body theorem, a good $`T=(n/h)\log(1/\epsilon)+O_\lambda(1)`$, chosen past the required volume threshold, therefore provides a nonzero mark in this box.

Its residue sequence has period dividing $`T`$ since $`(\lambda^T-1)A\in O^\vee`$. Choosing nearest-integer representatives gives a real lift with absolute values at most one half. Parseval and Cauchy–Schwarz bound its Wiener norm by $`\sqrt T/2`$. This proves the upper estimate. In particular, along choices attaining this upper bound as $`\epsilon\to0`$, the denominator primes cannot stay in any one finite set, by the [logarithmic lower bound on torsion variation for fixed primes](prime-power-fourier-cost-of-salem-marks.md#optimizing-over-actual-marks). The finiteness proof gives no field-uniform estimate as the Salem number varies.

## Hyperbolic units admit bounded corrections down to arbitrary size

There is a converse to the unit-circle part of the recurrence theorem. Take an algebraic unit $`\alpha`$ whose minimal polynomial $`P`$ has no unit-circle zeros. At period $`N`$ the real function
```math
        g_N(k)=\frac1N\sum_{z^N=1}\frac{z^k}{P(z)}
```
has Wiener norm at most $`1/\min_{|z|=1}|P(z)|`$, uniformly in $`N`$. For $`1\le k\le N`$ partial fractions and the sum over roots of unity give
```math
        g_N(k)=-\mathrm{Tr}\!\left(\frac{\alpha^{k-1}}
                                    {(\alpha^N-1)P'(\alpha)}\right).
```
Indeed $`N^{-1}\sum_{z^N=1}(z-r)^{-1}=-r^{N-1}/(r^N-1)`$ and division of $`z^k`$ by $`z-r`$ leaves the stated sum for each root $`r`$. The traces modulo integers are $`N`$-periodic because $`P'(\alpha)^{-1}\mathbb Z[\alpha]`$ is the trace dual. Thus a signed translate of $`g_N`$ lifts the trace residue of the actual mark
```math
           A_N=\frac{\alpha^{\lfloor N/2\rfloor}}
                          {(\alpha^N-1)P'(\alpha)} .
```
All its conjugates decay exponentially in $`N`$. This follows separately at roots of modulus less than one and greater than one. Thus the presence of a unit-circle conjugate is exactly what distinguishes divergence of the least cost at a fixed nontorsion algebraic unit from boundedness. The periodic inverse here is related to the classical homoclinic construction for hyperbolic toral automorphisms. [Lind and Schmidt, *Homoclinic points of algebraic actions*, Examples 3.3–3.4](https://sites.math.washington.edu/~lind/Papers/HomoclinicPoints.pdf).

## An unbounded-degree example with vanishing cost

For each sufficiently large multiple $`k`$ of six put
```math
       B_0(X)=X^2+X+2,\qquad
       G_k(X)=X B_0(X^k)-B_0^*(X^k),\qquad P_k(X)=G_k(X)/(X-1).
```
The [circle-root calculation](fourier-spectrum-of-the-salem-spacing-energy.md#positive-absolute-energy-beyond-every-sublinear-cutoff) proves that $`P_k`$ is an irreducible Salem polynomial of degree $`2k`$, that its expanding root $`\lambda_k`$ tends to two, and that $`G_k'(1)=4-2k`$. For each nonnegative integer $`j`$ set $`A_{k,j}=\lambda_k^j/G_k'(\lambda_k)`$. These marks have exact rational denominator $`2k-4`$ modulo the trace dual, and
```math
       c(A_{k,j})=\frac1{2k-4},\qquad
       \max_\sigma |\sigma A_{k,k}|\ll \frac1k .                       \tag{UC6}
```

Indeed for any $`b\ge0`$ the sum $`\sum_{G_k(x)=0}x^b/G_k'(x)`$ is the leading-coordinate coefficient of the remainder of $`X^b`$ modulo the monic $`G_k`$, by Lagrange interpolation. It is an integer. Removing the single root one leaves the constant residue $`-1/G_k'(1)\bmod\mathbb Z`$ in the trace at every nonnegative time. It holds at all integer times by periodicity of the trace residue. The first $`2k`$ nonnegative times test the trace dual, so its denominator is exactly $`2k-4`$. The constant lift attains UC6, and every lift has supremum norm at least this distance to the nearest integer.

This is also the exact least cost among **all nonzero trace residues** for $`P_k`$ when $`k\ge12`$. In general, for any real lift of a nonzero residue, $`P(S)g`$ is a nonzero integer function since $`P`$ has no torsion zero. Hence
```math
       1\le\|P(S)g\|_\infty\le\|P(S)g\|_{\mathrm W}
                         \le \max_{|z|=1}|P(z)|\,\|g\|_{\mathrm W}.
```
Here $`P_k=X^{2k}+X^k+2-\sum_{j=0}^{2k-1}X^j`$. For $`z=e^{i\theta}`$, this gives $`z^{-k}P_k(z)=2\cos(k\theta)-2\sum_{j=1}^{k-1}\cos(j\theta)`$. Summing $`|1-z^k|^2\le2(|1-z^j|^2+|1-z^{k-j}|^2)`$ over $`1\le j<k`$ gives $`\sum_j(1-\cos(j\theta))\ge(k-1)(1-\cos(k\theta))/4`$, which bounds the negative side by $`2k-4`$. For the positive side, the disjoint pairs $`(j,2j)`$ for $`j=1,3,5`$ contribute at least $`3\cdot7/8>2`$ to $`\sum_{j=1}^{k-1}(1+\cos(j\theta))`$, because $`2+\cos x+\cos 2x=1+\cos x+2\cos^2 x\ge7/8`$. Thus $`\max|P_k(z)|=2k-4`$, attained at one, proving optimality.

For a compact root $`x=e^{i\theta}`$ of $`P_k`$, let $`\beta(v)`$ be the phase of the circle map $`B_0^*/B_0`$ at $`e^{iv}`$. At this root the derivative has magnitude $`|G_k'(x)|=|B_0(x^k)|\,|1-k\beta'(k\theta)|\asymp k`$. The two factors have the required uniform bounds because $`B_0`$ has no unit zeros and the derivative of this fixed Blaschke phase is bounded above and away from zero. For the real roots, the identity
```math
 X^{-2k}G_k(X)= X-2+(X-1)X^{-k}+(2X-1)X^{-2k}
```
gives $`G_k'(\lambda_k)/\lambda_k^{2k}=1+O(k\lambda_k^{-k})`$. Antireciprocity gives $`G_k'(\lambda_k^{-1})=\lambda_k^{1-2k}G_k'(\lambda_k)\asymp1`$. For $`j=k`$ the two real components are therefore $`O(\lambda_k^{-k})`$. The compact components are each $`O(1/k)`$, giving UC6 and a bounded sum of their absolute values.

The shift $`j=2k`$ instead has distinguished component tending to one, contracting component $`O(\lambda_k^{-2k})`$ and the same compact magnitudes and torsion cost. Its completed all-roots correlation starts at the integer one, the leading coefficient of $`X^{2k}`$ in its own remainder. Thus varying the field permits genuinely small fractional corrections at unbounded denominators even with prescribed initial integer one and bounded total correction variation. For $`k=2^{2a}+2`$ with $`a\ge2`$, the multiple-of-six condition holds and the denominator is $`2^{2a+1}`$. Thus even a single fixed denominator prime is possible as the field varies. The exponentiated trace phase is constant and has Wiener norm one. These examples have limiting Mahler measure two.
