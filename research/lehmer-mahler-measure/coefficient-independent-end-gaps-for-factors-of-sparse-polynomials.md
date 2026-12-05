# End gaps of sparse polynomials with arbitrary rational coefficients

Let $`P`$ be a rational Laurent polynomial with at most $`k`$ nonzero terms, exponent width $`W>0`$, and let $`s`$ be either of the gaps between its two highest or its two lowest exponents. Let $`x`$ be a nontorsion algebraic unit root of $`P`$, of degree $`d`$ and logarithmic Mahler measure $`L`$. Then
```math
       \frac{s}{W}(1-6L)_+\le C_k L^2,\qquad
       C_k=10\big(4k!\log(k!)+k-1\big).
```
Thus any fixed positive lower bound for either fractional end gap gives an explicit positive lower bound for every nontrivial factor measure, independent of all rational coefficients and of the degree. Nonunit roots already have measure at least two. Along a hypothetical sequence with $`L\to0`$, both fractional end gaps of every such presentation are $`O_k(L^2)`$.

The dependence on the term count can also be taken polynomial up to a logarithm. In the proof below, the coefficient bound for a multiple gives $`d/W\ll k^2 L`$ uniformly in the presentation. The explicit ratio bound is $`d/W\le64k^2L`$. Inserting it in the same top-term comparison gives the constant $`10(64k^2\log(k!)+k-1)`$ and therefore yields
```math
            \frac{s}{W}(1-6L)_+\ \ll\ k^3\log(2k)\,L^2 .
```
For instance, with a fixed positive fractional end gap, the logarithmic measure of each nontorsion factor is $`\gg k^{-3/2}/\sqrt{\log(2k)}`$, with an implied constant depending on that gap. [Quadratic term-count bound](a-coefficient-correlation-bound-for-every-multiple-of-a-small-measure-factor.md).

## Keeping one prescribed end of a rational relation

Shift the lowest exponent to zero and take the highest power of $`x`$ in the relation. It belongs to the rational span of the other powers. Choose a smallest subset spanning this specified element. These powers together with the highest one have a unique rational dependence up to scale. All its coefficients are nonzero. Its exponent width is at most $`W`$ and its top gap is at least that of $`P`$.

The primitive integer coefficients of this dependence have sum of absolute values at most $`k!\exp((k-1)W L/d)`$. Indeed, write the powers as columns using all embeddings of the field as rows. The embedding matrix of a field basis is nonsingular, so the column rank over the splitting field agrees with the rational rank of the original powers as field elements. If there are $`r`$ columns, the maximal minors on $`r-1`$ independent rows give projective coordinates of the rational dependence. The logarithmic projective height of each row is at most $`Wh(x)=W L/d`$, even after shifting the exponents to start at zero. The determinant expansion costs a factor of at most $`(r-1)!`$ at the archimedean places. Summing over places bounds the maximum primitive coefficient by $`(r-1)!\exp((r-1)W L/d)`$. [The minor-height argument](a-sparse-division-line-gap-without-field-torsion-bounds.md#a-minimal-rational-dependence-among-powers).

Evaluate at a conjugate of maximum modulus $`R>1`$. The integer top coefficient has modulus at least one. Comparing that term with the others gives
```math
        s\log R\le \log(k!)+(k-1)W L/d.
```
The quadratic height estimate gives $`(1-6L)_+\le 10 dL\log R`$. Moreover $`d/W\le 4k! L`$ by Dobrowolski's sparse factor bound applied directly to $`P`$ after clearing rational denominators. Combining these inequalities proves the displayed bound for the top gap. Reverse the exponents and use $`x^{-1}`$ for the bottom gap. All gaps and widths scale together under power substitutions. [House and ordinary-measure tradeoff](a-quadratic-lehmer-bound-from-the-capacity-of-a-disk-and-radial-slits.md). [Dobrowolski, Lemma 1](https://www.impan.pl/shop/publication/transaction/download/product/83526#page=3).

## Bounded-degree bivariate sections with varying coefficients

For fixed $`D\ge1`$, take any $`F\in\mathbb Q[X,Y]`$ of bidegree at most $`(D,D)`$ whose coefficient of its highest power of $`Y`$ is a single nonzero monomial in $`X`$. For arbitrary positive $`n,h`$, every nonzero nontorsion root of the nonzero section $`F(T^h,T^{hn})`$ has a measure gap depending only on $`D`$. In particular this holds for monic equations in $`Y`$ as their other rational coefficients vary. If $`F`$ depends only on $`X`$ under the stated hypothesis it is a monomial and there are no such roots.

To see the uniformity, work first before the substitution by $`h`$. The width is at most $`D(n+1)`$. At $`n>2D`$ the top gap is at least $`n-D`$ and hence the fractional gap is at least $`1/(4D)`$. At $`n\le 2D`$ any nonconstant, nonmonomial section has an integer top gap at least one and width at most $`D(2D+1)`$. After cancelling coincident exponents and applying the common power substitution, the resulting fractional gap bound is still positive and the number of terms is at most $`(D+1)^2`$. The preceding theorem applies.

More generally, fix a finite set of two-dimensional lattice exponents. For any sequence of polynomials supported on it, keep only the exponents with nonzero coefficients and pass to a subsequence with fixed support. Assume its convex hull is two-dimensional. If some factors of monomial sections in nonzero integer directions have measures tending to one, every limit of the normalized directions is normal to **two parallel supporting edges**, one maximizing and the other minimizing the projection. Indeed, a unique maximum in a limiting direction has a positive gap to every other support point after normalization. It consequently gives a fixed positive fractional end gap for all sufficiently close directions, even if other exponents coincide or cancel. The corresponding minimum argument gives the second edge. This restriction concerns varying curves and imposes no height bound on their equations. [Fixed-curve sections with one exponent fixed](a-factorwise-mahler-gap-for-every-fixed-curve-section.md).

## Trinomials and two successive constraints for quadrinomials

A reciprocal nontorsion unit root $`x`$ of a rational trinomial $`A+BX^a+CX^b`$ with $`0\lt a\lt b`$ satisfies the sharp bound $`M(x)\ge(3+\sqrt5)/2`$. Indeed the polynomial vanishes also at $`x^{-1}`$. Multiply the equalities for $`A+B x^{\pm a}`$ to get
```math
          x^a+x^{-a}=(C^2-A^2-B^2)/(AB)\in\mathbb Z .
```
The trace is integral because $`x`$ is a unit. Its absolute value is at least three since otherwise $`x^a`$ is torsion. Thus $`K=\mathbb Q(x^a)`$ is real quadratic. With $`e=[\mathbb Q(x):K]`$ and $`w=N_{\mathbb Q(x)/K}(x)`$ one has $`w^a=x^{ae}`$, so $`w`$ is nontorsion. Its norm to $`\mathbb Q`$ is one because the conjugates of $`x`$ occur in inverse pairs. The real quadratic unit $`w`$ has measure at least $`(3+\sqrt5)/2`$, and grouping the conjugates of $`x`$ into norm fibers gives $`M(x)\ge M(w)`$. Dobrowolski also proves this trinomial factor bound by descent in his proof of Lemma 15. The reciprocal bound is attained by $`X^2-3X+1`$. The same argument applies whenever $`x^a+x^{-a}`$ is rational for some positive $`a`$. Together with Smyth's theorem and the nonunit bound this gives the sharp minimum above one for factors of rational trinomials, the real root of $`X^3-X-1`$. [Dobrowolski, proof of Lemma 15](https://www.impan.pl/shop/publication/transaction/download/product/83526#page=26). [Smyth's theorem and its reduction](forcing-even-degree-in-lehmers-problem.md).

For a reciprocal nontorsion unit root of a rational quadrinomial, write the four terms as
```math
       F(X)=A+BX^a+X^b(C+DX^s),\qquad 0\lt a\lt b,\quad s>0 .
```
Multiplying $`A+Bx^a=-x^b(C+Dx^s)`$ by the corresponding identity at $`x^{-1}`$ gives
```math
 AB(x^a+x^{-a})-CD(x^s+x^{-s})+A^2+B^2-C^2-D^2=0 .
```
If $`a\ne s`$ this is a nonzero Laurent relation on at most five terms, of width $`2\max(a,s)`$ and end gap $`|a-s|`$. The original width is $`W=b+s`$. As $`L\to0`$ the two successive estimates are
```math
        \max(a,s)=O(L^2W), \qquad |a-s|=O(L^2\max(a,s)).
```
At $`a=s`$ and $`M(x)<(3+\sqrt5)/2`$, the two coefficients of the trace relation must both vanish by the preceding quadratic norm argument. Since $`AB=CD`$ and $`A^2+B^2=C^2+D^2`$, one obtains $`(C,D)=\pm(A,B)`$ or $`(C,D)=\pm(B,A)`$, with one common sign. The first choice factors into two rational binomials, whose unit roots are torsion. The second leaves the reciprocal or anti-reciprocal pair $`A+BX^a\pm X^b(B+AX^a)`$. Its coefficients can be unbounded. The estimates leave that family and unequal, successively closer end gaps as possible sources of small measures.

## The coefficient height on the remaining reciprocal quadrinomial

Write the common sign as $`\epsilon`$, clear denominators and take coprime nonzero integers $`A,B`$. Put $`H=\max(|A|,|B|)`$. For every nontorsion unit root of $`A+Bx^a+\epsilon x^b(B+Ax^a)=0`$ with $`|A|\ne|B|`$, one has
```math
        (b-a)L/d-\log2\le\log H\le(b+a)L/d+\log2 .
```
For the upper bound on $`H`$, the rational coefficient ratio is given in projective coordinates by
```math
               [A:B]=[x^a+\epsilon x^b:-(1+\epsilon x^{a+b})].
```
The coordinate on the right involving $`x^{a+b}`$ is nonzero since $`x`$ is nontorsion. At each place take the maximum of their absolute values, bounded by $`\max(1,|x|)^{a+b}`$ times two at archimedean places, with factor one at finite places. The product formula gives the stated upper bound. Conversely $`x^b=-\epsilon(A+Bx^a)/(B+Ax^a)`$, with nonzero denominator. The same maximum estimate at each place gives $`b h(x)\le a h(x)+\log(2H)`$.

There is also an ideal divisibility independent of $`b`$ and of the coefficient sizes. Write $`z=x^a`$ in $`E=\mathbb Q(x)`$. The two elements $`A+Bz`$ and $`B+Az`$ generate the same ideal in $`O_E`$, since their quotient is a unit. From $`z(A+Bz)-(B+Az)=B(z^2-1)`$ the common ideal divides $`B(z^2-1)`$. It is prime to $`B`$ by coprimality of $`A,B`$, so
```math
                         (A+Bz)\mid (z^2-1).
```
In particular its absolute log norm divided by $`d`$ tends to zero on any growing-degree sequence for which $`a h(x)\to0`$ and $`\deg(x^{2a})\to\infty`$. Indeed Bilu's equidistribution for the nontorsion units $`x^{2a}`$ gives the required upper limit zero for their mean $`\log|1-x^{2a}|`$: truncate the logarithm from below at its unit-circle singularity and use $`h(x^{2a})\to0`$ to bound the positive tail at infinity. The untruncated mean is nonnegative by integrality. Each embedding of the subfield has the same number of extensions to $`E`$. This implication is automatic at fixed $`a`$ in a near-one sequence of growing degree. [Bilu, *Limit distribution of small points on algebraic tori*](https://people.math.harvard.edu/~demarco/Math295/Bilu_equidistribution.pdf).

In fact, on every sequence with $`a h(x)\to0`$, the coefficients may vary without bound and one has the absolute error estimate
```math
                            bL/d=\log H+o(1).
```
Indeed $`z`$ and $`z^2`$ are nontorsion and of height tending to zero, so their degrees tend to infinity by Northcott. Set $`u=A/H`$, $`v=B/H`$, and
```math
       V(z)=\max(|u+vz|,|v+uz|).
```
At a finite place the integral pair defining $`x^b`$ has common ideal $`(A+Bz)`$. The projective height identity therefore reads
```math
 b h(x)-\log H=\frac1d\sum_\sigma\log V(\sigma z)
             -\frac1d\log|N_{E/\mathbb Q}(A+Bz)|.
```
The last term tends to zero by the divisibility. For the first, pass to a subsequence so the real pair $`(u,v)`$ converges, with $`\max(|u|,|v|)=1`$ also in the limit. On the unit circle the two moduli in $`V`$ are equal. The circular mean of their limiting logarithm is zero by Jensen's formula, even when the limiting binomial has a circle zero.

To justify taking this limit in the averages, the two identities obtained by subtracting $`z`$ times one normalized linear form from the other give
```math
        \frac{|z^2-1|}{1+|z|}\le V(z)\le 1+|z|.
```
Positive tails of $`\log(1+|z|)`$ contribute vanishing mass above any cutoff tending to infinity, since $`h(z)\to0`$. The negative logarithms of $`|z^2-1|`$ are uniformly integrable on this sequence. Indeed their truncated averages converge by equidistribution, their untruncated logarithmic averages tend to the full Haar mean zero by the integral norm argument, and the positive tails vanish by the height bound. The two inequalities transfer these tail bounds to $`\log V`$. On a fixed compact disk the logarithms clipped both above and below converge uniformly as the coefficients converge, so equidistribution applies to them. This proves the formula on each subsequence. The first two-sided height bound shows $`a h(x)\to0`$ in particular if $`a/b\to0`$ and $`(a/b)\log(2H)\to0`$. The law identifies the coefficient contribution to each factor at this scale. A bound for $`d/b`$ is still required to deduce a measure gap when $`H`$ stays fixed and $`a`$ can vary.

For a Salem root $`x>1`$ the same height comparison gives a Diophantine restriction without the assumption $`a h(x)\to0`$. Along a near-one sequence in this reciprocal family suppose $`H\to\infty`$. The end-gap theorem gives $`a/b\to0`$, and the two-sided comparison implies $`bL/(d\log H)\to1`$. Use the defining equation at the real root, where $`\log x=L`$, to obtain
```math
 \left|x^a+\frac BA\right|
   =\frac{|A+Bx^a|}{|A|x^b}
   \le 2H\exp(-(b-a)L)
   \le H^{-(1-o(1))d}.
```
Here $`d\to\infty`$ by Northcott. In particular, at fixed $`a`$ the reduced rational $`-B/A`$ tends to one, its denominator $`|A|`$ is asymptotic to $`H`$, and $`x^a`$ has a rational approximation of exponent at least $`(1-o(1))d`$ in that denominator. Each individual number and its degree may vary, so an irrationality estimate with a threshold depending on the individual number would need separate uniform control.
