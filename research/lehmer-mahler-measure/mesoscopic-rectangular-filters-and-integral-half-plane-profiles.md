# Four convolution columns on a rectangle near Mahler measure one

For positive integers $`a\le b`$, a sign $`d`$ and real $`t`$ put

```math
 R_t(X)=1+tX^a+dX^b(t+X^a).
```

For every finite $`T,C`$ there is a $`\delta(T,C)>0`$ such that an integer polynomial $`P\ne0`$ with $`|t|\le T`$ and $`\|R_tP\|_2\le C`$ satisfies $`M(P)=1`$ or $`M(P)\ge1+\delta(T,C)`$. Here $`\|\cdot\|_2`$ is the Euclidean coefficient norm and $`M`$ is the multiplicative Mahler measure. There is no degree restriction on the strides or on cyclotomic factors in $`P`$.

We prove the stronger sequential conclusion that after passage to a subsequence there are cyclotomic products $`D`$ with bounded $`\ell(DP)`$, where $`\ell`$ denotes the sum of absolute coefficients. When the coprime reduced strides are unbounded and $`t\to t_0`$, the following choices suffice:

| Limiting parameter | Multiplier $`D`$ |
| --- | --- |
| $`t_0\notin\{0,1,-1\}`$ | $`1`$ |
| $`t_0=0`$ | $`1+dX^{a+b}`$ |
| $`t_0=s\in\{1,-1\}`$ | $`(1+sX^a)(1+dsX^b)`$ |

Bounded length implies a bounded number of monomials. Dobrowolski's fixed-term theorem gives the gap since multiplying by $`D`$ preserves measure. The proof gives no absolute bound on the filtered energy for general small units. [Dobrowolski, Theorem 1](https://www.impan.pl/shop/publication/transaction/download/product/83526).

Put $`g=\gcd(a,b)`$ and write $`P=\sum_{r=0}^{g-1}X^rP_r(X^g)`$. The energies of the residue classes add, and each nonempty class costs at least one at its first nonzero coefficient. There are at most $`\lfloor C^2\rfloor`$ such classes. If $`b/g`$ stays bounded, apply the bounded-degree filter theorem to each class with the same cyclotomic multiplier $`D_k(X^g)`$, $`k=2\sup b/g`$. It applies to bounded-energy filters with coefficient norm at least one by reflecting their disk zeros. Otherwise apply the coprime argument below to the finitely many nonempty classes on successive subsequences. Their multipliers specialize to the same $`D`$ in the table. We may therefore assume $`\gcd(a,b)=1`$, $`b\to\infty`$, $`a/b\to\kappa\in[0,1]`$, $`t\to t_0`$ and fixed $`d`$. All coefficient sequences are extended by zero on both sides of their polynomial support. [Bounded-degree filter theorem](bounded-degree-filters-of-bounded-energy-force-a-mahler-gap.md).

## Local energy for a finite nondegenerate parameter

Assume $`t_0\notin\{0,1,-1\}`$. Suppose $`E`$ is a polynomial supported on nonnegative indices with $`\|R_tE\|_2\le C'`$. For each fixed integer $`L\ge1`$ the Euclidean norm of its coefficients up to index $`Lb`$ is bounded independently of the strides. When $`\kappa>0`$ the bound is polynomial in $`L`$.

To prove the latter assertion, rescale an arbitrary circle arc of length $`1/b`$ to length one. The four frequencies become $`0,a/b,1,1+a/b`$. Their coefficients are bounded, and the constant coefficient is one. Along any convergent subsequence of the nonconstant coefficient phases and frequencies, the constant frequency remains isolated. The limiting exponential polynomial cannot vanish identically on this arc. Compactness gives a uniform positive lower bound for the supremum on every arc of length $`1/b`$. The Turán–Nazarov inequality on such an arc bounds the measure of its subset where $`|R_t|\le e^{-v}`$ by $`C_1 b^{-1} e^{-v/3}`$, by comparing the supremum on the subset with the established lower bound. In any subarc of length between $`1/(2Lb)`$ and $`1/(Lb)`$ the relative measure is therefore at most $`\min(1,2C_1L e^{-v/3})`$. Integrating in $`v\ge0`$ bounds the average of $`\log^-|R_t|`$ by $`O(1+\log L)`$. [Nazarov, local estimate for exponential polynomials](https://www.mathnet.ru/eng/aa397).

For $`r=\exp(-1/(Lb))`$ the circle Poisson kernel at any chosen angle has supremum within an absolute factor of its infimum on every tile of these lengths, by its denominator $`(1-r)^2+4r\sin^2(\theta/2)`$. Partition the circle into such tiles and integrate. The outer polynomial $`R_o`$ with boundary modulus $`|R_t|`$ therefore satisfies $`\min_{|z|=r}|R_o(z)|\ge c L^{-H}`$ for fixed $`c,H>0`$. Indeed its log modulus is the Poisson extension of the integrable boundary logarithm, also for a boundary zero by the formula for each linear factor. Since $`\|R_oE\|_2\le C'`$, radial contraction followed by division gives $`\|E(rX)\|_2\le C'L^H/c`$. The factor $`r^{Lb}=e^{-1}`$ gives the required polynomial prefix bound.

When $`\kappa=0`$ it suffices to have a bound for each fixed $`L`$. Now take $`r=e^{-c/b}`$ for a fixed large $`c`$. On $`|z|=r`$ the factor $`1+tz^a`$ stays bounded away from zero, since $`r^a\to1`$ and $`|t_0|\ne1`$. The quotient $`(t+z^a)/(1+tz^a)`$ has modulus tending to one uniformly on this circle because its boundary modulus at $`|z^a|=1`$ is identically one. Hence $`|R_t(z)|`$ is bounded below there by a positive constant. Radial contraction again bounds $`\|E(rX)\|_2`$, enough on every indicated prefix. This argument also works when $`t_0=0`$ for polynomial residuals.

## Rigidity of the integral half-plane profile

Start with zero as the approximation to $`P`$. At a later stage subtract a finite sum of shifted fixed two-variable Laurent polynomials evaluated at $`x=X^a,y=X^b`$. If the residual is nonzero, take its first nonzero native index $`N`$ and shift it to zero to obtain $`E`$. The filtered residual has bounded energy $`C'`$ at this stage because the old finite polynomials have bounded length and the filter coefficients are bounded. For each fixed box in $`\mathbb Z^2`$ consider the residual coefficients at indices $`N+ia+jb`$ before shifting. These are distinct for large strides because the only relations are multiples of $`(b,-a)`$. The prefix estimates bound the integers on each fixed box. Extract coefficientwise limits $`F(i,j)`$ on all boxes. Then $`F(0,0)\ne0`$, and $`F(i,j)=0`$ for $`\kappa i+j<0`$. The array

```math
 W=(1+t_0x+d y(t_0+x))F
```

is square summable, by testing finite boxes of the filtered residual. If $`\kappa>0`$, the polynomial prefix bound gives at most polynomial growth in $`|i|+|j|`$ for all values of $`F`$. If $`\kappa=0`$, rows $`j<0`$ vanish, and each row $`j\ge0`$ is finitely supported. Indeed any finite subset of a fixed row in the limit lies below native offset $`(j+1)b`$ for large strides. The prefix bound controls the total squared norm on every such subset independently of its size.

We show that $`F`$ is finitely supported in both cases. Each nonempty row $`j`$ has a first occupied horizontal position $`m_j`$. For positive $`\kappa`$ this follows from the half-plane constraint. Set $`m_j=+\infty`$ for an empty row. Each change $`m_{j-1}\ne m_j`$ costs at least $`\min(1,|t_0|)^2`$ of squared norm in $`W`$, at horizontal position $`\min(m_{j-1},m_j)`$. At that position exactly one nonzero leading coefficient occurs with multiplier $`1`$ or $`dt_0`$. There are finitely many changes. All rows sufficiently far in the negative direction are empty, since a fixed finite front there would violate the half-plane when $`\kappa>0`$.

For positive $`\kappa`$ all individual rows are finite by induction from the first nonempty row. Given a finite preceding row, the current row $`u`$ has $`(1+t_0x)u\in\ell^2`$. If $`|t_0|<1`$ invert forward on the half-line. If $`|t_0|>1`$ invert backward. More explicitly for a polynomially growing sequence $`u`$ with input $`h_i=u_i+t_0u_{i-1}`$, iterate the recurrence from later indices; the remainder $`(-t_0)^{-k}u_{i+k}`$ tends to zero, and the backward geometric kernel is summable. Thus $`u\in\ell^2`$, and integral entries make its support finite. Finally an eventual constant finite front $`m`$ in the positive direction has $`F(m,j)+dt_0 F(m,j-1)\in\ell^2(j)`$. The same forward or backward inversion contradicts its being always a nonzero integer. For $`\kappa=0`$ and $`|t_0|>1`$ the polynomial growth required for this last backward inversion follows from the row recursion: on the bilateral horizontal line $`(1+t_0 x)^{-1}`$ is bounded on $`\ell^2`$, and $`(t_0+x)/(1+t_0x)`$ is unitary there. Starting from the zero rows, the row norms are $`O(\sqrt{1+j}\,\|W\|_2)`$ by Cauchy–Schwarz. This proves the finite support assertion.

Subtract this fixed $`F`$ at the new start, specialized at $`(X^a,X^b)`$. Its nonzero entries occur at or after $`N`$ for all large indices of the subsequence, since the corresponding residual integers have stabilized. The new approximation agrees with $`P`$ on each fixed box about this start. Any later first discrepancy escapes all fixed boxes about previous starts, after passage to a subsequence. Indeed a new finite pattern has bounded offsets in the $`(a,b)`$ lattice, so cannot affect an old bounded box from a start escaping it. Consequently the old filtered patterns vanish at each new start. There the original filtered coefficient is the nonzero integer first discrepancy. Distinct starts cost at least one each in the original energy, allowing at most $`\lfloor C^2\rfloor`$ starts. A stage at which the residual vanishes infinitely often gives exact equality on that subsequence. Otherwise the first discrepancy would continue beyond the energy budget. The finite sum representation bounds $`\ell(P)`$.

## The two degenerations

Suppose first $`t_0=0`$. Each new limiting array will have finite integral forcing $`A=(1+dxy)F`$. Its unique half-plane-supported solution is $`A/(1+dxy)`$, expanded forward in $`xy`$: the native limiting time increases by $`1+\kappa`$ at each step. Such a profile contributes a finite sum of translated rays of step $`a+b`$ to the approximating series. Its native coefficients are bounded uniformly, as each numerator monomial contributes at most once at any site. The old filtered output is therefore a bounded number of impulses plus an error bounded in coefficient supremum by $`O(|t|)`$, even after the last coefficient of $`P`$.

Here are the needed compactness and separation details. With a residual beginning at $`N`$, its filtered output on any fixed number of delay layers of length $`b`$ has bounded supremum. On that prefix invert the polynomial formally as

```math
 R_t^{-1}=\sum_{k\ge0}
 \left(-dX^b\,\frac{t+X^a}{1+tX^a}\right)^k(1+tX^a)^{-1}.
```

Only finitely many terms affect that prefix. Both power series in the formula have bounded Wiener norm (absolute coefficient sum), since $`t\to0`$. Thus the residual integers are bounded on each fixed box and yield a new $`F`$ after extraction. A ray from a new start reaching within fixed graph distance of an earlier start can have taken only boundedly many steps of size $`a+b`$: the new start is later in native order and the old box lies at native distance $`O(b)`$ from its center. Similarly specialization of a new profile on its own fixed box involves only boundedly many ray steps, so it matches that box exactly for all large indices. Induction now gives escape of the new starts from the old boxes. Old impulses vanish on each new fixed box and the old error is uniformly $`o(1)`$. It follows that $`(1+dxy)F`$ is square summable by the original output energy. This array is integral, so is the finite numerator asserted above. Its specialization at the mark emits no coefficients below $`N`$: the numerator is the stabilized local forcing of the residual, which vanishes there. Each new mark costs at least one in the limiting original energy. This proves bounded length after multiplication by $`1+dX^{a+b}`$.

Now let $`t\to s\in\{1,-1\}`$, from either direction. Write $`Q=(1+sX^a)P`$ and $`g=R_tP`$. We approximate $`Q`$ by finite sums $`Q_{\mathrm{old}}`$ of marked series of the form

```math
           X^N\,\frac{A(X^b)}{1+dsX^b},\qquad A\in\mathbb Z[Y].
```

The corresponding approximation for $`P`$ is $`P_{\mathrm{old}}=Q_{\mathrm{old}}/(1+sX^a)`$. Their respective residuals begin at the same discrepancy index $`M`$, with the same initial integer. The following estimate controls the effect of all earlier profiles including their long tails. The coefficients of $`1/((1+sX^a)(1+dsX^b))`$ at $`n\ge0`$ are the sum of $`(-s)^i(-ds)^j`$ over $`ai+bj=n`$, $`i,j\ge0`$. Consecutive solutions differ by $`(b,-a)`$. If their signs alternate the absolute value is at most one. Otherwise this sign character descends to $`\mathbb Z^2/\langle(b,-a)\rangle\simeq\mathbb Z`$, hence equals $`\chi^n`$ for $`\chi=\pm1`$. Counting $`i`$ in its unique residue class modulo $`b`$ shows that the coefficient is $`\chi^n(n/(ab)+O(1))`$ with an absolute error, uniformly in $`n,a,b`$. For zero extension replace $`n`$ by $`n_+=\max(n,0)`$ in the main term. Thus the output of the old approximation has the form

```math
 R_tP_{\mathrm{old}}=H+\text{a coefficient tail},\qquad
 H=(1+dsX^b)Q_{\mathrm{old}}.
```

Here $`H`$ has bounded length and a bounded number of impulses. Writing $`\epsilon=|t-s|`$, the tail is $`(t-s)(X^a+dX^b)P_{\mathrm{old}}`$. Its coefficient at $`n`$ equals $`\chi^n L(n)+O(\epsilon)`$ with a continuous piecewise linear $`L`$ of Lipschitz constant $`O(\epsilon/(ab))`$. In the alternating case take $`L=0`$. The constants depend only on the old numerator list. The function is zero before its first translated ramp. All old starts and numerator delays are nonnegative.

At the next discrepancy $`M`$ one has $`L(M)=o(1)`$. Indeed throughout all integer indices below $`M`$ the old output equals $`g`$, of norm at most $`C`$. Average on an interval of length tending to infinity ending just before $`M`$, with length times $`\epsilon/(ab)`$ tending to zero, omitting the boundedly many impulses. Zero extension is allowed across the origin. Cauchy–Schwarz and the Lipschitz estimate give the claim. Consequently, after shifting to $`M`$, the old tail is uniformly $`o(1)`$ up to $`Lb`$ for fixed $`L`$. On the whole nonnegative half-line its coefficients are bounded by $`o(1)+O(\epsilon n/(ab))`$. These bounds include all later indices even when $`M`$ is beyond the polynomial support.

We claim that for fixed $`L`$, uniformly at $`0\le n\le Lb`$ after shifting to $`M`$,

```math
 [(1+dsX^b)(Q-Q_{\mathrm{old}})]_{M+n}
                     =[g-H]_{M+n}+o(1).                              \tag{1}
```

Take a subsequence such that $`\epsilon b/a`$ stays bounded or tends to infinity. For the bounded case introduce the causal formal operators

```math
 D=\frac{1+sX^a}{1+tX^a},\qquad B=\frac{t+X^a}{1+tX^a}.
```

On any fixed prefix of length $`(L+1)b`$ their truncated Wiener norms are bounded. Indeed the coefficients of $`D-1`$ and $`B-s`$ other than the constant are bounded by $`O(\epsilon)|t|^{i-1}`$ at $`ia`$, and there are $`O(1+Lb/a)`$ terms with $`|t|^{Lb/a}=O_L(1)`$. Their truncated Euclidean norms tend to zero. On the shifted nonnegative residuals put $`g'=R_t(P-P_{\mathrm{old}})`$ and $`Q'=Q-Q_{\mathrm{old}}`$, shifting both by $`-M`$. On this prefix $`g'`$ is the sum of a bounded $`\ell^2`$ sequence (the restricted $`g-H`$) and an $`o(1)`$ sequence in coefficient supremum. The equation $`(1+dX^bB)Q'=Dg'`$ gives the same decomposition for $`Q'`$ because the inverse uses at most $`L+2`$ powers of the delay on the prefix, all of bounded truncated Wiener norm. Convolution with $`D-1`$ or $`B-s`$ now gives coefficient supremum $`o(1)`$, by Cauchy–Schwarz for the bounded-energy part and the Wiener bound for the other part. Subtracting the equations establishes (1).

In the case $`\epsilon b/a\to\infty`$ evaluate the same identities on $`r=e^{-c/b}`$, taking $`c=\log 32`$. Here $`r^a=1-O(a/b)=1-o(\epsilon)`$. Relative to the boundary $`|X|=1`$ one has $`|1-|t|r^a|\sim\epsilon`$. The bilateral Fourier series of $`1/(1+t r^a X^a)`$ is geometric, forward or backward according to the side of the unit circle. Its Wiener norm is $`1/|1-|t|r^a|`$, and its Euclidean norm is $`1/\sqrt{|1-t^2 r^{2a}|}`$. The identities $`D-1=(s-t)X^a/(1+tX^a)`$ and $`B-s=(t-s)(1-sX^a)/(1+tX^a)`$ show that each difference, evaluated at $`rX`$, has bounded Wiener norm and Euclidean norm $`O(\sqrt{\epsilon})`$. In particular $`\|B(rX)\|_{\mathrm{Wiener}}\le4`$ eventually. As $`r^b=1/32`$, the operator $`1+d(rX)^b B(rX)`$ has a bounded bilateral Wiener inverse. On this circle the shifted $`g'`$ has the same decomposition on the *entire* integer line. The main part is the damped tail of $`g-H`$ on nonnegative indices, and the old spline error there is bounded by $`r^n(o(1)+O(\epsilon n/(ab)))=o(1)`$ uniformly. Both parts are taken zero on negative indices. The residual series are analytic inside the unit disk since their old denominators are cyclotomic. Their evaluation on the smaller circle therefore agrees with the bilateral solution just constructed. Applying the same convolution estimates as above, and undoing the bounded damping factor $`r^{-n}\le e^{cL}`$ on the target prefix, proves (1).

To finish, take limits on the single line of positions $`M+jb`$, $`j\ge0`$. Formula (1) bounds the integer coefficients of the residual $`Q`$ at these positions by finite induction in $`j`$. On a subsequence their limits form an integer series $`F(Y)`$ with nonzero constant term. As before, each start escapes every fixed line neighborhood of every previous start. A subtracted series on a different residue class modulo $`b`$ cannot affect that line. On the same class, later starts separated by arbitrarily many positive $`b`$-steps cannot affect an earlier fixed neighborhood. On such neighborhoods the new series specializes without any collisions: it is a single forward line. Hence old impulses disappear at every fixed number of steps from the new start. By (1) the integer series $`A=(1+dsY)F`$ has squared norm at most $`C^2`$, so is a polynomial. Subtract the corresponding marked series from $`Q`$. Its first output in (1) is a nonzero integer in the limit of the original $`g`$ at that mark. Thus at most $`\lfloor C^2\rfloor`$ starts are possible, and on a further subsequence equality of the whole formal series is reached. Multiplying by $`1+dsX^b`$ proves the last row of the table.

## A general rectangle of four complex columns

Suppose $`P`$ is real and a coefficient vector on sites $`0,a,b,a+b`$, normalized in Euclidean norm, has bounded filtered energy. Passing to a real or imaginary part with no larger ratio of output to input norms yields a real filter $`V`$. For its reversal $`V^*(X)=X^{a+b}V(1/X)`$ one has $`\|V^*P\|_2=\|VP\|_2`$ by equality of boundary moduli. The symmetric and antisymmetric components are orthogonal in the four-dimensional coefficient space, and the parallelogram identity shows one nonzero component has no larger ratio. In this discussion the sites are distinct; coincident sites give a filter of smaller support when its polynomial coefficient norm is normalized. The chosen component has the form $`u(1+dX^{a+b})+v(X^a+dX^b)`$. On any subsequence on which its normalized outer coefficient $`|u|`$ stays bounded below, division by $`u`$ gives exactly the theorem. If $`u=0`$ the filter is binomial and the separate three-column theorem applies. A possible near-one sequence with a bounded-energy normalized rectangle must therefore have outer coefficients tending to zero relative to the inner pair in every such energy-bounded symmetry component. The next argument also restricts the stride ratios in this remaining limit. [Three-column theorem](three-convolution-columns-at-arbitrary-frequencies-near-measure-one.md).

## How close the two middle exponents must be

In the last case, put $`\eta=u/v\to0`$, $`c=b-a>0`$ and translate the inner coefficient to zero. The normalized Laurent filter with bounded output becomes

```math
 V=V_0+\eta(X^{-a}+dX^b),\qquad V_0=1+dX^c.
```

If $`\limsup |\eta|a/c<1/(e+e^{-1})`$, then $`\ell(V_0P)`$ is bounded on a subsequence. In particular any bounded-energy, near-one sequence of such normalized filters necessarily satisfies

```math
 \liminf\,\frac{a\,|u|}{(b-a)|v|}\ \ge\ \frac1{e+e^{-1}} .
```

This argument does not require coprime strides. Let $`r=\exp(-1/\max(a,c))`$ and $`J=(V-V_0)(rX)/V_0(rX)`$. Its Wiener norm is bounded by $`|\eta|(r^{-a}+r^b)/(1-r^c)`$. When $`a/c`$ stays bounded this tends to zero. When $`a/c\to\infty`$ it is at most $`(e+e^{-1}+o(1))|\eta|a/c`$. Passing to a subsequence, the hypothesis thus gives $`\|J\|_{\mathrm W}\le\theta<1`$. Its Euclidean norm is at most $`|\eta|(r^{-a}+r^b)/\sqrt{1-r^{2c}}=o(1)`$, using boundedness of $`|\eta|a/c`$. The multiplier $`V_0(rX)/V(rX)`$ has bounded Wiener norm, and its difference from one has Euclidean norm $`o(1)`$ by the Neumann series.

Approximate $`P`$ with finite sums of marked forward $`c`$-rays $`A(X^c)/(1+dX^c)`$. Their coefficients are bounded, their $`V_0`$-outputs consist of boundedly many impulses $`H`$, and the remaining part of their $`V`$-output has coefficient supremum $`O(|\eta|)`$. At the first discrepancy $`M`$, shift the residual to zero. Its $`V`$-output starts at $`-a`$. Damp this shifted output at $`r`$. The restricted original output minus $`H`$ on indices $`n\ge-a`$ has bounded Euclidean norm after damping, because $`r^{-a}\le e`$. The old error on those indices remains $`o(1)`$ in supremum. Set both parts zero on earlier indices. Multiplying by $`V_0(rX)/V(rX)`$ shows that the damped $`V_0`$-output of the residual differs from the damped original output minus $`H`$ there by $`o(1)`$ in supremum, by Cauchy–Schwarz on the bounded-energy part and the Wiener bound on the error. All series in this identity are convergent on the chosen circle. Undo the damping on $`[0,Lc]`$ for each fixed $`L`$. Thus along $`M+jc`$ the limiting integral profile has finite $`(1+dY)`$-difference, and each mark consumes at least one of the original output's squared norm. The single-line separation and stopping argument from (1) gives the claimed bounded length. This leaves the projective limit with comparable or larger $`|\eta|a/c`$ open.
