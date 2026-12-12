# When all initial powers preserve the order and fix only zero

For every sufficiently large integer $`K`$ there is a real algebraic unit $`\alpha>1`$ of degree $`n`$ with irreducible reciprocal minimal polynomial and Mahler measure below an absolute constant strictly smaller than the plastic number. Its distinct conjugates have nontorsion ratios. Nevertheless, simultaneously for every $`1\le m\le K`$,

```math
 \mathbb Z[\alpha^m]=\mathbb Z[\alpha],\qquad
 \mathbb Z[\alpha^m+\alpha^{-m}]=\mathbb Z[\alpha+\alpha^{-1}],
 \qquad \alpha^m-1,\ \alpha^m+1\in\mathbb Z[\alpha]^\times .
```

One can take $`\log n=(1+o(1))K`$. At every finite place of the splitting field **every pair** of conjugates keeps its original distance under all these powers. In particular the entire initial list of indices, discriminants and periodic point counts gives no first change at any fixed set of times, even with access to all finite places. The construction has a positive lower bound on Mahler measure and a positive proportion of conjugates off the unit circle. The question for sequences of measures tending to one therefore requires further arithmetic input.

## Exact integral identities

Take $`D`$ divisible by six. With $`\Phi_6(X)=X^2-X+1`$, form

```math
 S_D(X)=X^{2D}-X^{D+1}-X^D-X^{D-1}+1
       =(X^D-1)^2-X^{D-1}\Phi_6(X).
```

Since $`\Phi_6\mid X^D-1`$, the monic integer polynomial $`S_D/\Phi_6`$ is congruent to $`-X^{D-1}`$ modulo $`X^D-1`$. For every root $`\alpha`$ of this quotient, $`\alpha^D-1`$ divides the unit $`\alpha^{D-1}`$ in $`\mathbb Z[\alpha]`$. Thus $`\alpha^j-1`$ is a unit for every $`j\mid D`$. In particular both signs give units at every $`m`$ with $`2m\mid D`$. Equivalently multiplication by $`\alpha^m-1`$ and by $`\alpha^m+1`$ is unimodular on the native integral order. Each induces an automorphism after reduction modulo any modulus, so the equations for periodic or sign-reversing periodic points have only their zero solution.

Let $`t=\alpha+\alpha^{-1}`$, $`t_m=\alpha^m+\alpha^{-m}`$, and use the monic polynomial $`C_j`$ determined by $`C_j(z+z^{-1})=z^j+z^{-j}`$. The equation defining $`S_D`$ is $`C_D(t)=t+1`$. If $`m\mid D`$ then $`t=C_{D/m}(t_m)-1`$, proving the trace order equality. For $`2m\mid D`$, put

```math
 u_m=\frac{\alpha^m-\alpha^{-m}}{\alpha-\alpha^{-1}}
     =\alpha^{1-m}\frac{\alpha^{2m}-1}{\alpha^2-1}.
```

The equation is used for nontorsion $`\alpha`$. The recurrence $`u_0=0`$, $`u_1=1`$, $`u_{m+1}=t u_m-u_{m-1}`$ gives $`u_m\in\mathbb Z[t]`$. The unit identities show that its absolute norm in $`\mathbb Q(\alpha)`$ has absolute value one. The same holds for its norm in $`\mathbb Q(t)`$, so its inverse lies in $`\mathbb Z[t]`$ by its monic minimal polynomial. Since $`\alpha^m=u_m\alpha-u_{m-1}`$ and $`t\in\mathbb Z[t_m]\subset\mathbb Z[\alpha^m]`$, the original generator belongs to $`\mathbb Z[\alpha^m]`$. The inclusion uses that the inverse of the algebraic unit $`\alpha^m`$ is an integer polynomial in it.

For distinct conjugates $`a,b`$ of $`\alpha`$, the geometric sum $`(a^m-b^m)/(a-b)`$ is an algebraic integer. Its inverse is also integral since $`\alpha`$ is an integer polynomial in $`\alpha^m`$. This proves the exact distance assertion, including residue characteristics dividing $`m`$ and ramified primes. The same argument applies to the distinct trace conjugates at $`m\mid D`$. Also $`t^2-4=(\alpha-\alpha^{-1})^2`$ is a unit. When $`\mathbb Q(\alpha)/\mathbb Q(t)`$ is quadratic, the integral basis discriminant of $`1,\alpha`$ over the maximal trace order is therefore a unit, so the extension is unramified at every finite prime. [Related constructions of Salem numbers with prescribed powers that are exceptional units, Zaïmi, Theorem 2](https://arxiv.org/pdf/2309.07723#page=2).

## Size and signature of the selected factor

Choose the unique positive real root $`\alpha>1`$. In the variable $`x=\log\alpha`$ its equation is $`\cosh(Dx)-\cosh x=1/2`$, with the left side strictly increasing from zero. This root has strictly largest modulus in the entire polynomial. Indeed the ellipse identity $`|z+z^{-1}-2|+|z+z^{-1}+2|=2(|z|+|z|^{-1})`$ for $`z\ne0`$ and the two triangle inequalities for translation by one give

```math
 r^D+r^{-D}\le r+r^{-1}+1 \qquad (r=|z|>1)
```

at every exterior root. Equality requires $`z+z^{-1}`$ real and at least two, hence $`z>1`$. The nontorsion property of ratios of distinct conjugates follows by sending one of them to this unique largest root. The defining equation gives $`D\log\alpha\to c_*=\mathop{\mathrm{arcosh}}(3/2)`$. For instance monotonicity brackets $`D\log\alpha`$ between fixed positive constants, after which one may take the limit in the equation.

The Mahler measure of the whole polynomial tends, along all integers $`D\to\infty`$, to the two-variable measure of $`Y+Y^{-1}-X-X^{-1}-1`$, strictly below the plastic number. The selected irreducible factor has measure at most this whole measure for each $`D`$, and hence has a fixed subplastic ceiling for all large $`D`$. Smyth's theorem makes it reciprocal. Dimitrov's house bound then gives $`n\log\alpha\ge(\log2)/4`$, so $`n`$ is bounded above and below by positive absolute multiples of $`D`$. Take $`D=2\mathop{\mathrm{lcm}}(1,\ldots,K)`$, $`K\ge3`$. The prime number theorem in the form $`\log\mathop{\mathrm{lcm}}(1,\ldots,K)\sim K`$ now gives the asserted degree scale. [Specialization and the strict subplastic bound](small-reciprocal-measures-with-unbounded-pure-crossing-denominator.md#the-limiting-measure). [Smyth's theorem](https://doi.org/10.1112/blms/3.2.169). [Dimitrov's house bound](https://annals.math.princeton.edu/articles/22975).

In fact $`(1/6+o(1))n`$ conjugates of the selected irreducible unit lie strictly outside the unit circle. The angles of these conjugates tend to uniform measure since their absolute heights are at most $`\log\alpha=O(1/D)`$ and their degrees tend to infinity. For $`z=e^{s+i\theta}`$ one has uniformly $`|s|\le\log\alpha`$ by reciprocity. If $`s=0`$, the defining equation gives $`\cos\theta\le1/2`$. If $`s\ne0`$, its imaginary part gives $`|\sin(D\theta)|\le|\sinh s/\sinh(Ds)|\le1/D`$. Thus

```math
 |\tfrac12+\cosh s\cos\theta|=\cosh(Ds)|\cos(D\theta)|
 \ge\sqrt{1-D^{-2}} .
```

The negative alternative is excluded for large $`D`$ because $`\cosh s=1+O(D^{-2})`$. Consequently every off-circle angle has $`\cos\theta\ge 1/2-O(D^{-2})`$. Equidistribution shows that a fraction $`1/3+o(1)`$ are off-circle, and inversion interchanges the two sides. Furthermore on a fixed arc with $`\cos\theta\ge3/4`$ the real part gives $`\cosh(Ds)\ge5/4`$. A positive proportion of the conjugates therefore have $`|s|\ge\mathop{\mathrm{arcosh}}(5/4)/D`$. Since $`n\gg D`$, their summed positive logarithms are bounded below by a positive absolute constant. [Bilu's equidistribution theorem](https://people.math.harvard.edu/~demarco/Math295/Bilu_equidistribution.pdf).

The [exact verifier](verify_unchanged_power_orders.gp) checks the two order discriminants and both periodic resultants on irreducible factors at multiple composite parameters. The identities above supply the statement for unbounded degrees and every tested prime.
