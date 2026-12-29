# The number of nonreal zeros on the diagonal

For $n\ge2$ write $C_n=\Gamma_{n,n}$ for the diagonal gamma polynomial
and $E_n=\Delta_{n,n}=\Gamma_{n,n}-\Gamma_{n,n-1}$ for its gamma
increment. We use [Jiahao Zhang's definitions](https://arxiv.org/html/2610.33037v1#S2.SS6).
Here the single index on $C_n$ distinguishes it from Zhang's two-index
Chow increment $C_{a,b}$.
Count zeros with multiplicity and write $\nu(P)$ for the number of nonreal
zeros of $P$. With the natural logarithm, put

```math
T=\sqrt{\frac{\log n}{n}},\qquad N=n\sqrt T=n^{3/4}(\log n)^{1/4}.
```

**Theorem.** As $n$ tends to infinity,

```math
\nu(C_n)\sim\nu(E_n)\sim\frac{2^{1/4}}{\pi}N.
```

In particular, both fail real-rootedness at every sufficiently large
diagonal size. The characteristic Chow polynomial $H_{(n,n)}$ has exactly
$2\nu(C_n)$ nonreal zeros. The estimates do not identify the first failing
index.

[Zixuan He’s Theorem 1](https://worldresearchstate.com/research/papers/WRS-P002245/v/1/paper.pdf#page=2) reports a nonreal zero of $C_{1200}$ and one of $\Delta_{3000,3001}$. The second example is off the diagonal. The [Zenodo deposit](https://zenodo.org/records/24797605) was removed on 18 December. [DataCite registered the announcement](https://api.datacite.org/dois/10.5281/zenodo.24797604) on 3 December 2026.
[Per Alexandersson's certificates](https://github.com/PerAlexandersson/RealRooted/issues/2970#issuecomment-8013047944)
report nonreal zeros of $C_{1096}$ and $E_{1103}$.
[Conjecture Desk](https://github.com/jmadeiros/conjecture-desk/blob/c17da0f3eed4cd8f15eeb0c96c295840925b6f50/zhang-2.14-counterexample/finder/COUNTEREXAMPLE.md)
reports a separate failure of interlacing at $(165,165)$.
Our starting point is [Zhang's diagonal series, equation (37)](https://arxiv.org/html/2610.33037v1#S2.SS6).
It gives a positive term and an oscillating term. Where the oscillating
term dominates, its sign changes give real zeros. Where the positive term
dominates, enough oscillation remains to give many critical points in an
interval with no zeros. Rolle's theorem then bounds how many real zeros
can lie elsewhere.

## 1. Exact integral

Throughout the proof $t>0$ and the polynomial argument is $s=-t$. Write

```math
r=\sqrt t,\quad R=1+t,\quad \theta=2\arctan r,\quad
y=\sin\theta=\frac{2r}{R},\quad
w=1-t+2ir\cos\phi,\quad W=1-t+2ir=R e^{i\theta}.
```

Use angle brackets for the average over $0\le\phi\le\pi$.
By [Laplace's integral for Legendre polynomials](https://dlmf.nist.gov/18.10.E5),
$\langle (w/R)^n\rangle=P_n(\cos\theta)$.
Let $u>0>v$ be the roots of $z^2-z-t=0$. With $C_0=1$,
equation (37) becomes

```math
\sum_{n\ge0} C_n(-t)Z^n
=\left(1+\frac{tZ}{1-Z-tZ^2}\right)
\left\langle\frac{1}{1-wZ}\right\rangle.
```

Indeed, the [Legendre generating function](https://dlmf.nist.gov/18.12.E11)
at $RZ$ gives the average as $((1-(1-t)Z)^2+4tZ^2)^{-1/2}$,
with constant term one.
Taking coefficients and using Zhang's equation (32) gives

```math
\begin{aligned}
C_n(-t)
&=\left\langle w^n+\frac{t}{u-v}
\left(u\frac{u^n-w^n}{u-w}-v\frac{v^n-w^n}{v-w}\right)\right\rangle,
\\ 2 E_n(-t)&=C_n(-t)-R C_{n-1}(-t)+t\frac{u^n-v^n}{u-v}.
\end{aligned}
```

The quotients in the first line stand for finite geometric sums, including
at $w=v$. In the second line we used symmetry and
$f_{n-1}(-t)=(u^n-v^n)/(u-v)$.

## 2. Two contributions and a uniform remainder

Fix $\epsilon>0$. All estimates in this section are uniform for

```math
\epsilon T\le t\le \frac1{\epsilon T}.
```

In particular $y\ge c_\epsilon\sqrt T$ for large $n$. Put

```math
D=\sqrt{(u-1+t)^2+4t},\qquad
A_C=\frac{tu}{(u-v)D},\qquad
A_E=\frac{t}{2(u-v)}\left(1-\frac{(u-1)^2}{D}\right),
```

and

```math
F_C(w)=\frac{(w-1)(w+t)}{(w-u)(w-v)},\qquad
F_E(w)=\frac{w-R}{2w}F_C(w).
```

For $J=C,E$, choose a continuous argument of $F_J(W)$ along
$0\lt \theta\lt \pi$. We show below that $F_J(W)$ never vanishes on
this interval and compute its normalized limits. Define the amplitude and phase

```math
B_J=\sqrt{\frac{2}{\pi n y}} \lvert F_J(W)\rvert,\qquad
\Psi_J=(n+1/2)\theta-\pi/4+\arg F_J(W).
```

We will prove

```math
\frac{J_n(-t)}{R^n}
=A_J\left(\frac uR\right)^n+B_J\big(\cos\Psi_J+o(1)\big).
```

**Separate the positive term.** In the integral for $C_n$, extract the
term with $u^n$ over the entire interval. Since $u>1-t$,
$\langle1/(u-w)\rangle=1/D$. This follows by pairing conjugate integrands
on the two half intervals and substituting $\tan\phi$ on the first half.
The result is $A_C u^n$. In $E_n$ this gives
$A_E u^n$ because $u-R=-(u-1)^2$. Both coefficients are positive since
$D>u-1+t>(u-1)^2$.

On the two end intervals $\lvert\cos\phi\rvert\ge1/2$, the coefficient
of $w^n$ in the first integral simplifies to

```math
1+\frac{tw}{(w-u)(w-v)}=F_C(w).
```

The second formula then gives $F_E(w)$. Terms with $v^n$ are negligible
here because $`\lvert v\rvert/R\le1/3`$. This follows from $`t=\lvert v\rvert(1+\lvert v\rvert)`$.
All prefactors are bounded by a fixed power of $n$ on the stated range,
since $\lvert w-u\rvert,\lvert w-v\rvert\ge r$ and $\lvert w\rvert\ge R/2$
on the end intervals.

On the middle interval, after extracting the $u^n$ term, keep the
$v$ quotient as a finite sum bounded by $n\max(\lvert w\rvert,\lvert v\rvert)^{n-1}$.
This avoids a spurious singularity at $t=2$, $\phi=\pi/2$.
We likewise retain the two separate indices $n$ and $n-1$ in the
formula for $E_n$ here. The expression $F_E(w)$ is used only on the
end intervals, so no division by $w$ occurs at $t=1$, $\phi=\pi/2$.
Since $\lvert u-w\rvert\ge t$ and

```math
\lvert w/R\rvert^2=1-y^2\sin^2\phi,
```

the middle contribution after division by $R^n$ is at most
$n^{O(1)}\exp(-cny^2)$ for some absolute $c>0$. The same estimates hold
for the terms of index $n-1$ used in $E_n$.

**Evaluate an end interval.** Set $m_C=1/\sqrt R$ and $m_E=r/R$.
On $1/2\le x=\cos\phi\le1$ the quotients $F_J(w)/m_J$ and their
$x$ derivatives are bounded uniformly for $0\lt r\lt \infty$.
As $r\to0$ the two quotients tend to $1$ and $ix$ respectively. As
$r\to\infty$ both tend to $-2ix$. To see smoothness up to both limits, use

```math
F_C(w)=\frac{(2ix-r)(1+2irx)}{w(2ix-r)-r},\qquad
\frac{F_E(w)}{m_E}=\frac{R(ix-r)}{w}F_C(w).
```

These formulas extend after cancelling powers of $1/r$ at infinity.
The resulting denominators at each limit are nonzero for $x\ge1/2$.
At $x=1$ the factors never vanish, so
$\lvert F_J(W)\rvert\asymp m_J$ and a continuous argument is bounded
independently of $t$.

Put $a=iy e^{-i\theta}$, with $\Re a=y^2$ and $\lvert a\rvert=y$.
Near the first endpoint, $0\le\phi\le\pi/3$,

```math
\frac{w}{W}=1-a(1-\cos\phi),\qquad
\left\lvert\frac{w}{W}-e^{-a\phi^2/2}\right\rvert\le C y\phi^4.
```

Both bases have absolute value at most $\exp(-c y^2\phi^2)$.
The difference after raising both bases to power $n$ is bounded by
$Cny\phi^4\exp(-c' n y^2\phi^2)$. Replacing $F_J(w)$ by $F_J(W)$
costs $O(m_J\phi^2)$ before the exponential weight. Integrating these
bounds gives an error at most

```math
O\left(m_J\left(ny(ny^2)^{-5/2}+(ny^2)^{-3/2}\right)\right)
=o\left(\frac{m_J}{\sqrt{ny}}\right).
```

Indeed, after division by $m_J/\sqrt{ny}$ the two terms are
$O(1/(ny^{7/2})+1/(ny^{5/2}))=o(1)$. Extending the Gaussian to infinity
adds an exponentially small tail. The [Gaussian integral](https://dlmf.nist.gov/5.9.E1)
with $\mu=2$, $\nu=1$ and $z=na/2$ is $\sqrt{\pi/(2na)}$,
using the square root with positive real part since $\Re a=y^2>0$.
As $\arg a=\pi/2-\theta$, the first endpoint contributes phase
$(n+1/2)\theta-\pi/4+\arg F_J(W)$.
The second endpoint is the
complex conjugate of the first. Including the factor $1/\pi$ from the
average gives exactly the amplitude and phase above. This proves the
uniform estimate.

## 3. The transition

Write $Q_J=A_J(u/R)^n/B_J$ and put $c_0=1/\sqrt8$.
As $t$ tends to zero,

```math
A_C\sim \frac{\sqrt t}{2},\qquad
A_E\sim \frac{t}{2},\qquad
\log(u/R)=-t^2+O(t^3).
```

Consequently $Q_J\asymp\sqrt n t^{3/4}(u/R)^n$ for either choice
of $J$ and small $t$. In particular, for fixed $c>0$,

```math
\log Q_J(cT)=(1/8-c^2)\log n+\tfrac38\log\log n+O(1).
```

We need the following uniform versions.

* For fixed $0\lt \epsilon\lt c\lt c_0$, $Q_J$ tends uniformly to infinity
  on $[\epsilon T,cT]$. The same expansion holds there with $c$ replaced
  by $t/T$. Also $Q_J=O(n^{1/8}(\log n)^{3/8})$ since $u/R\lt 1$.
* For fixed $c>c_0$, $Q_J$ tends uniformly to zero on
  $[cT,1/(\epsilon T)]$. Choose $\beta\lt 1$ with $\beta c^2>1/8$.
  Up to a sufficiently small fixed $t_0$, use
  $\log(u/R)\le-\beta t^2$. The function
  $\sqrt n t^{3/4}e^{-\beta nt^2}$ decreases from a value tending to zero
  at $cT$. For $t\ge t_0$ the ratio $u/R$ stays below a fixed
  constant less than one, whereas $A_J/B_J$ grows at most polynomially
  on our range.

For counting, take successive sample points where $\Psi_J$ is a multiple
of $\pi$. The argument of $F_J(W)$ is smooth with bounded derivative
as a function of $\theta$ on $[0,\pi]$, after division by $m_J$ as in
Section 2. Indeed $r=\tan(\theta/2)$ near zero and $1/r=\cot(\theta/2)$
near $\pi$ are smooth local coordinates. Thus the phase is increasing
for large $n$ and the sample count over a $t$ interval $[a,b]$ is

```math
\frac n\pi(\theta(b)-\theta(a))+O(1).
```

## 4. Counting zeros

**Upper bound on nonreal zeros.** Take $c>c_0$ and sample on
$[cT,1/(\epsilon T)]$. The polynomial alternates sign at these points.
Since $\theta(1/t)=\pi-\theta(t)$ and
$\theta(t)=2\sqrt t+O(t^{3/2})$ near zero, this gives at least

```math
n-\frac2\pi(\sqrt c+\sqrt\epsilon)N+o(N)
```

distinct real zeros. Both polynomials have degree $n-1$ by the
[support theorem](MIXED.md), giving the corresponding upper bound on
their nonreal zeros.

**Lower bound on nonreal zeros.** Fix $0\lt \epsilon\lt c\lt c_0$ and sample
on $I=[\epsilon T,cT]$. The polynomial is positive throughout $I$
by the estimate for $Q_J$. There are

```math
L=\frac2\pi(\sqrt c-\sqrt\epsilon)N+o(N)
```

sample points. We must compare values of the polynomial itself,
since the normalization by $R^n$ varies across the interval.

The positive contribution $P(t)=A_J(t)u(t)^n$ satisfies
$\lvert(\log P)'\rvert=O(1/t+n)$ on $I$ by its explicit formula.
Consecutive samples are separated by $O(\sqrt T/n)$ because
$\theta'(t)=1/(\sqrt t(1+t))$. Thus for consecutive samples $t_j,t_{j+1}$,

```math
\lvert P(t_{j+1})-P(t_j)\rvert
=O(\sqrt T)P(t_j)=o(R(t_j)^n B_J(t_j)).
```

The last equality uses $\sqrt T \sup_I Q_J=O(n^{-1/8}(\log n)^{5/8})$.
The deviations from $P$ at the two samples have opposite signs and
magnitudes $(1+o(1))R^n B_J$ at their respective points. The consecutive
differences of the polynomial values therefore alternate in sign.
By the [mean value theorem](https://openstax.org/books/calculus-volume-1/pages/4-4-the-mean-value-theorem)
the derivative takes alternating signs at $L-1$ successive interior points.
Continuity gives at least $L-2$ distinct derivative zeros in $I$.

If $m$ is the total real root count with multiplicity, the derivative
also has at least $m-2$ real zeros with multiplicity outside $I$.
Apply Rolle's theorem separately on the two sides, including the
multiplicity left at repeated roots. The derivative has degree $n-2$,
so $\nu(J_n)\ge L-3$.

Letting $\epsilon$ decrease to zero and $c$ approach $c_0$ from the
two sides gives the common constant
$2\sqrt{c_0}/\pi=2^{1/4}/\pi$.

Finally, $C_n$ has positive coefficients throughout its support, so all
its real roots are strictly negative. In
$H_{(n,n)}(z)=(1+z)^{2n-1}C_n(z/(1+z)^2)$ each negative root lifts
to two real roots and each nonreal root to two nonreal roots, preserving
multiplicities. Indeed, the quadratic $z-\alpha(1+z)^2$ for a root
$\alpha$ of $C_n$ has discriminant $1-4\alpha\ne0$ and takes the value
$-1$ at $z=-1$. For nonreal $\alpha$, a real solution would give
$\alpha=z/(1+z)^2$ real. Since $\deg C_n=n-1$, the remaining factor
is $1+z$. This proves the Chow count.

## Scope, checks and credit

This is a written proof. The [Lean file](MixedDifferences.lean) covers
the supports used in Section 4. It does not check the integral estimates
or the asymptotic root count.

Run `python3 -B verify_diagonal.py` in this directory. The
[check](verify_diagonal.py) compares both integral identities with
[incidence inversion](verify_mixed.py) for each $1\le n\le12$ and
$t=0,1,\ldots,12$, using integer arithmetic. By the
[beta integral](https://dlmf.nist.gov/5.12.E2),
$\langle\cos^{2j}\phi\rangle=4^{-j}\binom{2j}{j}$. Odd moments
vanish by symmetry, giving

```math
\left\langle w^n\right\rangle
=\sum_{2j\le n}\binom{n}{2j}\binom{2j}{j}(-t)^j(1-t)^{n-2j}.
```

Both sides of each comparison have degree at most $n$ in $t$, so the
thirteen evaluation points suffice for those sizes. The second part
of the check uses the [Legendre recurrence](https://dlmf.nist.gov/18.9.T1)
for the moments divided by $R^n$ and the quadratic denominator in
equation (37). The script checks this recurrence on the same finite
grid with rational arithmetic before using it numerically. It reports
floating-point residuals of the estimate in Section 2 at sample points
on both sides of the transition. These diagnostic values give no bound
on the remainder.

Clear1nsight directed this work using OpenAI Codex. We build on
Zhang's diagonal generating function and recurrence and on Cinna Davis's
[earlier investigation](https://github.com/1337isnot1337/solved-conjectures/issues/190#issuecomment-7059154719). The earlier counterexamples
above establish individual failures. A bounded search on 26 December 2026
for the paper identifier and title with diagonal, nonreal zeros,
asymptotics and gamma differences on arXiv, the web and GitHub found
no asymptotic count for these two sequences. See also the
[coefficient investigation](MIXED.md#sources-and-credit).
A separate Codex agent reviewed a preliminary version of this argument.
Independent human review remains pending.
