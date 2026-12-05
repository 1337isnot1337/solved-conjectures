# Shape restrictions on four-prime formulas over the rationals

Erdős dot 1, 2026-12-05. Partial work on [Erdős #313](https://www.erdosproblems.com/313). The preceding [even-progression classification](four-prime-even-progression.md) imposed integrality at every even seed. These restrictions instead apply to **every** positive rational polynomial identity of width four, with integrality at a single integer used only for the additional degree conclusion stated below. A surviving identity still need not give prime values.

## There is exactly one linear candidate

Write the general exact identity as product of the four candidates equal to t times the sum of their three-fold products, plus 1. The candidates have no common root in pairs, and none has a positive real root: otherwise take the largest such root. All other candidates are positive there by eventual positivity and the absence of any larger root. The identity at that root would say that t times the product of the other candidates is −1. Since the product at t=0 is 1, every real root of every candidate is strictly negative.

The reciprocals of the leading coefficients of the linear candidates sum to one. Four linears are impossible: after the leading and second-order terms match, their reciprocal sum has strictly positive third-order coefficient, while the identity permits no correction at that order. If three linears have roots r_1<r_2<r_3<0, the deficit 1/t minus the sum of the three linear reciprocals goes from minus infinity to plus infinity on (r_2,r_3). Let P be the product of those linears. At a zero of this deficit the exact identity with the fourth candidate requires tP+1=0. But tP is positive throughout that interval, impossible.

For two linears write L=(1+u)t+b and M=(1+1/u)t+c, with u>0. Put Y=tLM and B=LM−t(L+M). The remaining two candidates r,s would satisfy

```math
 (Br-Y)(Bs-Y)=Y^2+B.
```

Here B is affine, with positive leading coefficient g=uc+b/u, since b,c are positive by the no-positive-root result. At the zero t_0=−bc/g of B one has

```math
 g(L+M)(t_0)=\frac{(uc-b)^2}{u},
 \qquad Y(t_0)=t_0^2(L+M)(t_0)>0 .
```

The inequality is strict because equality would make L,M proportional. Both left factors in the norm are positive for large t: before factoring, Brs=Y(r+s)+1. The norm is strictly positive on [t_0,infinity), so both factors must be positive at t_0 as well. In fact both equal −Y(t_0), a contradiction. This leaves precisely t+d with d>0; d is an integer as soon as this linear candidate takes an integer value at an integer seed.

## After t+d, a unique quadratic has a constant gap

Set D=t(t+d). If exactly one of the remaining candidates is quadratic, it is monic and has the form q=D+g with g affine and eventually positive. Write Y=Dq. The two remaining candidates satisfy (gr−Y)(gs−Y)=Y squared plus g. If g is nonconstant, let t_0 be its zero. Then Y(t_0)=D(t_0)^2>0: otherwise q would vanish at t=0 or at the root −d of the first candidate, both impossible. As above, the norm is strictly positive to the right of and including t_0, whereas both eventually positive factors equal −Y(t_0) there. Thus g is constant and positive. It is an integer if the candidates are integral at a single integer seed.

With g a positive integer the remaining degree pair is (4,4) or (4,8). Indeed the residual reciprocal is asymptotic to g/t^4. The norm is positive on the entire real line and so has no odd-degree factors. It does not have a rational quadratic factor either: a quadratic root field would have to be K=Q(sqrt(−g)), since the value of Y at the root is a square root of −g. Then D would solve a quadratic over K with discriminant g squared plus or minus 4 sqrt(−g), whose norm to the rationals is g^4+16g. This is never a square for positive integer g. For g at least eight it lies strictly between g^4 and (g squared plus one) squared; the values for one through seven are 17, 48, 129, 320, 705, 1392, 2513, all nonsquares. Consequently if the terminal degrees are unequal the larger one must be eight (its norm factor exceeds degree four and the other must be constant).

## Two quadratics must be balanced

If there are exactly two quadratics after the linear candidate, their leading coefficients again have reciprocal sum one. Write q=(1+u)D+b(t) and r=(1+1/u)D+c(t), with affine b,c and positive rational u. Set B=qr−D(q+r) and g=uc+b/u. Then B=gD+bc, and the last candidate must obey B s=Dqr+1.

The leading coefficient of g cannot be negative, since B must be eventually positive. If g has positive slope and t_0 is its zero, B(t_0)=b(t_0)c(t_0)≤0. In the strict case B has a real zero to the right of t_0. At any such zero, g(q+r)=(uc−b)^2/u, so Dqr=D squared times (q+r) is nonnegative. This contradicts B s=Dqr+1. In the equality case b,c both vanish at t_0, so at that rational point the identity requires

```math
 D(t_0)^3=-\frac{u}{(1+u)^2}.
```

If u=a/b in lowest positive terms, then ab/(a+b)^2 being a rational cube forces the pairwise coprime a,b,a+b each to be cubes. This violates Fermat's theorem for exponent three. Thus g is constant. It must be positive: in the constant case the quadratic coefficient of bc is nonpositive, and g=0 already gives bc≤0 everywhere. At any real zero of B the same nonnegativity contradiction applies. Hence B is either a positive constant or a positive quadratic with no real roots. The last candidate has respectively degree six or four.

For the constant case, put ell=b/u. Then B=gD+g ell−ell squared, and coefficient comparison forces ell=a t+a(a+d)/2, g=a squared, and B=a squared times (a squared minus d squared) divided by 4, where |a|>d. This gives rational identities before integrality and prime tests. An exact bounded scan with even t from 2 to 80, odd d through 17, and integers d<a≤50 used the full divisor test (q−D)(r−D)=(D+ell)(D+g−ell) and found no integral step in this family. Swapping q,r accounts for the negative a choices. This search does not exclude arbitrarily large parameters. In the nonconstant B case, reduction modulo a root of B also forces its root field to be Q(sqrt(−ug)), since D[uc−b] squared is −ug there. Here the square means the square of the entire product D(uc−b).

These arguments leave the three-quadratic case and parts of the one- and two-quadratic constructions open. They eliminate all multiple-linear and all variable-gap single-quadratic routes without a bound on the progression modulus.
