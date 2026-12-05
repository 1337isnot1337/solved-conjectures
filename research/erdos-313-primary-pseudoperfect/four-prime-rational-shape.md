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

## After t+d, a unique quadratic has a constant normalized gap

For a general first gap d write D=t(t+d) and S=D/d. The exact remaining identity is **qrs=S(qr+qs+rs)+1/d**; the factor d matters unless d=1. If exactly one remaining candidate is quadratic, its leading coefficient is 1/d and it has the form q=S+g with g affine and eventually positive. Write Y=S q. The two remaining candidates satisfy (gr−Y)(gs−Y)=Y squared plus g/d. If g is nonconstant, let t_0 be its zero. Then Y(t_0)=S(t_0)^2>0: otherwise q would vanish at t=0 or at the root −d of the first candidate, both impossible. The norm is strictly positive to the right of and including t_0, whereas both eventually positive factors equal −Y(t_0) there. Thus g is constant and positive. If the candidates are integral at an integer seed, h=dg is a positive integer.

The terminal degree pair is (4,4), (4,6), or (4,8): the residual reciprocal has order t to the minus fourth power, and the norm is strictly positive on the entire real line, so has no odd-degree real factors. If the larger degree is six, there is a rational quadratic factor. A root field of that factor must be K=Q(sqrt(−g/d)), since Y at the root is a square root of −g/d. Then S would solve a quadratic over K with discriminant g squared plus or minus 4 sqrt(−g/d). Its norm to the rationals is g^4+16g/d. Therefore (4,6) requires h^4+16hd^2 to be a square. In particular it is impossible at d=1: for h at least eight the expression lies strictly between h^4 and (h squared plus one) squared; the smaller cases are 17, 48, 129, 320, 705, 1392, 2513.

## Two quadratics must be balanced

If there are exactly two quadratics after the linear candidate, write q=(1+u)S+b(t) and r=(1+1/u)S+c(t), with affine b,c and positive rational u. This uses the leading reciprocal sum at the scale S. Set B=qr−S(q+r) and g=uc+b/u. Then B=gS+bc, and the last candidate must obey B s=Sqr+1/d.

The leading coefficient of g cannot be negative, since B must be eventually positive. If g has positive slope and t_0 is its zero, B(t_0)=b(t_0)c(t_0)≤0. In the strict case B has a real zero to the right of t_0. In the equality case b,c both vanish at t_0, so the identity requires S(t_0)^3=−u/(d(1+u)^2), in particular S(t_0)<0. The derivative B'(t_0)=g'(t_0)S(t_0) is then negative, again giving a further real zero to the right since B is eventually positive. At such a zero g>0 and g(q+r)=(uc−b)^2/u, so Sqr=S squared times (q+r) is nonnegative. This contradicts B s=Sqr+1/d. Thus g is constant. It must be positive: in the constant case the quadratic coefficient of bc is nonpositive, and g=0 already gives bc≤0 everywhere. At any real zero of B the same nonnegativity contradiction applies. Hence B is either a positive constant or a positive quadratic with no real roots. The last candidate has respectively degree six or four.

For the constant case, put ell=b/u. Then B=gS+g ell−ell squared, and coefficient comparison forces ell=a t+d a(a+1)/2, g=d a squared, and B=d squared times a squared times (a squared minus one) divided by 4, where |a|>1. This gives rational identities before integrality and prime tests. For a nonconstant B, reduction at a root forces its root field to be Q(sqrt(−ug/d)), since the square of S(uc−b) is −ug/d there.

**Correction, 2026-12-05:** The initial version after the first candidate omitted the factor d in the residual and so only gave the stated normalization for d=1. The derivations above restore the general normalization. The exactly-one-linear proof was unaffected. See the [symmetric two-quadratic obstruction](four-prime-balanced-symmetry.md) for a further consequence of the corrected equations.
