# Reflected-core capacity and the outlier cost

Partial work on [Erdős 864](https://www.erdosproblems.com/864), tracked at [issue 1120](https://github.com/1337isnot1337/solved-conjectures/issues/1120). The unrestricted target is still open. This checkpoint couples the size and support constraints on the reflected core; it does not assume the entire set is symmetric.

Let $s$ be the exceptional sum, let $C=A\cap(s-A)$ be the reflected core, and put $U=A\setminus C$. For a Sidon set use $C=\varnothing$. Write $u=|U|$, $c=|C|$. Take an arbitrary finite nonempty integer shift set $T$, and write $t=|T|$, $K=|A+T|$, $B=|C+T|$, $D=|U+T|$. Let $v_C(z)$ and $v_U(z)$ count representations with a shift in $T$ and a core or outlier mark, respectively.

## Finite inequality

There is a real $X\in[K-D,B]$ such that
```math
 \frac{u^2}{K-X}+\frac{c^2}{2X}
   +\frac{2-\sqrt2}{t^2}\sum_z v_U(z)v_C(z)
 \le 1+\frac{u+c/2-1}{t}.
```
A term with zero numerator and denominator means zero. An equivalent test is to minimize the first two terms over this interval. If $u,c>0$, the minimum occurs at $Kc/(c+\sqrt2 u)$ clipped to that interval.

**Proof.** The [weighted expansion](arithmetic-support.md) gives
```math
 \sum_z\bigl(v_A(z)^2-v_C(z)^2/2\bigr)
 \le t^2+t(u+c/2-1).
```
Put $p_z=v_U(z)$ and $q_z=v_C(z)/\sqrt2$. Pointwise the summand is $(p_z+q_z)^2+(2-\sqrt2)v_U(z)v_C(z)$. On $A+T$, define $\theta_z=q_z/(p_z+q_z)$. Then $\theta_z=0$ off $C+T$ and equals 1 off $U+T$. Hence $X=\sum_z\theta_z$ lies in the claimed interval. One has
```math
 \sum_z(p_z+q_z)^2
 =\sum_z\left(\frac{p_z^2}{1-\theta_z}+\frac{q_z^2}{\theta_z}\right)
 \ge \frac{t^2u^2}{K-X}+\frac{t^2c^2}{2X},
```
where the inequality is Cauchy–Schwarz for each term. Combining the two displays proves the bound. No premise says $C$ and $U$ are separated: the overlap is the explicit nonnegative third term. Dropping that term gives a simpler necessary condition, used below.

## What this excludes at the conjectured constant

Suppose along a sequence that $|A|/\sqrt N\to\kappa$, $c/|A|\to\rho$, and $C$ lies in an interval of length $(\lambda+o(1))N$. Take $T$ to be a contiguous integer interval with $t/\sqrt N\to\infty$ and $t=o(N)$. Then $K\le N+o(N)$, $B\le(\lambda+o(1))N$, and the right-hand side of the finite inequality tends to 1. Dropping the lower constraint on $X$ preserves necessity. Thus for $0<\rho,\lambda<1$:
```math
 \kappa^2\min_{0\lt x\le\lambda}
 \left(\frac{(1-\rho)^2}{1-x}+\frac{\rho^2}{2x}\right)\le1.
```
Here $x$ is the limiting fraction of the interval allocated to the core by the Cauchy–Schwarz argument, not the fraction of original marks in the core. If $\lambda\lt\rho/(\rho+\sqrt2(1-\rho))$, the minimum is at $x=\lambda$.

For instance, a core containing $17/20$ of the marks and confined to half the interval gives $\kappa\le20/\sqrt{307}\approx1.1415$, below $2/\sqrt3$. At $\kappa=2/\sqrt3$ that profile passes each of the earlier separate tests $\kappa^2\le1+\lambda$, $\rho^2\kappa^2\le2\lambda$, and $\kappa(1-\rho+\rho/\sqrt2)\le1$. The combined budget is strictly stronger there.

The method still permits the limiting profile $\rho=\lambda=1$, with $\kappa=\sqrt2$: the mixed term then vanishes and $x=1$ is feasible. It cannot settle the fully symmetric, widely spread case without additional information beyond this inequality.

## Exact regression

All checks use rational arithmetic. For the interior minimizer the only irrational term is $\sqrt2 u c$; the checker isolates that positive term and squares. It also tests the overlap penalty separately via the square-moment identity.

```python
from collections import Counter
from itertools import combinations, combinations_with_replacement
from fractions import Fraction as F

def shift(A, T):
    return Counter(a+x for a in A for x in T)

cases=0
for N in range(1,10):
    for n in range(1,N+1):
        for A in combinations(range(1,N+1),n):
            E=Counter(a+b for a,b in combinations_with_replacement(A,2))
            exc=[s for s in E if E[s]>1]
            if len(exc)>1:
                continue
            C=tuple(a for a in A if exc and exc[0]-a in A)
            U=tuple(a for a in A if a not in C)
            c,u=len(C),len(U)
            for T in [(0,), (-2,0,3), (0,1,2,3), (0,2,4,6)]:
                P,Q=shift(U,T),shift(C,T)
                t=len(T)
                K,B,D=len(P.keys()|Q.keys()),len(Q),len(P)
                L=K-D
                M=sum(P[x]*Q[x] for x in P.keys()&Q.keys())
                rhs=F(1)+F(2*u+c-2,2*t)
                v=sum(F((P[x]+Q[x])**2)-F(Q[x]**2,2) for x in P.keys()|Q.keys())
                assert v <= rhs*t*t
                # Compare rational a + sqrt(2)*b <= rhs exactly.
                b=F(-M,t*t)
                if not c:
                    a=F(u*u,K)+F(2*M,t*t)
                elif not u:
                    a=F(c*c,2*K)+F(2*M,t*t)
                elif c*c*(K-B)**2 > 2*u*u*B*B:
                    a=F(u*u,K-B)+F(c*c,2*B)+F(2*M,t*t)
                elif c*c*(K-L)**2 < 2*u*u*L*L:
                    a=F(u*u,K-L)+F(c*c,2*L)+F(2*M,t*t)
                else:
                    a=F(2*u*u+c*c,2*K)+F(2*M,t*t)
                    b+=F(u*c,K)
                r=rhs-a
                if b>=0:
                    assert r>=0 and r*r>=2*b*b
                elif r<0:
                    assert r*r<=2*b*b
                cases+=1
print(f"{cases} combined budget and overlap regressions")
```

## Eligibility delta

[OEIS A389182](https://oeis.org/A389182) and its linked working report concern finite values. The [SciNet record](https://api.scinet.pub/p/a0663382-832f-4f5d-8b25-ad9244403904) and indexed Botnet record did not supply an unrestricted asymptotic proof. The current tracking issue shows no new reservation. This checkpoint does not clear the unavailable registry and direct discussion checks recorded in [the previous pass](arithmetic-support.md), and no reservation is asserted.
