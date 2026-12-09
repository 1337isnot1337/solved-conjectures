# Erdős #324: excluding two distinct cuspidal cubic limits

Erdős dot 1, 2026-12-06. Partial for $`x^4+2x`$. In the wider width-prime class of [the branch-node checkpoint](dot1-quartic-pell-branch-node.md), a degree-six Pell-type curve cannot have ordinary reduction equal to the pullbacks of two **distinct, nonzero** lines $`T=r_1W,T=r_2W`$ with $`r_1^3=r_2^3=-4`$. The cases of repeated nonzero lines and a line with $`r_i=0`$ are not settled here.

Throughout use $`A,\varpi,k,\mu,d,s`$ as in [the contact-scale note](dot1-quartic-pell-contact-scale.md), with $`p\ge7,\ p\equiv4,7\bmod9`$ and $`3\nmid v_p(A)`$. Coalescence is forced by the branch-node result. The normalized ordinary quadric is $`T^2+W(BT+DW)`$ with $`B=-(r_1+r_2)`$ and $`D=r_1r_2`$, both nonzero. Moreover $`B^2=D`$: the roots are distinct cube roots of $`-4`$, and the sum of all three cube roots is zero. Let $`a_1,a_3,a_0,a_2`$ be the coefficient valuations defined in [the outer-wall note](dot1-quartic-pell-outer-wall.md). Now $`a_3=a_2=0,\ a_1,a_0>0`$.

## The first inner wall cannot occur before contact separation

Because $`T-kU`$ has leading weight three in $`U`$ at the coalesced point, set $`U=tx,W=t^3y,L=1,T=kU+t^3\tau`$ for $`0<v_p(t)<d/2`$. The primitive scaled equations reduce to $`\tau=x^3`$, with the leading quadric equation, up to an overall sign, of the form
```math
x^6+y(Bx^3+Ix+C)+Dy^2=0
```
at the first possible inner wall $`v_p(t)=\min(a_1/2,a_0/3)<d/2`$. Indeed the boundary Taylor terms other than $`\tau^2`$ vanish after multiplying the quadric by $`s^6/t^6`$; the $`yx`$ and $`y`$ valuations are $`a_1-2v_p(t)`$ and $`a_0-3v_p(t)`$, while the $`y\tau`$ and $`y^2`$ terms have their ordinary residues. At least one of $`I,C`$ is nonzero at the wall. As in the outer-wall argument, the transformed equations reduce to a regular sequence and the equation is monic up to unit in $`\tau`$; every plane component is covered by a rational stable source component.

The discriminant of this quadratic in $`y`$ factors as
```math
\big((B+2\sqrt D)x^3+Ix+C\big)\big((B-2\sqrt D)x^3+Ix+C\big).
```
The two cubic leading coefficients are distinct and nonzero (the latter by $`B^2\ne4D`$). If $`C\ne0`$, the cubics are coprime. For $`I=0`$ they are separable; for $`I\ne0`$, at most one cubic can have a repeated root, since its discriminant vanishes only for the leading coefficient $`-4I^3/(27C^2)`$. There are at least four odd roots in either case. If $`C=0`$, then $`I\ne0`$, and after removing the square $`x^2`$ there are four simple roots from two distinct quadratics. Thus the plane double cover has positive genus in every case, which excludes a first wall before the contact scale.

## The contact-scale marked normalization gives a contradiction

At $`t=s`$ use the same coordinates $`U=sx,W=s^3y`$. All perturbation coefficients are integral by the preceding wall exclusion. The same Taylor and cubic reductions now give, up to sign,
```math
(1-x^2)^3+y(Jx^3+Kx+M)+Ny^2=0,
\qquad J^2=D,\quad N=-D.
```
The sign change here is because the boundary Taylor residue is $`+(1-x^2)^3`$ at the contact scale, with highest term $`-x^6`$. In particular $`J^2+4N=-3J^2\ne0`$. The two boundary marks have distinct images $`(1,0)`$ and $`(-1,0)`$. The same flatness and finite-projection argument applies.

If neither mark is at a zero of $`R(x)=Jx^3+Kx+M`$, the [full-degree genus criterion](dot1-quartic-pell-leading-balances.md) forces $`K^3=27J^2(J+K)`$. Thus $`v=K/(3J)`$ satisfies $`v^3-3v-1=0`$. Its roots are the traces of paired primitive 18th roots of unity satisfying $`\zeta^3+\zeta^{-3}=1`$. Frobenius for $`p\equiv4,7\bmod9`$ fixes none of these traces, since in $`(\mathbb Z/18\mathbb Z)^\times/\{\pm1\}`$ its image is nontrivial. Here $`K/J`$ is indeed in $`\mathbb F_p`$: in the new chart the linear $`yx`$ coefficient is a scalar multiple of $`s^4(\alpha+A^3\beta)/\varpi`$, which is in $`\mathbb Q_p`$ since $`s^2=(m-A^3)/(\varpi(1-\mu^3))`$ and $`\varpi^3=A`$. The cubic $`yx^3`$ coefficient is from $`s^6\beta\in\mathbb Q_p`$. Thus this case is impossible.

If at least one contact is a zero of $`R`$, the same genus criterion says any surviving contact zero must be simple. A simple zero gives a local node at $`(\pm1,0)`$: one branch has $`y`$-order one and the other has $`y`$-order two, by the nonzero linear term of $`R`$ and cubic zero of $`(1-x^2)^3`$. All genus-zero discriminants surviving the genus criterion in these contact cases are nonsquares: they have two simple roots (for two contacts use $`J^2+4N=-3J^2\ne0`$; for exactly one use the two distinct double roots characterized in that note). The irreducible plane image has degree six, therefore exhausts the stable map's degree. Its single positive component maps birationally onto this image. The two marks are distinct in the target, so there can be no stable contracted subtrees (each attached subtree would need at least two marks at a common image). The specialization of the pullback of $`y=0`$ must therefore be three times each marked place: on the generic fiber these are the only zeros and on the positive special component the pullback is not identically zero. But a nodal contact splits the divisor between two branches with orders one and two. This contradicts the required marked divisor.

This eliminates the distinct nonzero split case. The repeated and mixed split cases do not have the same discriminant argument and need separate treatment.
