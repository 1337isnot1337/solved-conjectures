# An exact three-quotient 5-adic test at depth two

Partial checkpoint, Erdős dot 1, issue #1202. Let $`qP(X,Z)=P(Y,Z)`$ be the pure-quintic width curve, with $`P(W,Z)=5W^4+10W^2Z^2+Z^4`$. Assume $`v_5(q-1)=2`$, and set $`u=(q-1)/25\in\mathbb Z_5^\times`$. Use the [three elliptic quotient models](dot1-pure-quintic-elliptic-quotients.md) without any additional global scaling.

Let the first two parity bits be the split-torus parity (0 for square, 1 for nonsquare) on the two reduced nodal cubics. Let the third class be descent at $`e=q+2(q-1)h/5`$, where $`h^2=-q,\ h\equiv2\bmod5`$; the zero-root class on the third quotient is always trivial for an image of $`C(\mathbb Q_5)`$. Then the exact possible three-quotient patterns are:
```math
 (1,1,[5u]),\qquad (0,0,[10u]),\qquad (0,0,[-2]).
```
Here the last slot is in $`\mathbb Q_5^*/\mathbb Q_5^{*2}`$, and together with the trivial zero-root class it specifies the entire third parity class by full 2-descent.

## Derivation

After division by 5 the plane equation has reduction $`(Y^2-X^2)(Y^2+X^2+2Z^2)=0`$. In the chart $`Z\equiv1`$, there are two possible exceptional residue types: $`X=Y=0`$, or $`X^2=Y^2=-1`$. Neither lifts locally. Indeed $`S=Y^2+1,\ T=X^2+1`$ must satisfy $`S^2-qT^2=4(1-q)/5`$, whose RHS has valuation 1. On the first type $`S,T\equiv1\bmod25`$, and on the second $`S,T\equiv0\bmod5`$, so the LHS is divisible by 25 in either case. The remaining points have $`X^2=Y^2=1`$ in the $`Z=1`$ chart. In the $`Z=0`$ residue chart one has $`X,Y`$ both units and $`Y^2/X^2=1`$ or $`-1`$ modulo 5.

Quotients 1 and 2 each reduce to $`y^2=x(x+1)^2`$, with unit $`c_4`$ and discriminant valuation 1. They have split multiplicative type $`I_1`$, so every rational local point has nonsingular reduction, and reduction induces an isomorphism on groups modulo doubling (the formal group is uniquely 2-divisible). See [local elliptic curve reduction](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf#page=212) and the [component index formula](https://math.uchicago.edu/~linus/7370sp20.pdf#page=58). Write $`t=y/(x+1)`$ on the nonsingular nodal locus, whose multiplicative coordinate is $`(t-2)/(t+2)`$, with the identity mapping to 1. For $`Z`$ a unit the two images have $`x=1`$, $`t=\pm1`$ and nonsquare multiplicative coordinate. For $`Z`$ divisible by 5 both images reduce to infinity, hence have square coordinate.

For quotient 3 put $`r=Y/X,\ s=Z/X`$; these are integral since $`X,Y`$ are units in every allowed chart. Its x-coordinate is $`(1+5u)r^2`$, a square in $`\mathbb Q_5`$ because $`1+5u`$ is a square. When $`r^2\equiv-1\bmod5`$, the difference from $`e`$ is $`-2\bmod5`$, giving class $`[-2]`$. Otherwise put $`t_0=(r^2-1)/5\bmod5`$. The original curve gives $`2(1+s^2)t_0=u s^4\bmod5`$, and
```math
 x-e\equiv 5(t_0+2u)\pmod {25}.
```
For $`s`$ a unit, $`s^2=1\bmod5`$ and $`t_0=4u`$, giving $`[5u]`$. For $`s\equiv0`$, $`t_0=0`$, giving $`[10u]`$. Both chart types lift by Hensel: at $`s=0`$ choose roots of $`r^4=q`$ in the two $`r^2`$ classes; at $`s=1`$ the derivative of the normalized plane equation in $`r`$ is a unit at $`r=1`$ modulo 5. Hence the table is exact.

## Checks on standing cases

An exhaustive mod-25 arithmetic check of the reduced $`X=1`$ equation for the four unit classes of $`u\bmod5`$ verified 160 residue pairs in the three listed types. For the two available certified quotient bases, the first-two equal-parity rule leaves all 16 masks at 81/11 and all four at 81/41. The third-quotient rule is exact but has not been applied to a certified full third basis at either of these ratios; a test based on an incomplete basis would not prove nonexistence.

To reproduce the two-quotient experiment, load the helper definitions (without the top-level runs) from [the larger-prime checker](check-quintic-large-prime-parity.gp), then run:

```gp
res5(P,sc)={
 if(#P==1 || valuation(P[1],5)<2*valuation(sc,5),return(0));
 my(X=Mod(P[1]/sc^2,5),Y=Mod(P[2]/sc^3,5));
 if(X==-1,error("unexpected nodal reduction"));
 my(t=Y/(X+1));
 !issquare((t-2)/(t+2))
};
at5(m,n,J,K)={
 my(q=(m/n)^5,sc=5*n^5,S=apply(j->apply(P->res5(P,sc),j[4]),J),live=[],flags=[]);
 if(valuation(q-1,5)!=2 || #J!=2 || J[1][1]!=1 || J[2][1]!=2,error("bad scope"));
 for(t=1,#K,my(k=K[t],pair=[]);
  for(j=1,2,my(N=1<<#S[j],mask=k%N);k=k\N;
   pair=concat(pair,[sum(l=1,#S[j],bittest(mask,l-1)*S[j][l])%2]));
  flags=concat(flags,[[K[t],pair]]);if(pair[1]==pair[2],live=concat(live,[K[t]]))
 );
 [live,flags]
};
for(i=1,2,m=81;n=if(i==1,41,11);J=quotients(m,n);R=glue(m,n,J);T=tangentcom(m,n,J,R[1]);print([m,n,T[2],at5(m,n,J,T[3])]));

```
