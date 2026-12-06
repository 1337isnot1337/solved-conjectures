# Exact bad-width-prime rules for the quintic parity sieve

Partial checkpoint for Erdős #324, issue #1202. Two kinds of primes dividing the width ratio can be treated without enumerating p-adic precision. This is not a uniform exclusion of the surviving ratios.

Use $`qP(X,Z)=P(Y,Z)`$, $`P(W,Z)=5W^4+10W^2Z^2+Z^4`$, and the [three quotient formulas](dot1-pure-quintic-elliptic-quotients.md). Take an odd prime $`p\ne5`$.

## Odd valuation at a prime that is 1 mod 5: automatic compatibility

Assume first $`v_p(q)>0`$ is odd and $`p\equiv1\bmod5`$. Then any tuple of local quotient classes modulo doubles with the correct zero-root classes $`[q],[q],[(q+4)/5]`$ comes from a common point of $`C(\mathbb Q_p)`$.

For quotients 2 and 3 the quadratic-factor discriminant has valuation $`v_p(q)`$, and the cubic coefficient $`B_i`$ has that same odd valuation. Thus each has exactly one rational 2-torsion point, and the class homomorphism at the zero root is injective on the local group modulo doubles: that group has order 2, and $`(0,0)`$ maps to the nontrivial class $`[B_i]`$. Here the group modulo doubles has the same cardinality as local rational 2-torsion, because the formal group at odd $`p`$ is uniquely 2-divisible and of finite index. So on these two quotients the prescribed zero-root class already determines the entire local class.

On quotient 1 the two nonzero roots are $`e_\pm=q(-1\pm\sqrt D)`$ with $`D=4(1-q)/5`$. They have odd valuation and are in $`\mathbb Q_p`$: $`\sqrt D`$ exists by Hensel, since $`P(Y,1)`$ splits into four distinct roots at primes 1 mod 5 via the fifth roots of unity. The group modulo doubles has order 4, and the zero-root class is nontrivial on either nonzero 2-torsion point, so exactly two classes have the desired zero-root image. Take $`X=Z=1`$, and lift the two simple root pairs of $`P(Y,1)`$ to $`P(Y,1)=qP(1,1)`$. When $`Y^2`$ reduces to $`-1-\sqrt D`$, the class of $`x-e_+`$ has odd valuation, since $`x=qY^2`$. When it reduces to $`-1+\sqrt D`$, the class of $`x-e_-`$ has odd valuation and hence the class of $`x-e_+`$ has even valuation, by $`[x-e_+][x-e_-]=[x]=[q]`$. These statements also use the usual assigned 2-descent values at a torsion root. Thus both local classes occur, while the other two quotient classes are already forced.

For $`v_p(q)<0`$, swap $`X,Y`$ and replace $`q`$ by its inverse. Quotients 1 and 2 interchange up to Weierstrass scaling. On quotient 3, rescaling the new coordinates by $`(q^2,q^3)`$ sends the image to its old value translated by $`(0,0)`$, as follows from $`x\mapsto B/x,\ y\mapsto-By/x^2`$. Thus the same automatic compatibility holds after the corresponding change of mask.

## At a prime not 1 mod 5 with valuation divisible by four: good scaled models

Suppose $`p\not\equiv1\bmod5`$ and $`v_p(q)=4k>0`$; put $`q=p^{4k}u`$. There is no projective root of $`P`$ over $`\mathbb F_p`$, so any local point satisfies $`v_p(X)=0`$ and $`\min(v_p(Y),v_p(Z))=k`$ after primitive normalization. Set $`X=1,\ Y=p^k y,\ Z=p^k z`$. The exact reduction is $`P(y,z)=5u\pmod p`$. Every residue pair satisfying this lifts, since Euler's identity forces a nonzero partial derivative on this nonzero level set.

Scale quotient 1's Weierstrass coordinates by dividing $`x,y`$ by $`p^{4k},p^{6k}`$, and quotients 2 and 3 by $`p^{2k},p^{3k}`$. The scaled cubics all have unit discriminant at $`p`$; their reductions have coefficients $`(b,B)`$ equal to $`(2u,u^2/5),(0,4u/5),(0,4u/25)`$, respectively. For $`z\ne0`$, the first two reduced images are
```math
 (u y^2/z^2,u^2 y/z^3),\qquad (u/z^2,u(1+y^2/z^2)/z),
```
and at $`z=0`$ they both reduce to the identity. The third image is
```math
 (4y^2/5,\ (4/5)y(y^2+z^2/5)).
```
At these odd primes good reduction identifies the quotient group modulo doubles with the finite group modulo doubles, since the formal kernel is uniquely 2-divisible. Thus enumerating these finite pairs gives an exact simultaneous local test, not an upper bound from arbitrary truncation.

## Result for 81/11 and 81/41

At 11 or 41 the valuation is odd and the prime is 1 mod 5, so the full parity tuples that passed the rational zero-root tests cannot be eliminated there, even if a third quotient basis is obtained. At 3 we have $`k=5`$ and $`u\equiv2`$. The exact scaled reduction test on the two rank-certified quotient groups was replayed in PARI/GP: all 16 surviving masks for 81/11 and all four for 81/41 pass. This leaves 2, 5, the other bad reduction primes, or higher descent for these two widths.

## Reproduction

Use the helper definitions in the [large-prime checker](check-quintic-large-prime-parity.gp), omitting its top-level runs; then execute the following.

```gp
at3(m,n,J,K)={
 my(p=3,s=5*n^5,q=(m/n)^5,u=q/3^20,FF=[],DE=[],GL=[],B=1,U=Mod(u,3),S=[]);
 if(valuation(q,3)!=20 || #J!=2 || J[1][1]!=1 || J[2][1]!=2,error("bad scope"));
 for(i=1,2,
  my(k=if(i==1,10,5),f=s*3^k,A=J[i][2]/f^2,b=J[i][3]/f^4,E=ellinit([0,A,0,b,0],3),ds=[[0]],g=[]);
  if((b*(A^2-4*b))%3==0,error("not good"));
  for(x=0,2,for(y=0,2,if((y^2-x*(x^2+A*x+b))%3==0,ds=concat(ds,[lift(elladd(E,[x,y],[x,y]))]))));
  g=apply(P->if(valuation(P[1],3)<2*k,[0],lift(Mod([P[1]/f^2,P[2]/f^3],3))),J[i][4]);
  FF=concat(FF,[E]);DE=concat(DE,[Set(ds)]);GL=concat(GL,[g])
 );
 for(y=0,2,for(z=0,2,
  if(Mod(5*y^4+10*y^2*z^2+z^4,3)!=5*U,next);
  my(P=if(z,[lift([U*(Mod(y,3)/z)^2,U^2*Mod(y,3)/z^3]),lift([U/z^2,U/z*((Mod(y,3)/z)^2+1)])],[[0],[0]]));
  for(i=1,2,if(!ellisoncurve(FF[i],P[i]),error("bad map")));
  S=concat(S,[P])
 ));
 my(V=[]);
 for(t=1,#K,my(c=K[t],pts=[]);
  for(j=1,2,my(N=1<<#GL[j],mask=c%N,Q=[0]);c=c\N;
   for(k=1,#GL[j],if(bittest(mask,k-1),Q=lift(elladd(FF[j],Q,GL[j][k]))));
   pts=concat(pts,[Q]));
  for(j=1,#S,if(sum(l=1,2,!setsearch(DE[l],lift(ellsub(FF[l],S[j][l],pts[l]))))==0,V=concat(V,[K[t]]);break))
 );
 [S,V]
};
for(i=1,2,m=81;n=if(i==1,41,11);J=quotients(m,n);R=glue(m,n,J);T=tangentcom(m,n,J,R[1]);print([m,n,T[2],at3(m,n,J,T[3])]));

```
