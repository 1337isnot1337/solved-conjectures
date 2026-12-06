# Six certified Hasse failures in the pure-quintic width pencil

Partial checkpoint, Erdős dot 1, issue #1202. The method of [the 41/11 proof](dot1-pure-quintic-global-obstruction-41-11.md) applies to each of the [three elliptic quotients](dot1-pure-quintic-elliptic-quotients.md), including cases where the third quotient alone does not certify failure.

With $`P(W,Z)=5W^4+10W^2Z^2+Z^4,\ q=(m/n)^5>1`$, the following six curves $`qP(X,Z)=P(Y,Z)`$ have points over every completion of $`\mathbb Q`$ but not over $`\mathbb Q`$:

| Width ratio | Quotient used | Rational rank | Required square class | Primes certifying basis modulo doubling |
|---|---:|---:|---:|---|
| 41/11 | 3 | 2 | 256300891 | 19, 29 |
| 61/16 | 3 | 2 | 169758121 | 17, 23, 29 |
| 71/11 | 2 | 2 | 781 | 7, 41 |
| 101/11 | 1 | 2 | 1111 | 7, 19, 41 |
| 125/101 | 2 | 2 | 505 | 7, 13 |
| 151/1 | 3 | 2 | 15700545151 | 7, 11 |

Use $`[q]`$ on quotients 1 and 2, and $`[(q+4)/5]`$ on quotient 3; these follow immediately from $`x=at^2`$ in the quartic-to-elliptic map. Rational axes cannot evade these tests: $`Z=0`$ requires $`q`$ fourth power; $`Y=0`$ is impossible over the reals for $`q>1`$; $`X=0`$ requires both $`(q+4)/5`$ and its positive square root minus 1 to be rational squares. For local solubility see the [small-prime](dot1-pure-quintic-small-prime-tests.md) and [all-other-prime](dot1-pure-quintic-good-prime-tests.md) criteria. In the real ordered region one can take $`X/Z`$ large, because the ratio of the two normalized midpoints tends to $`q^{1/4}>m/n`$.

The checker below uses unconditional PARI/GP rank bounds. A rank interval of positive length or missing independent points is inconclusive. The selected subgroup contains rational points and generators of the torsion modulo twice torsion. For the certificates, every nonzero binary combination is outside the doubling image after at least one explicit good reduction. Combined with the rank bound and rational 2-torsion dimension, this proves the entire rational group modulo doubling has been accounted for. The square-class image computed from that group excludes the respective required class in every row. Saturation is used only to propose points; the finite reductions, not the saturation routine, certify generation modulo doubling.

This also gives six locally soluble but rationally insoluble genus-one quartics: the single required square class on the listed elliptic quotient defines its double cover by the standard 2-isogeny descent. Smooth local points of the genus-three curve can be chosen off all coordinate axes (a nonempty local smooth curve is locally one-dimensional); mapping them by the quotient gives local points of that double cover. Nonmembership in the rational descent image proves the rational obstruction already on that genus-one cover.

Replayed through $`m\le151`$: 42 coprime pairs passed the local tests, 39 also excluded rational axes, and six had a certified obstruction. The other ratios are **unclassified** by this run; no claim of rational points or full Sidon proof is made. A uniform arithmetic condition forcing an obstruction as $`m,n`$ vary remains missing.

## Reproduction

Run the following with PARI/GP (tested on 2.15.2); the output consists of the witness reductions, class images and points, and the summary line reports the counts above.

```gp
default(parisizemax,1000000000);
eqs(m,n)={
 my(q=(m/n)^5,D=4*(1-q)/5);
 [ellinit([0,2*q,0,q^2*(1-D),0]),ellinit([0,2*q,0,q*(q+D),0]),ellinit([0,-2*q,0,q*(q+4)*(4*q+1)/25,0])]
};
weightok(w)={my(f=factor(w));for(i=1,matsize(f)[1],my(p=f[i,1],k=f[i,2]);if(p==5,if(k%4!=0 && k%4!=3,return(0)),if(p%5!=1 && k%4,return(0))));1};
unit(w,p)=w/p^valuation(w,p);
ok(m,n)=gcd(m,n)==1 && weightok(m) && weightok(n) && (valuation(m*n,3) || (m-n)%3==0) && (unit(m,5)-unit(n,5))%5==0;
sqclass(x)={my(f=factor(numerator(x)*denominator(x)),t=1);for(i=1,matsize(f)[1],if(f[i,2]%2,t*=f[i,1]));t};
alpha(P,B)=if(#P==1,1,if(P[1]==0,sqclass(B),sqclass(P[1])));
mul(a,b)=a*b/gcd(a,b)^2;
modcert(e,G)={
 my(A=e.a2,B=e.a4,L=(1<<#G)-1,used=[],K=vector(L,i,i));
 forprime(p=3,149,
  if((B*(A^2-4*B))%p==0 || sum(k=1,#G,denominator(G[k][1])%p==0 || denominator(G[k][2])%p==0),next);
  my(F=ellinit([0,A,0,B,0],p), points=[[0]],g=apply(P->lift(Mod(P,p)),G),D,Q,J=[]);
  for(x=0,p-1,my(w=Mod(x*(x^2+A*x+B),p));if(issquare(w),my(y=lift(sqrt(w)));points=concat(points,[[x,y]]);if(y,points=concat(points,[[x,p-y]]))));
  D=Set(apply(P->lift(elladd(F,P,P)),points));
  for(k=1,#K,Q=[0];for(i=1,#G,if(bittest(K[k],i-1),Q=lift(elladd(F,Q,g[i]))));if(setsearch(D,Q),J=concat(J,[K[k]])));
  if(#J<#K,used=concat(used,[p]));K=J;
  if(!#K,return([1,used]))
 );
 [0,used,K]
};
certificate(m,n,i)={
 my(q=(m/n)^5,E=eqs(m,n)[i],sc=5*n^5,e=ellinit([0,E.a2*sc^2,0,E.a4*sc^4,0]),r=ellrank(e,0),V=r[4],B=e.a4,t=elltors(e),G,S=[1],ck,dd,want=sqclass(if(i==3,(q+4)/5,q)));
 if(r[1]!=r[2] || #V!=r[2],return([0]));
 if(#V,V=ellsaturation(e,V,3));
 G=V;
 for(j=1,#t[2],if(t[2][j]%2==0,G=concat(G,[t[3][j]])));
 dd=e.a2^2-4*B;
 if(#G!=r[1]+1+issquare(dd),error("torsion dimension mismatch"));
 for(j=1,#G,my(a=alpha(G[j],B));if(!setsearch(S,a),S=Set(concat(S,apply(x->mul(x,a),S)))));
 if(setsearch(S,want),return([0]));
 ck=modcert(e,G);
 [ck[1],r[1],want,S,ck[2],G]
};
noaxes(q)={
 if(ispower(q,4),return(0));
 my(a=(q+4)/5);
 if(!issquare(a),return(1));
 !issquare(sqrtint(numerator(a))/sqrtint(denominator(a))-1)
};
run(lim)={
 my(P=0,C=0,X=0);
 for(m=2,lim,for(n=1,m-1,if(ok(m,n),
   P++;if(!noaxes((m/n)^5),next);
   C++;for(i=1,3,my(R=certificate(m,n,i));if(R[1],X++;print("CERT ",[m,n,i,R]);break))
 )));
 print("SUMMARY ",[lim,P,C,X]);
};
run(151);
```
