# All three quintic quotient parity tests share one geometric double cover

Partial checkpoint, Erdős dot 1, #324 / issue #1202. A structural result on the [quintic width pencil and its three elliptic quotients](dot1-pure-quintic-elliptic-quotients.md). The result controls a Mordell–Weil sieve; it is not a uniform rank or nonexistence theorem.

Let \(C\) be \(qP(X,Z)=P(Y,Z)\), with \(P(W,Z)=5W^4+10W^2Z^2+Z^4\) and \(q=(m/n)^5>1\). Work first over an algebraically closed field of characteristic not 2 or 5 with \(q(q-1)(q+4)(4q+1)\ne0\). (These exclusions ensure smoothness of the curves and nondegeneracy of the coordinate sections used below.) Write \(\pi_i:C\to E_i\) for the three morphisms, with the models in the quotient note. The map on squared coordinates lands on the conic \(D\):
\[
 (V+W)^2-q(U+W)^2=dW^2,\qquad
 [U:V:W]=[X^2:Y^2:Z^2],\qquad d=4(1-q)/5.
\]
The conic is smooth. Its three coordinate lines cut distinct disjoint pairs of points: pairwise intersections are coordinate vertices not on \(D\), and restriction to \(U=0,V=0,W=0\) has nonzero discriminant by the exclusions.

**Proposition.** For any nonempty subset of \(k\) of the maps, the fiber product over \(C\) of the pullbacks of multiplication by 2 (with arbitrary point translations on the respective targets) has precisely \(4^k/2\) geometric components, all the same degree-two unramified cover of \(C\). Each component has genus 5.

**Proof.** Translation by a chosen half of the translation point makes every translated cover geometrically isomorphic to the untranslated one. For \(E_i:y^2=x(x-e)(x-e')\) with distinct roots, the [explicit full-2-torsion halving formulas](https://people.math.ethz.ch/~halorenz/publications/pdf/div2.pdf) describe the degree-four function field of multiplication by 2 by adjoining square roots of \(x\) and \(x-e\); the third root product is already a square. On \(C\) the pullback of \(x\) is already a square over the algebraically closed ground field in each case. The pullback of \(x-e\), up to a nonzero constant, comes from a ratio \(L/W,L/W,L/U\) on \(D\) for \(i=1,2,3\), respectively, where in each case \(L=0\) is tangent to \(D\):

* For \(i=1\), \(x=qV/W\) and \(e=q(-1\pm\sqrt d)\), so restriction to \(V=(-1\pm\sqrt d)W\) gives \((U+W)^2=0\).
* For \(i=2\), \(x=qU/W\) and \(e=q(-1\pm\sqrt{-d/q})\); the analogous restriction gives \((V+W)^2=0\).
* For \(i=3\), \(x=aV/U\), \(a=(q+4)/5\), and \(e\) is a nonzero root of the quotient cubic. Putting \(V=(e/a)U\) makes the quadratic in \(W/U\) have zero discriminant: it is \(A t^2+2((e/a)-q)t+(e/a)^2-q\) with \(A=(1-q)/5\), and one quarter of its discriminant is \((e/a-q)^2-A((e/a)^2-q)\), zero by the root equation.

On a smooth conic over an algebraically closed field the ratio of any two tangent line forms is a square (its divisor is twice a degree-zero divisor, and the conic is a projective line). Moreover \(U/W=(X/Z)^2\) on \(C\). Thus all three pullback square classes coincide. They are not trivial: the class of \(L/W\) in the conic function field ramifies exactly at the pair \(W=0\). The two independent classes giving the field of \(C\) are \(U/W,V/W\); the three nonzero classes they span ramify at the unions \(U=0\cup W=0,\ V=0\cup W=0,\ U=0\cup V=0\), never just \(W=0\). These are exactly the classes on the conic which can become squares in that biquadratic extension. So the degree-four halving cover splits into two copies of the common quadratic cover; iterating the fiber product adds copies, not field degree. Pullbacks of multiplication by 2 are finite étale, so Riemann–Hurwitz gives genus \(1+2(3-1)=5\).

**Finite-field consequence.** For good \(p>100\), any chosen tuple of parity cosets on the quotient elliptic curves can be attained simultaneously by a point of \(C(\mathbb F_p)\) if and only if Frobenius fixes one geometric component of that tuple's cover. The forward direction holds since the geometric components of the smooth cover are disjoint. For the reverse, a fixed component descends to a genus-five geometrically connected curve over \(\mathbb F_p\); its point count is at least \(p+1-10\sqrt p>0\). This replaces the naive genus-129 bound for three arbitrary degree-four covers. It does **not** say only primes up to 100 matter: large primes can still exclude a tuple by permuting all components without a fixed point. The unresolved step is to compute the simultaneous component action uniformly in the width parameters, or to combine it with another obstruction.

## Exact companion sieve experiment

For rank-certified quotient groups, choose one mask representing a rational point modulo twice the group. At each prime enumerate the projective points on \(C\), taking the tuple of quotient images of the **same** point. Keep a mask tuple only when it occurs modulo the doubles at that prime. Intersect these sets across primes. Maps use the regular extensions at poles (send to infinity), and points with \(t=0\) map to \((0,0)\). This is stronger as a sieve operation than intersecting independent lists of points on the quotient curves.

At 81/11, two quotient bases were certified. The joint sieve reduced 8192 mask tuples to 14 through \(p=113\) (final strict reduction at 67), not to zero. At 81/41 it retained 32. Four zero outputs at 41/11, 61/16, 71/11 and 101/11 reproduce previously excluded ratios; this is not a new exclusion at those ratios. Only ratios with actual certified available generators entered the test; other cases remain unclassified.

Reproduction (PARI/GP 2.15.2):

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
quotients(m,n)={
 my(q=(m/n)^5,L=eqs(m,n),sc=5*n^5,J=[]);
 for(i=1,3,
  my(e=ellinit([0,L[i].a2*sc^2,0,L[i].a4*sc^4,0]),r=ellrank(e,0),t=elltors(e),G=r[4],ck);
  if(r[1]!=r[2] || #G!=r[2],next);
  if(#G,G=ellsaturation(e,G,3));
  for(j=1,#t[2],if(t[2][j]%2==0,G=concat(G,[t[3][j]])));
  if(#G!=r[1]+1+issquare(e.a2^2-4*e.a4),error("dimension mismatch"));
  ck=modcert(e,G); if(!ck[1],next);
  J=concat(J,[[i,e.a2,e.a4,G,ck[2],r[1]]])
 );
 J
};
prodvec(v,w,b)={
 my(U=[]);
 for(i=1,#v,for(j=1,#w,U=concat(U,[v[i]+b*w[j]])));U
};
atprime(m,n,J,p,K)={
 my(q=Mod(m,p)^5/Mod(n,p)^5,s=Mod(5*n^5,p),arr=[],base=1,live=[],sols=[],Sq=Mod(1,p),AA=(1-q)/5);
 for(j=1,#J,
  my(A=J[j][2],B=J[j][3],G=J[j][4],F=ellinit([0,A,0,B,0],p),D=[],rep=[],R=[0]);
  G=apply(P->if(denominator(P[1])%p==0,[0],lift(Mod(P,p))),G);
  D=[[0]];
  for(x=0,p-1,my(w=Mod(x*(x^2+A*x+B),p));if(issquare(w),D=concat(D,[lift(elladd(F,[x,sqrt(w)],[x,sqrt(w)]))])));
  D=Set(D);
  for(i=0,(1<<#G)-1,
   R=[0];for(k=1,#G,if(bittest(i,k-1),R=lift(elladd(F,R,G[k]))));
   rep=concat(rep,[Set(apply(Q->lift(elladd(F,R,Q)),D))])
  );
  arr=concat(arr,[[rep,base]]);base*=#rep
 );
 for(z=0,1,for(x=0,p-1,for(y=0,p-1,
  if(z==0 && !(x==1 || (x==0 && y==1)),next);
  if(q*(5*x^4+10*x^2*z^2+z^4)!=(5*y^4+10*y^2*z^2+z^4),next);
  my(U=[0]);
  for(j=1,#J,my(i=J[j][1],D=arr[j][1],t,V,aa,Q,ls=[]);
   if(i==1,
    if(!z,Q=[0],t=Mod(y,p)/z;aa=q;V=q*((Mod(x,p)/z)^2+1);Q=lift([s^2*aa*t^2,s^3*aa*t*V])),
    if(i==2,
     if(!z,Q=[0],t=Mod(x,p)/z;aa=q;V=(Mod(y,p)/z)^2+1;Q=lift([s^2*aa*t^2,s^3*aa*t*V])),
     if(!x,Q=[0],t=Mod(y,p)/x;aa=(q+4)/5;V=AA*(Mod(z,p)/x)^2+t^2-q;Q=lift([s^2*aa*t^2,s^3*aa*t*V]))
    )
   );
   if(!ellisoncurve(ellinit([0,J[j][2],0,J[j][3],0],p),Q),error("map failure"));
   for(k=1,#D,if(setsearch(D[k],Q),ls=concat(ls,[k-1])));
   U=prodvec(U,ls,arr[j][2])
  );
  live=concat(live,U)
 )));
 setintersect(K,Set(live))
};
glue(m,n,J)={
 my(K=[0],used=[],q=(m/n)^5,base=1);
 for(j=1,#J,base*=1<<#J[j][4]);K=vector(base,i,i-1);
 forprime(p=7,113,
  if((m*n)%p==0 || numerator((q-1)*(q+4)*(4*q+1))%p==0,next);
  if(sum(j=1,#J,J[j][3]*(J[j][2]^2-4*J[j][3])%p==0),next);
  my(L=atprime(m,n,J,p,K));if(#L<#K,used=concat(used,[[p,#L]]));K=L;
  if(!#K,break)
 );
 [#K,used]
};
for(m=2,105,for(n=1,m-1,if(ok(m,n) && noaxes((m/n)^5), J=quotients(m,n);if(#J,print([m,n,apply(x->x[1],J),glue(m,n,J)])))));

```
