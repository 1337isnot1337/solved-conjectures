\\ PARI/GP 2.15.2. Run: gp -fq check-41-11.gp
q=(41/11)^5; s=5*11^5;
A=-2*q*s^2; B=q*(q+4)*(4*q+1)*s^4/25;
E=ellinit([0,A,0,B,0]);
P1=[466468925681275,107936384654067926632500];
P2=[1283115682899353955789225/1076627344,6158591452034550870294862855606006875/35326296411328];
T=[0,0];
sc(x)={my(F=factor(numerator(x)*denominator(x))); prod(i=1,matsize(F)[1],F[i,1]^(F[i,2]%2))};
test(p)={
 my(F=ellinit([0,A,0,B,0],p), points=[[0]], G=apply(P->lift(Mod(P,p)),[P1,P2,T]),D,S,mask=[]);
 if((B*(A^2-4*B))%p==0,error("bad reduction"));
 for(x=0,p-1,for(y=0,p-1,if((y^2-x*(x^2+A*x+B))%p==0,points=concat(points,[[x,y]]))));
 D=Set(apply(P->lift(elladd(F,P,P)),points));
 for(i=1,7,S=[0];for(j=1,3,if(bittest(i,j-1),S=lift(elladd(F,S,G[j]))));if(!setsearch(D,S),mask=concat(mask,[i])));
 [#points,mask]
};
main()={
 my(r=ellrank(E,0),u=test(19),v=test(29), g=[sc(P1[1]),sc(P2[1]),sc(B)],want=sc((q+4)/5),span=Set(vector(8,i,sc(prod(j=1,3,if(bittest(i-1,j-1),g[j],1))))));
 if(r[1]!=2 || r[2]!=2 || A^2-4*B>=0,error("rank or torsion check failed"));
 if(!ellisoncurve(E,P1)||!ellisoncurve(E,P2),error("wrong points"));
 if(u!=[24,[1,2,3,5,6,7]] || v!=[32,[1,2,4,5,6,7]],error("finite-field check failed"));
 if(setsearch(span,want),error("required class not excluded"));
 print([r[1],r[2],u,v,span,want]);
};
main();
