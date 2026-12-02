default(parisizemax,256000000);
check(D)={
  my(f=polredbest(x^8-24*D^2*x^4-48*D^4), B=bnfinit(f,1));
  my(pr=select(p->p!=2,Vec(factor(D)[,1])));
  my(S=concat([idealprimedec(B,p) | p<-pr]), C=bnfsunit(B,S)[5]);
  if(!bnfcertify(B),error("class group certification failed"));
  print(D," ",B.cyc," ",C[2]," ",ellrank(ellinit([-D^2,0]))[1..2]);
};
for(i=1,3,check([15,138,609][i]));
