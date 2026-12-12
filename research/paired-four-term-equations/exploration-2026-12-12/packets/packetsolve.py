s=open('adapt.h').read()
s=s.replace('for(int i=-R-2;i<=R+2;i++){','for(int i=-R-10;i<=R+10;i++){')
s=s.replace('vector<double> di,off;','vector<double> di,off; vector<vector<double>> basis;')
s=s.replace('l=x;hi(l);prod','basis.push_back(x);l=x;hi(l);prod')
s=s.replace('}return lo;', '''}
  // shifted inverse iteration on the Ritz matrix
  int n=di.size();vector<double> piv(n),v(n);
  for(int j=0;j<n;j++){
   piv[j]=up+1.e-8-di[j]-(j?off[j]/piv[j-1]:0);
   v[j]=j?sqrt(off[j])*v[j-1]/piv[j-1]:1;
  }
  for(int j=n-1;j>=0;j--)v[j]=(v[j]+(j+1<n?sqrt(off[j+1])*v[j+1]:0))/piv[j];
  x.assign(N,0);
  for(int j=0;j<n;j++)for(int i=0;i<N;i++)x[i]+=basis[j][i]*v[j];
  hi(x);double mx=0;
  for(int i=0;i<N;i++)mx=max(mx,abs(x[i]));for(double&z:x)z/=mx;
  return lo;''')
s+='''
int main(int argc,char**argv){
 double r,e;int R,q;
 while(scanf("%lf%d%d%lf",&r,&R,&q,&e)==4){
  Grid Z(r,R,q,e);
  double val=Z.best(60);
  fprintf(stderr,"%.6f %d %d %.3f %.8f %d\\n",r,R,q,e,val,Z.N);fflush(stderr);
  if(val<.9998)continue;
  printf("GRID %.8f %d %d %.8f %.10f\\n",r,R,q,e,val);
  for(int i=0;i<Z.N;i++){
   if(abs(Z.x[i])<1e-8)continue;
   double p=Z.pos[i];
   int aa=0,bb=0;
   auto tryone=[&](int a,int b){if(abs(2*p-a-b*r)<1.e-7&&(aa==0&&bb==0||abs(b)<abs(bb)))aa=a,bb=b;};
   tryone(round(2*p),0);
   for(int j=-q-1;j<=q;j++){
    int k=2*j+1;tryone(round(2*p-k*r),k);tryone(k,round((2*p-k)/r));
   }
   if(aa==0&&bb==0){fprintf(stderr,"bad center %g\\n",p);return 2;}
   printf("%d %d %.10g\\n",aa,bb,Z.x[i]);
  }
  fflush(stdout);
 }
}
'''
open('packetsolve.cpp','w').write(s)
