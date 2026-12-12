#include <bits/stdc++.h>
using namespace std;
const int N=32768,A=N-1;
int H[N],F[N],s[N],u[N],p[N],fc[N],hc[N],z[N],S[16][16];
vector<int>T,X;
struct Stat{
 double k=0,f=0,g=0; void add(double x,double w=1){f+=w*x;g+=w*x*x;k+=w;}
 void pr(){cout<<f<<'/'<<k<<'='<<f/k<<'+'<<sqrt(max(0.,g/k-(f/k)*(f/k)))<<" ";}
};
#define LOOP3(t,a) for (int t:T)if((t&(a))==t)
#define FOR3(t,a) for (int t=T[0],j=0;j<int(T.size());j++,t=T[j])if((t&(a))==t)
bool work(){
 string name;if(!(cin>>name))return false;
 vector<vector<int>> colors(16);
 for(int i=0;i<16;i++)for(int j=i+1;j<16;j++){int c;cin>>c;colors[c].push_back(1<<j>>1|(1<<i>>1));S[i][j]=S[j][i]=c;}
 fill(H,H+N,0);fill(F,F+N,0);
 for(int c=1;c<=15;c++){
  vector<int>&v=colors[c];
  for(int i=1;i<=7;i++){H[v[0]|v[i]]++;
   for(int j=1;j<i;j++)for(int k=1;k<j;k++)F[v[i]+v[j]+v[k]]++;
  }
 }
 double U=0,h=0,b=0,I=0,Ip=0,J=0,L=0,LP=0,LX=0,worst=0;
 for(int t:T)h+=H[t]>0;
 for(int x:X){
  u[x]=p[x]=hc[x]=fc[x]=z[x]=0;
  LOOP3(t,x){u[x]+=!H[t]&&!H[x^t];p[x]+=H[t]&&H[x^t];hc[x]+=H[t]>0;fc[x]+=H[t];z[x]+=H[t]*H[x^t];}
  u[x]/=2;p[x]/=2;z[x]/=2;b+=F[x]>0;
 }
 double P=0,E=0,W=0,M=0,D=0,K=0,G=0,Q=0,C=0,Es=0,Ws=0;
 Stat r,w,rh,rp,rq,bp,wd,loss,lc,fh,below,rsq,fcw;
 for(int x:X){
   int y=A^x;
   int g=0,m=0,a=0,b1=0,c=0,sc=0,L=0;
   LOOP3(t,y){
     int r=y^t;
     a+=H[t]>0;
     b1+=p[r];
     c+=p[r]*(H[t]>0);
     g+=u[r]*!H[t];
     m+=u[r]*!H[t]*(F[r]>0);
     sc+=u[r]*!H[t]*F[r];
     L+=F[r];
   }
   g/=3;c/=3;
   if(g!=280-10*a+b1-c)abort();
   P+=u[x]*g/10.;
   E+=u[x]*g*(F[x]>0);Es+=u[x]*g*F[x];
   M+=u[x]*m*(F[x]>0)/2;
   if(F[x]){
     r.add(g);rh.add(hc[x]);rp.add(p[x]);rq.add(b1);w.add(u[x]);fh.add(fc[x]);fcw.add(u[x]*g);rsq.add(L);
     U+=u[x];J+=p[x];I+=hc[x];Ip+=z[x];G+=u[x]*b1;Q+=u[x]*c;
     L+=0; LP+=u[x]*a;
   }
 }
 for(int a:T)if(!H[a]){
   vector<int>vs;int vd[16]={},pd[16][16]={};
   for(int t:T)if(!(t&a)&&!H[t]&&F[a|t]){
    vs.push_back(t);
    for(int i=0;i<15;i++)if(1<<i&t){
     vd[i]++;
     for(int j=0;j<i;j++)if(1<<j&t)pd[i][j]++;
    }
   }
   double f=0,q=0;for(int i=0;i<15;i++){if(!(1<<i&a))f+=pow(vd[i]-vs.size()/4.,2);
     for(int j=0;j<i;j++)if(!((1<<i|1<<j)&a))q+=pow(pd[i][j]-vs.size()/22.,2);
   }
   wd.add(f);below.add(q);bp.add(vs.size());int count=0;
   for(int t:vs)for(int b:vs)if(t<b&&!(t&b)){
     int x=A^a^t^b;count++;W+=u[x];loss.add(hc[x]);lc.add(p[x]);Ws+=u[x]*F[a|t]*F[a|b];
   }
   D+=count;
 }
 cout<<"Case "<<name<<" h="<<h<<" o="<<b<<" good="<<P<<" edge="<<E<<" raw="<<Es<<" dis="<<M<<" fork="<<W<<" raw="<<Ws<<" wedge="<<D<<" score="<<P-E+.3*W<<endl;
 cout<<"6set charged="<<U<<" h="<<I<<" p="<<J<<" pr="<<Ip<<"  H1="<<LP<<" H2="<<G<<" H3="<<Q<<endl;
 cout<<"g ";r.pr();cout<<" h ";rh.pr();cout<<" p ";rp.pr();cout<<" g2 ";rq.pr();cout<<" u ";w.pr();cout<<" ru ";fh.pr();cout<<" ug ";fcw.pr();cout<<" L ";rsq.pr();cout<<endl;
 cout<<"fork residual h ";loss.pr();cout<<" p ";lc.pr();cout<<" b ";bp.pr();cout<<" dev ";wd.pr();cout<<" codev ";below.pr();cout<<endl;
 return true;
}
int main(){for(int i=0;i<N;i++){if(__builtin_popcount(i)==3)T.push_back(i);if(__builtin_popcount(i)==6)X.push_back(i);}cout<<setprecision(8);while(work()){}}

