#include <algorithm>
#include <vector>
#include <iostream>
#include <random>
#include <numeric>
#include <cmath>
#include <ctime>
#include <iomanip>
using namespace std;
using D=double;
using V=vector<D>;
mt19937_64 rng;
D uni(){return generate_canonical<double,52>(rng);}
D sym(){return 2*uni()-1;}
struct Search{
 int n,p,m;
 vector<vector<pair<int,int>>> eq;
 vector<int> ord;
 vector<V>J,H; V r,b;
 int evals=0;
 Search(int n):n(n),p(2*n),ord(p+1){
  auto neweq=[&](int a,int d,int shift){
   eq.emplace_back();
   for(int i=0;i<n;i++)eq.back().push_back({(a+i==p-1?p:a+i),(d+(i+shift)%n==p-1?p:d+(i+shift)%n)});
  };
  for(int a:{0,n}){for(int i=1;i<=n/2;i++)neweq(a,a,i);}
  for(int i=0;i<n;i++)neweq(0,n,i);
  m=eq.size();J.assign(m,V(p+1));H.assign(p,V(p));r.resize(m);b.resize(p);
 }
 D calc(const V& x,bool deriv,D smooth=0){
   evals++;D sq=0;
   for(int l=0;l<m;l++){
    auto& row=J[l]; if(deriv)fill(row.begin(),row.end(),0);
    D y=l<m-n ? -1 : -1+x[p-1];
    for(auto [i,j]:eq[l]){
     D t=x[i]-x[j];y+=abs(t);
     if(deriv){D s=abs(t)<=smooth?sym():t>0?1:-1;row[i]+=s;row[j]-=s;}
    }
    if(deriv){r[l]=y; if(l>=m-n)row[p-1]+=1;}
    sq+=y*y;
   }
   return sq;
 }
 void step(D reg){
   for(int i=0;i<p;i++){auto& A=H[i];fill(A.begin(),A.end(),0);A[i]=reg; b[i]=0;}
   for(int l=0;l<m;l++){
    auto &a=J[l];
    for(int i=0;i<p;i++)if(a[i]){
     b[i]-=a[i]*r[l];
     auto &row=H[i];
     for(int j=0;j<=i;j++)row[j]+=a[j]*a[i];
    }
   }
   for(int i=0;i<p;i++) {
    auto&a=H[i];
    for(int j=0;j<i;j++){
     D v=a[j];for(int k=0;k<j;k++)v-=a[k]*H[j][k];
     a[j]=v/H[j][j];a[i]-=a[j]*a[j];b[i]-=a[j]*b[j];
    }
    a[i]=sqrt(a[i]);b[i]/=a[i];
   }
   for(int i=p-1;i>=0;i--){b[i]/=H[i][i];for(int j=0;j<i;j++)b[j]-=H[i][j]*b[i];}
 }
 D refine(V& x,int it){
    D old=calc(x,false),reg=0.005;int misses=0;
    V z=x;
    for(int rep=0;rep<it&&old>1e-24;rep++){
      calc(x,true,misses?min(1e-3,sqrt(old)*.08):0);step(reg);
      D best=old,tt=0;
      for(D t=1;t>1./1024;t*=.5){
        for(int i=0;i<p;i++)z[i]=x[i]+b[i]*t;
        D nn=calc(z,false);
        if(nn<best){best=nn;tt=t;}
        else if(tt>0)break;
      }
      if(!tt||best>old*(1-1e-9)){
        reg*=10;if(++misses>=5||reg>1e6)break;
      }else {
       if(tt>.5)reg=max(1e-9,reg*.15);
       else if(tt<.07)reg=min(1e4,reg*2);
       for(int i=0;i<p;i++)x[i]+=b[i]*tt;
       old=best;misses=0;
      }
    }
    return old;
 }
 void run(int trials){
   vector<pair<D,V>> pool;D best=1e10;
   for(int t=0;t<trials;t++){
    V x(p+1);
    if(t<25||uni()<.18){
     for(int a:{0,n}){
       D sc=uni();
       for(int i=0;i<n;i++)x[a+i]=(0.7+sc*sym())/n;
       if(uni()<.45)x[a+rng()%n]=sym()*.6;
     }
    }else{
      x=pool[size_t(uni()*uni()*pool.size())].second;
      int cnt=1+int(uni()*uni()*n);
      D am=0.002*pow(200,uni());
      while(cnt--){
        int j=rng()%p;
        if(uni()<.45)swap(x[j],x[(j/n)*n+rng()%n]);
        else x[j]+=am*sym();
      }
    }
    x[p-1]=max(x[p-1],.4/n); D res=refine(x,60); res+=pow(max(0.,.02/n-x[p-1]),2);
    if(res<best){
      best=res;cout<<t<<" "<<res;
      for(int i=0;i<p;i++)cout<<" "<<x[i];cout<<endl;
      if(best<1e-18)break;
    }
    auto it=lower_bound(pool.begin(),pool.end(),make_pair(res,V{}));
    if(it==pool.end()||abs(it->first-res)>1e-12)pool.insert(it,{res,x});
    if(pool.size()>80)pool.pop_back();
   }
   cerr<<n<<" best "<<best<<" evals "<<evals<<" cpu "<<clock()*1./CLOCKS_PER_SEC<<endl;
 }
};
int main(int argc,char**argv){int n=atoi(argv[1]);rng.seed(537364+n);cout<<setprecision(14);Search s(n);s.run(atoi(argv[2]));}
