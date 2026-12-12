#include <algorithm>
#include <array>
#include <vector>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <cmath>
#include <random>
#include <string>
using namespace std;
using K=array<unsigned short,2>;using Eq=array<K,6>;
constexpr int N=6222,M=565359,F=N*30;
long long W[N],orbit[F];
double g[N],y[F],target[M],inv[M],mass[F],lambda_[M];
unsigned char codes[7776][5];
Eq S[M]; vector<int> list_,active;
template<class T>void np(const char *name,T *data,int n,bool isNP=1){
 FILE*f=fopen(name,"rb");if(!f)abort();if(isNP)fseek(f,128,SEEK_SET);
 if((int)fread(data,sizeof(T),n,f)!=n)abort();fclose(f);
}
inline double evalrow(int q){
 double s=0;
 for(auto &b:S[q]){
  int j=b[0]*30;auto &co=codes[b[1]];
  for(int r=0;r<5;r++)s+=y[orbit[j+co[r]]];
 }
 return s;
}
inline void addrow(int q,double delta){
 for(auto &b:S[q]){
  if(W[b[0]])continue;
  int j=b[0]*30;auto &co=codes[b[1]];
  for(int r=0;r<5;r++){
   int k=j+co[r];y[orbit[k]]+=delta*mass[orbit[k]];
  }
  double d=delta/6;
  for(int r=j;r<j+30;r++)y[orbit[r]]-=d*mass[orbit[r]];
 }
}
int main(int argc,char**argv){
 np("danger.npy",W,N);np("autmap.npy",orbit,F);np("S6.dat",S,M,0);
 int maxit=atoi(argv[2]);double tol=atof(argv[3]);bool pure=string(argv[1])=="0";
 if(!pure)np(argv[1],g,N);
 for(int j=0;j<7776;j++){int t=j;for(int i=4;i>=0;i--){codes[j][i]=i*6+t%6;t/=6;}}
 for(auto i:orbit)mass[i]++;
 for(double &a:mass)if(a>0)a=1./a;
 for(int q=0;q<M;q++){
  double t=tol;int k=0;
  for(auto c:S[q]){k+=!W[c[0]];t-=g[c[0]];}
  if(k==0)continue;
  target[q]=t; addrow(q,1.);double h=evalrow(q);addrow(q,-1.);
  if(h<1e-5){if(t>1e-8){printf("impossible %d %.6g %.6g\n",q,h,t);return 0;}continue;}
  inv[q]=1/h;list_.push_back(q);
 }
 fill(y,y+F,0);
 mt19937 gen(17319);
 printf("%ld rows\n",list_.size());fflush(stdout);
 vector<double> mean(F,0.);
 for(int it=0;it<=maxit;it++){
  if(it==0||it==10||it%50==0||it==maxit){
   int neg=0;double low=100,err=0,cost=0;
   active.clear();
   for(int q:list_){
    double v=evalrow(q)-target[q];if(v<0)err+=v*v;low=min(low,v);
    if(v<-tol*.9)neg++;
    if(v<=tol*.4||lambda_[q]>0)active.push_back(q);
    cost+=lambda_[q]*target[q];
   }
   double norm=0.;for(auto i:orbit)norm+=y[i]*y[i];
   printf("%d n=%d active=%ld err %.5g low %.5g norm %.5g bound %.5g\n",it,neg,active.size(),sqrt(err),low+tol,sqrt(norm),cost);fflush(stdout);
   FILE *out=fopen(argv[4],"wb");for(auto i:orbit)fwrite(y+i,sizeof(double),1,out);fclose(out);
   if(low>=-tol*.5)return 0;
  }
  shuffle(active.begin(),active.end(),gen);
  for(int q:active){
   double a=max(-lambda_[q],1.5*inv[q]*(target[q]-evalrow(q)));
   if(abs(a)<tol*1.e-7)continue;
   lambda_[q]+=a;addrow(q,a);
  }
 }
}
