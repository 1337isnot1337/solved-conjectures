#include <vector>
#include <cstdio>
#include <cstdint>
#include <cassert>
#include <algorithm>
using namespace std;
using ll=long long;
int main(){
 vector<vector<int>> weights={{1,1,1,1,1,1,1,1,1,1,1,1,1},{3,4,2,3,4,3,2,1,1,1,1,2,2},{9,7,4,12,5,10,5,3,7,2,2,2,4}};
 int cnt=0,cases=0;
 for(int m=0;m<4096;m++){
 bool e[13][13]={};int bit=0;
 auto join=[&](int i,int j){e[i][j]=e[j][i]=true;};
 for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)if(i/2!=j/2 && (m>>bit++&1))join(i,j);
 for(int i=0;i<3;i++){
 join(i+6,12);
 for(int j=0;j<3;j++)if(i!=j)join(i+6,j+9);
 for(int j=i*2;j<2*i+2;j++){join(i+6,j);join(i+9,j);}
 }
 bool tri=false;
 for(int i=0;i<13;i++)for(int j=i+1;j<13;j++)for(int k=j+1;k<13;k++)if(e[i][j]&&e[i][k]&&e[j][k])tri=true;
 if(tri)continue;
 cnt++;
 for(auto w:weights){
 ll s[3]={},u[3],v[3],x[3]={},f[3],r[3],o=w[12],L=0,S=0,F=0,N=0,B=0;
 for(int a:w)N+=a;
 int md=0;
 for(int i=0;i<13;i++){int d=0;for(int j=0;j<13;j++)if(e[i][j])d+=w[j]; md=max(md,d);}
 if(2*md>N)continue;
 for(int i=0;i<3;i++){
  s[i]=w[2*i]+w[2*i+1];u[i]=w[i+6];v[i]=w[i+9];r[i]=u[i]+v[i];L+=s[i]*r[i];S+=s[i];
 }
 for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)if(e[i][j])x[3-i/2-j/2]+=w[i]*w[j];
 ll X=0;
 for(int i=0;i<3;i++){int j=(i+1)%3,k=(i+2)%3;
  f[i]=o*u[i]+u[j]*v[k]+u[k]*v[j];F+=f[i];X+=x[i]; }
 auto cost=[&](int cut){ll sum=0;for(int i=0;i<13;i++)for(int j=i+1;j<13;j++)if(e[i][j]&&!((cut>>i^cut>>j)&1))sum+=w[i]*w[j];return sum;};
 B=N*N;
 for(int b=0;b<4096;b++)B=min(B,cost(b));
 assert(25*B<=N*N);
 for(int i=0;i<3;i++){
  int j=(i+1)%3,k=(i+2)%3;
  int cut=3<<(2*i);for(int a:{j,k})cut|=1<<(6+a)|1<<(9+a);
  assert(cost(cut)==x[i]+f[i]);
  ll R=s[j]*r[j]*r[j]+s[k]*r[k]*r[k];
  ll lhs=(64*(x[i]+f[i])-N*N)*s[i];
  ll rhs=32*B*N-S*N*N-8*F*N+(64*s[i]-8*N)*f[i]-16*R;
  assert(lhs>=rhs);
 }
 cases++;
 }
 }
 printf("%d triangle-free masks, %d eligible weighted graphs, all checks passed\n",cnt,cases);
}
