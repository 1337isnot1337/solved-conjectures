#include <algorithm>
#include <vector>
#include <array>
#include <stdio.h>
#include <stdlib.h>
using namespace std;
using P=array<int,3>;
int p,m,q,M,mm;
int mulx(int a){int t=a/(q/p); a=p*(a%(q/p));if(p==3)return a/p/p*p*p+(a/p%p+t)%p*p+t;return a^(t*(q==256?29:3));}
int mul(int a,int b){int v=0;while(b){if(p==2){if(b%2)v^=a;}else{int z=0;for(int u=1;u<q;u*=p)z+=(v/u+a/u*(b%p))%p*u;v=z;}a=mulx(a);b/=p;}return v;}
int sub(int a,int b){if(p==2)return a^b;int z=0;for(int u=1;u<q;u*=p)z+=(a/u-b/u+q)%p*u;return z;}
int sum(int a,int b){return a+b>=M?a+b-M:a+b;}
int main(int argc,char**argv){
q=atoi(argv[1]);p=q==27?3:2;M=q-1;mm=M*M;
vector<int>L(q);int g=1;
for(;g<q;g++){int x=1,d=0;do{L[x]=d++;x=mul(x,g);}while(x!=1&&d<q);if(d==M&&x==1)break;}
if(g==q)return 1;
int w=p==3?2:int(find(L.begin(),L.end(),M/3)-L.begin());int W=p==3?1:2;
vector<vector<P>> C; vector<int> names;
for(int v=0;v<W;v++){
vector<array<int,4>> R;
for(int i=1;i<q;i++)if(i!=1&&i!=w)R.push_back({L[i],L[sub(i,1)],L[sub(i,w)],0});
for(int e=0;e<4096;e++){int k=e,t=0,par[4]={0,1,2,3},a[3],b[3];
for(int i=0;i<3;i++){int x=a[i]=k%4;k/=4;int y=b[i]=k%4;k/=4;if(par[x]==par[y])break;t++;int z=par[y];for(int j=0;j<4;j++)if(par[j]==z)par[j]=par[x];}
if(t<3)continue;
int perm[4]={0,1,2,3};
do{int f=0;for(int i=2;i>=0;i--)f=f*16+perm[b[i]]*4+perm[a[i]];if(f<e)break;}while(next_permutation(perm,perm+4));
if(perm[0]!=0||perm[1]!=1||perm[2]!=2)continue;
C.emplace_back();names.push_back(e+4096*v);
for(auto z:R){P f;for(int i=0;i<3;i++)f[i]=(z[a[i]]+M-z[b[i]])%M;C.back().push_back(f);}
}
if(p!=3)w=mul(w,w);}
vector<P>A; for(int i=1;i<q;i++)if(i!=1&&i!=w)A.push_back({L[i],L[sub(i,1)],L[sub(i,w)]});
int n=C.size();printf("q=%d n=%d g=%d w=%d\n",q,n,g,w);
vector<unsigned char>S(mm*M);vector<array<int,4>> ans;
for(int j=0;j<n;j++)for(int k=j;k<n;k++){
if(argc>2&&(j!=atoi(argv[2])||k!=atoi(argv[3])))continue;
fill(S.begin(),S.end(),0);
int distinct=0,excess=0;
for(auto a:A)for(auto b:C[j]){
P h{sum(a[0],b[0]),sum(a[1],b[1]),sum(a[2],b[2])};
for(auto c:C[k]){int z=mm*sum(h[0],c[0])+M*sum(h[1],c[1])+sum(h[2],c[2]);distinct+=!S[z];excess+=S[z]++;}}
ans.push_back({distinct,-excess,j,k});}
sort(ans.rbegin(),ans.rend());
for(int z=0;z<min(15,(int)ans.size());z++){auto [d,e,j,k]=ans[z];printf("%d %d %x %x %d %.6f %.6f\n",j,k,names[j],names[k],d,d/double((q-3)*(q-3)*(q-3)),-e/double(mm*M));}
}
