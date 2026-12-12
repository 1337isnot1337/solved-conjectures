#include<bits/stdc++.h>
using namespace std;
int main(int argc,char**argv){
 const int p=1000003;
 string tag=argv[1];FILE*q=fopen((tag+".raw").c_str(),"rb");
 auto r=[&](int n){vector<int>a(n);if((int)fread(a.data(),4,n,q)!=n)abort();return a;};
 auto h=r(4);int n=h[0],m=h[1],nnz=h[2],num=h[3];
 auto b=r(n+1),c=r(nnz),d=r(nnz);
 vector<unordered_map<int,int>>a(n);vector<set<int>>u(m);vector<set<int>>w(n+1);
 for(int i=0;i<n;i++)for(int k=b[i];k<b[i+1];k++){u[c[k]].insert(i);a[i][c[k]]=(d[k]+p)%p;}
 for(int j=0;j<m;j++)w[u[j].size()].insert(j);
 FILE*f=fopen((tag+".order").c_str(),"w");
 int k=0,maxdeg=0,maxrow=0;long long ops=0;
 vector<int>inv(p);inv[1]=1;for(int i=2;i<p;i++)inv[i]=p-1ll*(p/i)*inv[p%i]%p;
 for(;k<n;k++){
  int h=1;while(h<=n&&w[h].empty())h++;
  if(h>n)break;
  int sz=INT_MAX,row=-1,col=-1,ct=0;
  for(int j:w[h]){
   for(int i:u[j]){
    int s=a[i].size();
    if(s<sz){sz=s;col=j;row=i;}
   }
   if(++ct>150||sz<=3)break;
  }
  maxdeg=max(maxdeg,h);maxrow=max(maxrow,sz);
  if(k%400==0||nnz>650000){printf("%d %d %d nnz=%d ops=%lld\n",k,h,sz,nnz,ops);fflush(stdout);}
  if(nnz>650000||ops>1000000000){printf("stop\n");return 0;}
  fprintf(f,"%d %d\n",row,col);
  for(auto [j,x]:a[row]){w[u[j].size()].erase(j);u[j].erase(row);}
  int den=inv[a[row][col]];
  vector<int> adj(u[col].begin(),u[col].end());
  for(int i:adj){
   int v=1ll*a[i][col]*den%p;
   for(auto [j,x]:a[row]){
    int z=p-1ll*x*v%p;auto t=a[i].find(j);
    if(t==a[i].end()){a[i][j]=z;u[j].insert(i);nnz++;}
    else {
     z=(z+t->second)%p;
     if(z)t->second=z;
     else{a[i].erase(t);u[j].erase(i);nnz--;}
    }
    ops++;
   }
  }
  for(auto [j,x]:a[row])if(u[j].size())w[u[j].size()].insert(j);
  nnz-=a[row].size();
  a[row].clear();
 }
 fclose(f);
 printf("rank %d null %d max %d %d ops %lld\n",k,n-k,maxdeg,maxrow,ops);
}
