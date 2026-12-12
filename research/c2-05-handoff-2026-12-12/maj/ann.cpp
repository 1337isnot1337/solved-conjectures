#include <bits/stdc++.h>
using namespace std;
const int M=45;
double probab[3][M][M][M];
void init(){
 for(int a=0;a<M;a++)for(int b=0;b<M;b++){
  double p[M*2]={1};
  for(int j=0;j<a+b;j++)for(int u=j+1;u>=0;u--)p[u]=((j<a?2:1)*p[u]+(u?(j<a?1:2)*p[u-1]:0))/3.;
  for(int c=0;c<3;c++)for(int f=0;f<M;f++)for(int j=(a+2*b+c+f)/2+1;j<=a+b;j++)probab[c][a][b][f]+=p[j];
 }
}
using T=vector<vector<int>>;
int n;
struct Node{
 int u,sz[4]={};int c;
 void build(T &A,int uu){
  u=uu;for(int &k:sz)k=0;
  for(int j=0;j<n;j+=3){
   int w=A[u][j]+A[u][j+1]+A[u][j+2];
   if(j==u/3*3)c=w;
   else sz[w]++;
  }
 }
 bool valid(T &A){
  for(int d=-1;d<=1;d+=2){
   int s=0;
   for(int v=u+d;0<=v&&v<n;v+=d){
    s+=d*(1-2*A[u][v]);if(s<0)return false;
   }
  }
  return true;
 }
 double val(){return probab[c][sz[1]][sz[2]][sz[3]];}
};
mt19937 g(24601);
double score(T &A,vector<int> &perm){
 double r=0;
 for(int i=0;i<n;i++){
  int u=perm[i],s[4]={},c;
  for(int j=0;j<n;j+=3){
    int w=A[u][perm[j]]+A[u][perm[j+1]]+A[u][perm[j+2]];
    if(j==i/3*3)c=w;
    else s[w]++;
  }
  r+=probab[c][s[1]][s[2]][s[3]];
 }
 return r;
}
void compute(int steps,int trial){
 T A(n,vector<int>(n));for(int i=0;i<n;i++)for(int j=0;j<i;j++)A[i][j]=1;
 vector<Node>X(n);for(int i=0;i<n;i++)X[i].build(A,i);
 double sum=0,best=0;T opt=A;
 for(int z=0;z<steps;z++){
  int i=g()%n,j=g()%n;if(abs(i-j)<=1)continue;
  Node a=X[i],b=X[j];A[i][j]^=1;A[j][i]^=1;
  if(a.valid(A)&&b.valid(A)){
   a.build(A,i);b.build(A,j);
   double ds=a.val()+b.val()-X[i].val()-X[j].val();
   if(ds>=-1e-14||g()/4294967296.0<exp(ds/(.025*pow(.001,double(z)/steps)))){
    sum+=ds;X[i]=a;X[j]=b;
    if(sum>best)best=sum,opt=A;
    continue;
   }
  }
  A[i][j]^=1;A[j][i]^=1;
 }
 cout<<"trial "<<trial<<" median "<<best;
 vector<int>P(n);iota(P.begin(),P.end(),0);
 double b=best;
 for(int h=1;h<=5;h++){
  double lo=b;int ii=0,jj=0;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(i/3!=j/3){
   swap(P[i],P[j]);double d=score(opt,P);swap(P[i],P[j]);if(d<lo)lo=d,ii=i,jj=j;
  }
  swap(P[ii],P[jj]);b=lo;
  cout<<" "<<h<<"s "<<b;
 }
 cout<<endl;
 ofstream out("sample"+to_string(n)+"-"+to_string(trial));
 for(auto row:opt){for(auto v:row)out<<v;out<<"\n";}
}
int main(int argc,char**argv){init();n=atoi(argv[1]);for(int i=0;i<atoi(argv[3]);i++)compute(atoi(argv[2]),i);}
