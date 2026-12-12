#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
#include <cstdlib>
using namespace std;
using L=long long;
const int H=205;
static L R[21][21][H],F[1<<10][H],T;
int degree[1<<10],wt[1<<10],v[12],a[12],n,lim,low,dmax=0,gmax=0,central=0;
L nearcnt=0,total=0;
string s;
void test(){
 int end=1<<n;
 for(int m=1;m<end;m++){
    int j=__builtin_ctz(m);
    wt[m]=wt[m^(1<<j)]+a[j];
    int d=degree[m^(1<<j)]+a[j]*(wt[m]-a[j]);
    degree[m]=d;
    fill(F[m],F[m]+d+1,0);
    for(int t=m;t;t&=t-1){
       int i=__builtin_ctz(t),b=m^(1<<i),w=wt[b],x=a[i]-1,p=w*x,shift=wt[m&v[i]];
       const auto z=F[b];
       const auto c=R[x][w];
       L*row=F[m]+shift;
       for(int h=0;h<=p;h++){
          if(c[h]==1)for(int k=0;k<=degree[b];k++)row[h+k]+=z[k];
          else for(int k=0;k<=degree[b];k++)row[h+k]+=z[k]*c[h];
       }
    }
 }
 auto f=F[end-1];int d=degree[end-1];
 auto note=[&](const string&label,int k){
    cout<<label<<" "<<k<<" "<<s;
    for(int i=0;i<n;i++)cout<<" "<<a[i];
    cout<<" :: ";for(int j=0;j<=d;j++)cout<<f[j]<<" ";cout<<endl;
 };
 L mass=0, mu=0, expect=1;
 for(int j=0;j<=d;j++){mass+=f[j];mu+=(2*j-d)*f[j];}
 for(int j=1;j<=wt[end-1];j++)expect*=j;
 for(int j=0;j<n;j++)for(int h=2;h<=a[j];h++)expect/=h;
 if(mass!=expect || mu){note("ERROR",0);exit(3);}
 for(int j=1,neg=0;j<=d;j++){
    if(f[j]<f[j-1])neg=1;
    if(f[j]>f[j-1] && neg){note("DIP",j);exit(2);}
    if(((f[j]>f[j-1])-(f[j]<f[j-1]))*(2*j-d-1)>0){
      nearcnt++;int u=abs(2*j-d-1);
      if(u>central)note("CENTRE",central=u);
    }
 }
 for(int side=0;side<=1;side++){
    int h=d;
    for(int i=0;i<=d/2;i++){
       while(h>d-i && f[h]<=f[i])h--;
       if(h>d-i && f[h]>f[i] && i+h-d>gmax)note("MIRROR",gmax=i+h-d);
    }
    reverse(f,f+d+1);
 }
 int at0=0,at1=d;
 while(!f[at0])at0++;
 while(!f[at1])at1--;
 if(abs(at0+at1-d)>dmax)note("ENDPOINT",dmax=abs(at0+at1-d));
 total++;
}
void visit(int i,int l){
 if(i==n){if(l<=lim-low)test();return;}
 for(a[i]=1;a[i]<=l-(n-i-1);a[i]++)visit(i+1,l-a[i]);
}
int main(int argc,char**argv){
 n=atoi(argv[1]);lim=atoi(argv[2]);low=atoi(argv[3]);
 if(lim>20||n>10)return 4;
 for(int i=0;i<=lim;i++)for(int j=0;j<=lim-i;j++){
    if(!i||!j)R[i][j][0]=1;
    else for(int k=0;k<=i*j;k++)R[i][j][k]=R[i-1][j][k]+(k>=i?R[i][j-1][k-i]:0);
 }
 F[0][0]=1;
 while(cin>>s){
    fill(v,v+n,0);
    int k=0;
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
      if(s[k++]=='1')v[i]|=1<<j;else v[j]|=1<<i;
    }
    visit(0,lim);
 }
 cout<<"total "<<n<<" "<<total<<" near "<<nearcnt<<" farthest "<<central<<" mirror "<<gmax<<" endpoint "<<dmax<<endl;
}
