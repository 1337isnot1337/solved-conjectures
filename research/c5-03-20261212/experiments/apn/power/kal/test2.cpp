#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
int main(){
 for(int n: {4,6,8,10,12,14,16,18,20}){
   const int q=1<<n, m=q-1;
   auto xtime=[&](int x,int p){return (x<<1)^((x>>(n-1))?p:0);};
   vector<int> lg(q,-1),a(q+1);
   int p=0;
   for(p=q+3;p<q+2000;p+=2){
     int t=1;
     a[0]=1;
     for(int j=1;j<=m;++j){t=xtime(t,p);a[j]=t;if(t==1){if(j==m)goto done;break;}}
   }
   done: assert(p<q+2000);
   for(int j=0;j<m;j++)lg[a[j]]=j;
   auto test=[&](int d,const char* name){
     vector<int> f(q);
     for(int j=0;j<m;++j)f[a[j]]=a[(int64_t(j)*d)%m];
     vector<bool> seen(q,false);
     int w0=a[m/3];int trials=0, lines=0,same=0;
     int vals[3]={},agree=0;
     for(int x=0;x<q;x+=2){
       int w=f[x]^f[x^1]^1;assert(!seen[w]);seen[w]=true;
       if(w && x!=w0 && x!=(w0^1)){int h=x^w0; int r=f[h]^f[h^1]; assert(r);trials++;if(lg[w]%3==lg[r]%3)same++;int t[3]={};for(int k:{x,h})for(int i:{0,1,2}){int y=a[(lg[k]+m/3*i)%m],v=f[y]^f[y^1]; if((v^1)&&v){t[lg[v]%3]++;t[lg[v^1]%3]--;}} if(!t[0]&&!t[1]&&!t[2])lines++;}
       if(w){vals[lg[w]%3]++;int cube=a[(3*lg[x])%m]^a[(3*lg[x^1])%m]^1;
           if(lg[cube]%3==lg[w]%3)agree++;}
     }
     cout<<"n="<<n<<" "<<name<<" d="<<d<<" modulus="<<p<<" m="<<vals[0]<<","<<vals[1]<<","<<vals[2]<<" matched="<<agree<<" triple="<<same<<"/"<<trials<<" lines="<<lines<<" delta(6m)="<<6*vals[0]-(q-2-2*(1<<(n/2))*((n/2)%2?-1:1))<<endl;
   };
   test(3,"gold");
   if(n%3)test(57,"kasami");
   if(n%5==0)test(m/((1<<(n/5))-1)-2,"dobbertin");
 }
}
