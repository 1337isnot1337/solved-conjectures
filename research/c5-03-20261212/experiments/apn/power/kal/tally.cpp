#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <numeric>
#include <map>
using namespace std;
int main(){
 for(int n: {6,8,10,12,14}){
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
   map<tuple<int,bool,bool,bool>,int> tally;
   auto test=[&](int d,const char* name){
     vector<int> f(q);
     for(int j=0;j<m;++j)f[a[j]]=a[(int64_t(j)*d)%m];
     vector<bool> seen(q,false);
     int vals[3]={},agree=0,z=0;bool apn=true;
     for(int x=0;x<q;x+=2){
       int w=f[x]^f[x^1]^1;if(seen[w])apn=false;seen[w]=true;z+=!w;
       if(w){vals[lg[w]%3]++;int cube=a[(3*lg[x])%m]^a[(3*lg[x^1])%m]^1;
           if(lg[cube]%3==lg[w]%3)agree++;}
     }
     int delt=6*vals[0]-(q-2-2*(1<<(n/2))*((n/2)%2?-1:1));
     bool uniform=agree==q/2-1;
     tally[make_tuple(z==1,apn,delt==0,uniform)]++;
     if(!apn&&delt&&z==1&&n<=10)cerr<<n<<" d="<<d<<" z="<<z<<" delta="<<delt<<endl;
   };
   for(int d=3;d<m;d+=3)if(gcd(d,m)==3&&(2*d%m>=d))test(d,"");
   for(auto [k,c]:tally){auto [z,b,c1,u]=k;cout<<n<<" z="<<z<<" apn="<<b<<" kal="<<c1<<" same="<<u<<" cnt="<<c<<endl;}
 }
}
