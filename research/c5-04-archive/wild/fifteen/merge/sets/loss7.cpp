#define NO7GEN
#include "o7.cpp"
#include <cmath>
static int idx[2500][6][16],ng;
static double weight[2500];
static vector<double> w;
static vector<Rec> a;
static vector<int> cls,mul;
static int ni[2500];
extern "C" int prep(int* cs,int* mu,int mode){
 init();
 for(int i=0;i<g.size();++i){
  auto& q=g[i];
  int vcls[6]={};
  for(int j=0;j<6;++j){
   if(!vcls[j]){
    ng++;
    for(auto&p:q.sym)vcls[p[j]]=ng;
   }
   for(int c=0;c<=15;++c){
    if(c==15?q.distinct==15:(!q.u[c]||(q.u[c]>>j&1)))continue;
    if(idx[i][j][c])continue;
    cls.push_back(vcls[j]-1);mul.push_back(0);
    for(auto& p:q.sym){
     int t=c==15?15:q.c[e[p[l[c]]][p[r[c]]]];
     auto &z=idx[i][p[j]][t];
     if(z==0){z=cls.size();mul.back()+=c==15?15-q.distinct:1;}
    }
   }
  }
 }
 for(int i=0;i<cls.size();i++){cs[i]=cls[i];mu[i]=mul[i];}
 a.reserve(5100000);w.reserve(5100000);
 auto f=fopen("orbit7","rb");
 Rec t;
 while(fread(&t,sizeof(t),1,f)){
   if(t.win>=0){
     int cost=t.win&15,h=t.win>>5&7,d=t.win>>8;
     if(t.win&16)continue;
     if(mode<0&&h<=-mode)continue;
     if(mode>0&&cost<=mode)continue;
   }
   double val=1.;
   for(int j=1;j<=15-t.n;j++)val/=j;
   int idx0=t.id[0];
   auto&q=g[idx0];
   int sym=0;
   for(int v=0;v<6;v++)sym+=t.id[v]==idx0&&t.a[v]==t.a[0];
   int eq=0;
   for(auto&p:q.sym){
    bool pass=true;
    for(int j=0;j<6;j++){
     int c=t.a[0]>>(4*j)&15;
     int z=c==15?15:q.c[e[p[l[c]]][p[r[c]]]];
     if(z!=(t.a[0]>>(4*p[j])&15)){pass=false;break;}
    }
    eq+=pass;
   }
   assert(eq&&sym);
   val/=sym*eq;
   int trip=q.trip;
   for(int j=0;j<6;j++){
     int c=t.a[0]>>(4*j)&15;
     trip+=cc(q.u[c])==4;
   }
   val*=pow(2./3.,21-t.n-2*trip)*pow(1./3.,trip);
   a.push_back(t);w.push_back(val);
 }
 fclose(f);
 cerr<<"variables "<<ng<<" "<<cls.size()<<" data "<<a.size()<<" "<<elapsed()<<endl;
 return cls.size();
}
static double base[2500];
extern "C" double loss(double*x,double*grad,double*info){
 double total=0,mn=1e100,mx=-1e100;
 for(int i=0;i<a.size();i++){
   auto&t=a[i];double s=0;
   int local[36];
   for(int v=0;v<6;v++){
    auto &p=idx[t.id[v]];
    int k=t.a[v];
    #pragma GCC unroll 6
    for(int j=0;j<6;j++){
     int z=p[j][k&15]-1;
     local[v*6+j]=z;s+=x[z];k>>=4;
    }
   }
   mn=min(mn,s);mx=max(mx,s);
   double b=w[i]*exp(min(s,180.));total+=b;
   for(int j:local)grad[j]+=b;
 }
 info[0]=mn;info[1]=mx;return total;
}
