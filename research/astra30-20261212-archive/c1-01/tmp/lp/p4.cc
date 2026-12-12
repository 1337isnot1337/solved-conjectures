#include <ctime>
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
using namespace std;
using Z = int64_t;
constexpr Z B=100000000;
constexpr Z dn(Z x) {return x>=0?x/B:-((-x+B-1)/B);}
constexpr Z up(Z x) {return x>=0?(x+B-1)/B:-((-x)/B);}
struct I {
 Z l,h;
 I():l(0),h(0) {}
 I(Z n):l(n*B),h(n*B) {}
 I(Z x,Z y):l(x),h(y){}
 bool limit(Z x,Z y) {l=max(l,x);h=min(h,y);return l<=h;}
};
I operator+(I x,I y){return {x.l+y.l,x.h+y.h};}
I operator-(I x,I y){return {x.l-y.h,x.h-y.l};}
I operator*(I x,I y){
 if (x.l>=0&&y.l>=0)return {dn(x.l*y.l),up(x.h*y.h)};
 Z a=x.l*y.l,b=x.l*y.h,c=x.h*y.l,d=x.h*y.h;
 return {dn(min(min(a,b),min(c,d))),up(max(max(a,b),max(c,d)))};
}
I operator*(Z n,I x){assert(n>=0);return {n*x.l,n*x.h};}
I operator/(I x,Z n){assert(n>0&&x.l>=0);return {x.l/n,(x.h+n-1)/n};}
I operator/(I x,I y){
 assert(y.l>0&&x.l>=0);
 return {x.l*B/y.h,(x.h*B+y.l-1)/y.l};
}
I min(I a,I b){return {min(a.l,b.l),min(a.h,b.h)};}
I max(I a,I b){return {max(a.l,b.l),max(a.h,b.h)};}
I pos(I x){return max(0,x);}
I sq(I x){assert(x.l>=0);return x*x;}
Z floorroot(Z x) {
 assert(x>=0);
 Z y=sqrt((double)x);
 while(y*y>x)--y;
 while((y+1)*(y+1)<=x)++y;
 return y;
}
I root(I x){return {floorroot(max<Z>(0,x.l)*B),floorroot(max<Z>(0,x.h)*B)+1};}
I onlylo(Z z){return {z,z};}
using Box=array<I,7>;
const I third(33333333,33333334),half(50000000,50000000),gam(2408184,2408185);
const Box whole={I(B,10*B),I(16000000,240000000),I(gam.l,13100000),I(0,15500000),I(gam.l,13100000),I(gam.l,33333334),I(0,15500000)};
const I unit(0,B);
Z stats[256]={};
bool stop(int n){++stats[n];return false;}
#define CHECK(x) do{if(!(x))return stop(__LINE__);}while(0)
bool trim(Box& t){
 auto& [l,k,d,A,h,C,o]=t;
 CHECK(k.limit(1,l.h));
 CHECK(l.limit(k.l,(d*k/gam).h));
 CHECK(h.limit(gam.l,min(d.h,(d*k/l).h)));
 CHECK(d.limit((l*h/k).l,min(C.h,(third-2*A).h)));
 CHECK(A.limit(o.l,((third-d).h+1)/2));
 CHECK(o.limit(0,A.h));
 I F=gam*(1+l)+h;
 I L=half-d-3*F/2;
 CHECK(L.limit(2*d.l,B));
 CHECK(C.limit(d.l,L.h-d.l));
 CHECK(d.limit(1,min(C.h,L.h-C.l)));
 CHECK(l.limit(B,((pos(1-2*(d+C))/3-h).h*B/gam.l)-B));
 I e=h/l;
 I u=k/l;u.h=min(u.h,B);
 I f=pos(1-sq(u));
 CHECK(k.limit((2*pos(L)/(1+e)).l,(2*pos(1-L-f*C)/(1-e)).h));
 I J=third-2*A-d,G=third+A+d-L;
 CHECK(G.h>0&&J.h>=0);
 I s=(J.h<G.l)?I(0):min(min(o,pos(A-o)),A/2);
 I d1=d-s;
 if(d1.l>0){
  I sqd=sq(pos(L))-4*pos(d1)/3;
  CHECK(sqd.h>=0);
  Z j0=(L-root(sqd)).l/2;
  j0=max(j0,(2*pos(d1)/(3*(pos(L)+root(sqd)))).l);
  CHECK(C.limit(j0,third.h));
  CHECK(d.limit(1,(s+3*sq(pos(L))/4).h));
 }
 return true;
}
bool feasible(Box& t){
 if(!trim(t))return false;
 auto [l,k,d,A,h,C,o]=t;
 I e=h/l,r=(1+e)/2,u=k/l;
 u.h=min(u.h,B);
 I w=u/l, f=pos(1-sq(u)), q=h*u,eps=pos(d*u-h)*u;
 I F=gam*(1+l)+h,L=pos(half-d-3*F/2),b=(1-F)/2;
 I M=2*third-A,P=third+A+d,J=pos(third-2*A-d),G=pos(P-L),D=M-L;
 I al=third-o,am=pos(A-o);
 bool cheap=am.h<2*C.l;
 I ac=cheap?al:C;
 I sig=(d-e*(1+J))*half;
 I Tm=pos(d*u-h)/l; // (delta-Te)/T
 I gap=sig-w*G*al;
 CHECK(gap.h>=0);
 CHECK((sig-w*(M-b-J*M)).h>=0);
 I R=(k+q)/2-L,Y=1-L-pos(k-q)/2;
 CHECK(R.h>=0&&Y.h>=(f*C).l);
 R=pos(R);Y=pos(Y);
 I Delta=third+A-L+q;
 I E=Y*(third-L)+d/3+(L-pos(k-q)/2)*A-q*(third+A);
 I diff=(1-k)*(third-L)+d/3+(2*L-k)*A-q*(third+A+R);
 CHECK(E.h>=0);
 I cmin=pos(ac+sq(u)*(1-M-ac)+q-L);
 CHECK((E-J*max(cmin,pos(ac+q-L))-G*pos(Y-f/3)).h>=0);
 if(J.l>G.h)CHECK((E-J*(third+q-L)+(J-G)*f*(third-ac)).h>=0);
 Z cl=cmin.l,ch=min(R.h,(Delta+eps).h);
 if(J.l>0)ch=min(ch,(pos(E)/J).h);
 CHECK(cl<=ch);
 I c(cl,ch);
 I aj=R-J-eps;
 Z peak=max(2*cl,min(2*ch,aj.h));
 Z profit=up(peak*(2*aj.h-peak));
 if(profit>0)profit=(profit+1)/2;else profit/=2;
 Z cr=(diff+2*R*eps).h+profit;
 I excess=pos(E-J*c);
 Z rate=0;
 if(D.l>0&&G.l>0){
  rate=max((pos(R-c)/D).h,(c/G).h);
  if(rate>B)cr+=up(2*min(5*B,rate-B)*excess.h);
  if(rate<=6*B)CHECK(cr>=0);
 }else rate=10*B;
 I su=J.h<G.l?I(0):min(min(o,am),A/2);
 I th=third+d-su;
 I A0=th;
 if(th.l>L.h){
  I rad=sq(th)+4*C*(C-L);
  A0=max(A0,C+(th+root(rad))/2);
 }
 I be=max(C,A0-al);
 I av=1-r, cap=av-e+w*min(C,pos(L-C));
 I cost=av-pos(1-M)*w+Tm;
 I top=min(third+C,k*cap);
 if(f.l>0)top=min(top,k*pos(cost)/f);
 I V=l+ k; // upper bound from the mass of K and B below
 I xy=l*av+1-M;
 I R0=min(C,pos(L-C));
 top=min(top,pos(xy+(1+u)*R0-d-h)*k/V);
 CHECK(top.h>=A0.l);
 I dm=min(pos(C-d),top-th);
 CHECK(dm.h>=0);
 dm=pos(dm);
 I da=min(C,am);
 if(am.h<C.l)da=min(da,dm);
 I dl=pos(2*C-L+pos(al-C)*pos(1-da/C)+pos(be-C)*pos(1-dm/C));
 I alt=al+C-L-pos(al-C)*da/C+pos(be-C)*pos(1-dm/C);
 dl=max(dl,alt);
 CHECK(dl.l<=dm.h);
 I en=min(pos(C-dl-d),pos(L-al-d+pos(al-C)*da/C-pos(be-C)*pos(1-dm/C)));
 I ep=min(pos((C-dl)*w-e),en*w+Tm);
 I xk=cheap?al:ac+sq(u)*pos(al-ac); // k*pi K
 CHECK((k*(av+ep)).h>=(xk+be).l);
 CHECK(cost.h>=(pos(xk-sq(u)*al)+f*be).l*B/k.h);
 I loss=en;
 if(cheap&&f.l>0)loss=min(loss,Tm*k/f);
 I sn=pos(al-loss);
 I ps=max(sn,xk-k*ep);
 I sx=ps+u*sn; // (1+l) x(S) / v
 I ls=f.l>0?min(en,Tm*k/f):en;
 I nsum=max(sn+be,A0-ls);
 I sb=max(sx+(1+u)*be,(1+u)*nsum);
 CHECK(sb.l<=(u*xy).h);
 CHECK((k*av).h>=(be+2*u*pos(sn-C)).l);
 I ms=max(f*sn,pos((cheap?al:ac)*f-k*Tm));
 I slope=max(pos(ps+k*e-sq(u)*pos(2*al-C)),pos(ms-k*Tm));
 I budget=k*gap;
 if((J*min(slope,be)).l<=budget.h&&((J-G)*be).l<=budget.h)return true;
 I pv=pos(be+u*(nsum-third));
 I coeff=max(be,pv);
 CHECK((k*av+u*third-sq(u)*A).h>=sb.l);
 I base=pos(max(ms+f*be,f*nsum)-k*av+(1-L)*sq(u));
 // base is a lower bound on (q_u-L)*k/T
 CHECK((J*k*w).h>=base.l);
 CHECK((budget*k*w).h>=(min(slope,coeff)*base).l);
 if((k*av+u*(1-P)).h>=(sb+u*(1+u)*pos(sn-C)).l &&
      (2*k*av+u).h>=(2*max(nsum,ps+be)+u*(al+2*nsum+u*pos(sn-C))).l)return true;
 CHECK(2*J.h>=G.l);
 CHECK((G*min(slope,coeff)).l<=2*budget.h);
 I need=pos(G*slope/2-budget);
 if(need.l>0){
  I den=slope-coeff;
  CHECK(den.h>0);
  I rhov=pos((1+u)*(nsum-third));
  CHECK((need*rhov).l<=(den*excess).h);
  if(rate<B)CHECK(dn(2*(B-rate)*(need*rhov).l)<=up(den.h*cr));
 }
 return true;
}
Z limit=2000000,nodes=0,pass=0,open_boxes=0;
double weight[7]={.14,.055,.004,.012,.003,.025,.012};
double tol=.35;
bool hard=false;
void show(Box t) {
 for(auto i:t)printf(" [%.8f,%.8f]",(double)i.l/B,(double)i.h/B);
 puts("");
}
void run(Box t,int depth){
 if(nodes>=limit)return;
 if(nodes&&nodes%1000000==0){printf("tree %ld %ld %ld %.3f %ld %ld %ld %ld\n",nodes,pass,open_boxes,(double)clock()/CLOCKS_PER_SEC,t[0].l,t[1].l,t[2].l,t[3].l);fflush(stdout);}
 ++nodes;
 if(!feasible(t)){++pass;return;}
 int j=-1;double xmax=0;
 for(int i=0;i<7;++i) {
  double w=(double)(t[i].h-t[i].l)/(weight[i]*B);
  if(w>xmax){xmax=w;j=i;}
 }
 if(xmax<tol||depth>100||j<0||t[j].h-t[j].l<2){
  if(open_boxes<4){show(t);fflush(stdout);}
  ++open_boxes;return;
 }
 Box left=t;
 Z m=(t[j].l+t[j].h)/2;
 t[j].l=m;left[j].h=m;
 run(left,depth+1);run(t,depth+1);
}
int main(int argc,char**argv){
 if(argc>1)tol=atof(argv[1]);
 if(argc>2)limit=atoll(argv[2]);
 Box seed=whole;
 if(argc>3)seed[4]=I(gam.l,gam.h+1800);
 if(argc>4)for(int j=0;j<7;++j) weight[j]=atof(argv[4+j]);
 run(seed,0);
 printf("nodes %ld closed %ld open %ld time %.3f\n",nodes,pass,open_boxes,(double)clock()/CLOCKS_PER_SEC);
 for(int i=0;i<256;++i)if(stats[i])printf("%d:%ld ",i,stats[i]);
 puts("");
 return 0;
}

