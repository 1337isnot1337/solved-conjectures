#include <algorithm>
#include <array>
#include <vector>
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstdint>
#include <cassert>
using namespace std;
using Z=long long;
constexpr Z N=7000000, C=9*N/7, INF=500*N;
constexpr int ALL=31;
static inline Z sq(Z x){return x*x;}
static inline Z root(Z x){
    if(x<=0)return 0;
    Z r=(Z)sqrt((double)x);
    while(sq(r)>x)--r;
    while(sq(r+1)<=x)++r;
    return r;
}
struct I{
    Z l,h;
    bool meet(I x){l=max(l,x.l);h=min(h,x.h);return l<=h;}
};
static inline Z mi(I u){return max({0LL,u.l,-u.h});}
static inline Z ma(I u){return max(abs(u.l),abs(u.h));}
static inline I operator+(I a,I b){return {a.l+b.l,a.h+b.h};}
static inline I operator-(I a,I b){return {a.l-b.h,a.h-b.l};}
static inline I half(I a){return {a.l/2,a.h/2+1};} // positive
static inline I proj(I d,I s,I t){
    assert(d.l>s.h && t.l>0);
    return {(sq(d.l)-sq(s.h))/(2*t.h),(sq(d.h)-sq(s.l))/(2*t.l)+1};
}
static inline I ht(I s,I dx){
    return {root(sq(s.l)-sq(ma(dx))),root(sq(s.h)-sq(mi(dx)))+1};
}
static inline I norm(I dx,I dy){
    return {root(sq(mi(dx))+sq(mi(dy))),root(sq(ma(dx))+sq(ma(dy)))+1};
}

struct Frame {
    I e[5],d[5];
    bool order(I &a,I &b){
        a.h=min(a.h,b.h);b.l=max(b.l,a.l);
        return a.l<=a.h&&b.l<=b.h;
    }
    bool improve(){
        if(!order(e[1],e[4]))return false;
        for(int i=1;i<5;i++)if(!order(e[0],e[i]))return false;
        for(int i=0;i<5;i++){
            I &a=e[i],&b=e[(i+1)%5],&x=e[(i+2)%5],&y=e[(i+4)%5];
            I &D=d[i],&u=d[(i+1)%5],&p=d[(i+2)%5],&Q=d[(i+3)%5],&v=d[(i+4)%5];
            if(!D.meet({C,a.h+b.h})||!a.meet({D.l-b.h,N})||!b.meet({D.l-a.h,N}))return false;
            // Ptolemy D u <= a x + b Q
            Z z=D.l*u.l, w=a.h*x.h+b.h*Q.h;
            if(z>w)return false;
            if(!a.meet({(z-b.h*Q.h)/x.h,N})||!x.meet({(z-b.h*Q.h)/a.h,N})||
               !b.meet({(z-a.h*x.h)/Q.h,N})||!Q.meet({(z-a.h*x.h)/b.h,2*N})||
               !D.meet({C,w/u.l+1})||!u.meet({C,w/D.l+1}))return false;
            // Coordinates of the two neighbors opposite the base a
            I fc=proj(D,b,a),fe=proj(v,y,a);
            I yc=ht(b,fc-half(a)),ye=ht(y,fe-half(a));
            I ax=half(a);
            auto hh=ht({C,C},ax);
            Z yl=hh.l-N;
            if(!yc.meet({yl,N})||!ye.meet({yl,N}))return false;
            if(!p.meet(norm(fc+fe,yc-ye)))return false;
            Z u1=sq(D.l)-sq(b.h),u2=sq(v.l)-sq(y.h);
            if(!a.meet({(u1+u2)/(2*p.h),N}))return false;
            if(!D.meet({C,root(sq(b.h)+2*a.h*p.h-u2)+1})||
               !v.meet({C,root(sq(y.h)+2*a.h*p.h-u1)+1}))return false;
            if(!b.meet({root(sq(D.l)+u2-2*a.h*p.h),N})||
               !y.meet({root(sq(v.l)+u1-2*a.h*p.h),N}))return false;
            // Put B and D on opposite sides of the diagonal AC.
            I xb={(sq(a.l)-sq(b.h))/(2*D.h)-1,(sq(a.h)-sq(b.l))/(2*D.h)+1};
            if(a.l<b.h)xb.l=(sq(a.l)-sq(b.h))/(2*D.l)-1;
            if(a.h>b.l)xb.h=(sq(a.h)-sq(b.l))/(2*D.l)+1;
            I xd=proj(Q,x,D),xm=half(D);
            I yb=ht(a,xb+xm),yd=ht(x,xd-xm);
            if(!yb.meet(ht(b,xb-xm))||!yd.meet(ht(Q,xd+xm)))return false;
            if(!u.meet(norm(xd-xb,yb+yd)))return false;
        }
        return true;
    }
    void dump() const {
        for(auto *p:{e,d}){
            for(int i=0;i<5;i++)printf(" [%lld,%lld]",p[i].l,p[i].h);
            puts("");
        }
    }
};

struct Pattern{int edges[5],n;};
vector<Pattern> patterns[32];
static void init(){
    for(int m=1;m<=31;m++){
        vector<int>a;
        for(int i=0;i<5;i++)if((m>>i)&1)a.push_back(i);
        auto b=a;
        do {
            Pattern p{};
            // Discard permutations with an even cycle of length four.
            int perm[5]={0,1,2,3,4};
            for(int t=0;t<(int)a.size();t++){
                int i=a[t],j=b[t];
                perm[i]=j;
                if(i>j)swap(i,j);
                p.edges[p.n++]=5*i+j;
            }
            bool skip=false;
            for(int i:a)if(perm[perm[i]]!=i&&perm[perm[perm[perm[i]]]]==i)skip=true;
            if(skip)continue;
            sort(p.edges,p.edges+p.n);
            if(none_of(patterns[m].begin(),patterns[m].end(),[&](const Pattern&r){return equal(p.edges,p.edges+p.n,r.edges);}))
                patterns[m].push_back(p);
        }while(next_permutation(b.begin(),b.end()));
    }
}

struct Table {
    I v[25]{};
    Z F[32]{};
    explicit Table(const Frame&p){
        for(int i=0;i<5;i++){
            int j=(i+1)%5,k=(i+2)%5;
            v[5*i+j]=v[5*j+i]=p.e[i];
            v[5*i+k]=v[5*k+i]=p.d[i];
        }
        for(int m=1;m<=31;m++)F[m]=-INF;
    }
    bool diameter(int m){
        Z cost[6];
        fill(cost,cost+6,INF);
        for(auto&p:patterns[m]){
            Z total=0,dec[5];int size=0;
            for(int i=0;i<p.n;i++){
                int id=p.edges[i];
                if(id%6==0){total+=2*N;continue;}
                auto [l,h]=v[id];total+=l;
                if(h>N){
                    int a=size++;
                    while(a&&dec[a-1]<h+l){dec[a]=dec[a-1];--a;}
                    dec[a]=h+l;
                }
            }
            cost[0]=min(cost[0],total);
            for(int k=1;k<=size;k++) {
                total-=dec[k-1];cost[k]=min(cost[k],total);
            }
        }
        F[m]=cost[0];
        // c a_k > (2-kc)T for all k
        Z upper=min(45*cost[0],126*cost[1]); // 70 T
        if(upper<=140*N)return false;
        for(int k=2;k<=5;k++)if(-630*cost[k]>=upper*(9*k-14))return false;
        return true;
    }
    Z value(int m){
        if(F[m]!=-INF)return F[m];
        Z f=INF;
        for(auto&p:patterns[m]){
            Z total=0;
            for(int i=0;i<p.n;i++){
                int id=p.edges[i];total+=id%6==0?2*N:v[id].l;
            }
            f=min(f,total);
        }
        return F[m]=f;
    }
    bool radial(int m,int root){
        Z f=value(m), r=9*f-7*N; // 14 R
        if(r<=0)return false;
        for(int j=m;j;j=(j-1)&m){
            Z cost=7*(value(m^j)-f);
            for(int i=0;i<5;i++)if((j>>i)&1)cost+=r-14*v[root*5+i].h;
            if(cost<=0)return false;
        }
        return true;
    }
};

struct Stats{Z calls,invalid,path,full,four,radial,depth;}st{};
static Z budget;
static int allow;
static bool search(Frame p,int depth){
    if(++st.calls>budget){p.dump();return false;}
    st.depth=max<Z>(st.depth,depth);
    for(int j=0;j<3;j++)if(!p.improve()){++st.invalid;return true;}
    for(int i=0;i<5;i++){
        Z s=p.e[i].l+p.e[(i+2)%5].l;
        if(11*s>7*(p.d[i].h+p.d[(i+1)%5].h)&&2*s+7*p.e[(i+1)%5].l>7*p.d[(i+3)%5].h){
            ++st.path;return true;
        }
    }
    Table w(p);
    if(w.diameter(ALL)){++st.full;return true;}
    if(allow>=1)for(int i=0;i<5;i++)if(w.diameter(ALL^(1<<i))){++st.four;return true;}
    if(allow>=2){
        bool won=true;
        for(int i=0;i<5;i++) {
            bool ok=w.radial(ALL,i);
            for(int j=0;j<5&&!ok;j++)ok=w.radial(ALL^(1<<j),i);
            if(!ok){won=false;break;}
        }
        if(won){++st.radial;return true;}
    }
    Z best=0;I *opt=nullptr;
    for(int j=0;j<5;j++){
        for(auto a:{p.e,p.d}){
            int wt=(a==p.e?11:6);
            Z wid=a[j].h-a[j].l;
            if(wid>1&&wt*wid>best){best=wt*wid;opt=a+j;}
        }
    }
    if(!opt||depth>260){p.dump();return false;}
    Z mid=(opt->l+opt->h)/2,hi=opt->h;
    opt->h=mid;
    if(!search(p,depth+1))return false;
    *opt={mid,hi};
    return search(p,depth+1);
}
int main(int argc,char**argv){
    budget=argc>1?atoll(argv[1]):750000;
    allow=argc>2?atoi(argv[2]):2;
    init();Frame p{};
    for(int i=0;i<5;i++)p.e[i]={3*N/8,N},p.d[i]={C,2*N};
    bool ok=search(p,0);
    printf("passed=%d calls=%lld invalid=%lld path=%lld full=%lld four=%lld radial=%lld depth=%lld\n",ok,st.calls,st.invalid,st.path,st.full,st.four,st.radial,st.depth);
    return ok?0:2;
}
