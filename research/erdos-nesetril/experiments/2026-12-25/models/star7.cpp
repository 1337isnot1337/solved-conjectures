#include <algorithm>
#include <array>
#include <bit>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using U=unsigned long long;
int pc(U m){return popcount(m);}
#define EACH(i,S) for (U m##i=(S),i;m##i&&(i=countr_zero(m##i),1);m##i&=m##i-1)
struct Edge {int a,b;U mask;};
U bit(int i){return 1ull<<i;}
Edge E(int i,int j){return {i,j,bit(i)|bit(j)};}
struct G {
 U adj[44]={};
 void join(int i,int j){adj[i]|=bit(j);adj[j]|=bit(i);}
 int loss(int a,int b)const{
   int cost=5*pc(adj[a]&adj[b]);
   U S=(adj[a]|adj[b])&~(bit(a)|bit(b));
   while(S){int x=countr_zero(S);S&=S-1;cost+=pc(adj[x]&S);}
   return cost;
 }
 int loss(Edge e)const{return loss(e.a,e.b);}
 bool see(int i,Edge e)const{return adj[i]&e.mask;}
 bool conflict(Edge e,Edge f)const{return see(e.a,f)||see(e.b,f);}
};
long long leaves=0,nodes=0,roots=0,hi=0;
int K=33,L=7;
constexpr int UNIT=10000000;
int wt[45];
int best=0;
int from=0,to=1023;
vector<array<int,32>> autos;
int cnt[32]={};
int cap[5];
int J=0;

struct Search {
 int n,i,m;
 U T;
 vector<Edge> B,Q,choices;
 int r[44]={};
 int arm=0;
 bool viable(const G& g){
   int score=wt[g.loss(5,i)];
   for(auto f:B)score+=wt[g.loss(f)]*(2-(!(f.mask&bit(i))&&g.see(i,f)));
   if(score<=2*UNIT)return false;
   for(auto f:Q)if(r[f.a]+r[f.b]>m||g.loss(f)>L)return false;
   return true;
 }
 bool solve(const G& g,int pos,int free){
   int w=0;
   for(auto f:Q)w+=wt[g.loss(f)];
   if(w>2*UNIT){
     if(hi<3){
       printf("Witness %d %.6f T=%llx i=%d",n,w/(1.*UNIT),(unsigned long long)T,i);
       for(auto f:Q)printf(" (%d,%d,%d)",f.a,f.b,g.loss(f));
       printf("\n");
       for(int x=0;x<free;x++)printf(" %llx",(unsigned long long)g.adj[x]);
       printf("\n");fflush(stdout);
     }
     return true;
   }
   int cap0=0;
   EACH(x,g.adj[i]&~63ull)cap0+=5-r[x];
   if(w+cap0*wt[0]<=2*UNIT)return false;
   for(int j=pos;j<int(choices.size());j++){
    auto e=choices[j];
    if(e.b>free || r[e.a]>=5 || r[e.b]>=5 || r[e.a]+r[e.b]+2>m)continue;
    G g2=g;
    if(!(g.adj[e.a]&bit(e.b))){
      if(pc(g.adj[e.a])==5||pc(g.adj[e.b])==5)continue;
      g2.join(e.a,e.b);
    }
    ++r[e.a];++r[e.b];Q.push_back(e);
    bool ok=connect(g2,j+1,free+(e.b==free),0);
    --r[e.a];--r[e.b];Q.pop_back();
    if(ok)return true;
   }
   return false;
 }
 bool connect(const G& g,int pos,int free,int k){
   if(!viable(g))return false;
   Edge e=Q.back();
   for(;k+1<int(Q.size());k++){
     Edge f=Q[k];
     if(g.conflict(f,e))continue;
     EACH(x,e.mask)EACH(y,f.mask)if(y>=6&&pc(g.adj[x])<5&&pc(g.adj[y])<5){
       G g2=g;g2.join(x,y);
       if(connect(g2,pos,free,k+1))return true;
     }
     return false;
   }
   return solve(g,pos,free);
 }
 bool run(const G& g,int nn,int ii,U tt,int mm,Edge* data,U keep){
    n=nn;i=ii;m=mm;T=tt;
    EACH(x,T)Q.push_back(E(5,x));
    EACH(x,keep)B.push_back(data[x]),Q.push_back(data[x]);
    for(auto e:Q)++r[e.a],++r[e.b];
    if(!viable(g))return false;
    for(int x=6;x<n;x++){
      for(int y=x+1;y<n+16;y++){
        if(((g.adj[x]|g.adj[y])&T)==T)choices.push_back(E(x,y));
      }
    }
    return solve(g,0,n);
 }
};

void process(const G& g,int n,Edge *data,int c,int h,int *arms,int k,U keep){
 ++nodes;
 int W=0;
 int cost[5]={};
 int maxw=-100*UNIT,valid=0;
 for(int z=0;z<k;z++){
  int i=arms[z];int loss=g.loss(5,i);
  if(loss<=L)valid|=1<<i,cost[i]=wt[loss];
 }
 if(!valid)return;
 int vals[32]={};
 for(int j=0;j<c;j++)if((keep>>j)&1){
   Edge e=data[j];
   if(j>=h){
    U need=0;
    for(int l=0;l<h;l++) if((keep&bit(l))&&!g.conflict(e,data[l])){
      if(e.b<6||data[l].b<6||pc(g.adj[data[l].b])>=5){need=~0u;break;}
      need|=bit(data[l].b);
    }
    if(pc(g.adj[e.b])+pc(need)>5){keep^=bit(j);continue;}
   }
   int w=wt[g.loss(e)];vals[j]=w;
   if(!w){if(j<h)return;keep^=bit(j);continue;}
   W+=w;
   EACH(i,valid)if(!(e.mask&bit(i))&&g.see(i,e))cost[i]-=w;
 }
 EACH(i,valid)maxw=max(maxw,cost[i]);
 int obj=2*W+maxw;
 if(obj<=2*UNIT)return;
 while(h<c&&!(keep&bit(h)))h++;
 if(h==c){
    int deg[26]={},mx=0;
    for(int j=0;j<c;j++)if(keep&bit(j))deg[data[j].a]++,deg[data[j].b]++;
    for(int j=0;j<c;j++)if(keep&bit(j))mx=max(mx,deg[data[j].a]+deg[data[j].b]);
    int score=-1,win=-1;
    EACH(i,valid){
     if(2*W+cost[i]<=2*UNIT)continue;
     U allowed=0;
     EACH(z,valid)if(deg[z]<=deg[i])allowed|=bit(z);
     if(pc(allowed)+deg[i]+1<mx)continue;
     for(U T=allowed;T;T=(T-1)&allowed){
       if(!(T&bit(i)))continue;
       int a=pc(T),m=a+deg[i]+1,armW=0;
       if(m<mx)continue;
       int r[26]={},avail[26]={};
       for(int x=0;x<n;x++)r[x]=deg[x]+int(bool(T&bit(x))),avail[x]=5-r[x];
       EACH(z,T)armW+=wt[g.loss(5,z)];
       bool ok=true;
       EACH(l,keep){
         auto e=data[l];int spare=m-r[e.a]-r[e.b]; if(spare<0){ok=false;break;}
         avail[e.b]=min(avail[e.b],spare);
       }
       if(!ok)continue;
       int fu=50,sums[5]={};
       for(int x=6;x<n;x++){
        if(!avail[x])continue;
        int possible=0;
        if((g.adj[x]&T)==T)possible=avail[x]*wt[0];
        else {
         for(int y=6;y<n;y++)if(y!=x&&avail[y]&&((g.adj[x]|g.adj[y])&T)==T&&r[x]+r[y]+2<=m){
          G tmp=g;
          if(!(g.adj[x]&bit(y))){
           if(pc(g.adj[x])==5||pc(g.adj[y])==5)continue;
           tmp.join(x,y);
          }
          int l=tmp.loss(x,y);if(l>L)continue;
          int newscore=wt[tmp.loss(5,i)];
          EACH(z,keep){
           auto e=data[z];
           int mult=2-(!(e.mask&bit(i))&&g.see(i,e));
           newscore+=mult*wt[tmp.loss(e)];
          }
          if(newscore>2*UNIT)possible+=wt[l];
         }
        }
        EACH(z,T&g.adj[x])sums[z]+=min(possible,avail[x]*wt[0]);
       }
       fu=50*UNIT;
       EACH(z,T)fu=min(fu,sums[z]);
       if(W+armW+fu<=2*UNIT)continue;
       if(!Search().run(g,n,i,T,m,data,keep))continue;
       if(2*W+cost[i]>score)score=2*W+cost[i],win=i;
     }
    }
    if(score<=2*UNIT)return;
    obj=score;
    valid=1<<win;
    ++hi;
    if(obj>best){
     printf("new %.6f B=%.6f J=%d arms=%u [",obj/(2.*UNIT),W/(1.*UNIT),J,valid);
     for(int x=6;x<n;x++)printf(" %llx",g.adj[x]&31);
     printf(" ] edges:");
     for(int j=0;j<c;j++)if(keep&bit(j))printf(" %d-%d(%d)",data[j].a,data[j].b,g.loss(data[j]));
     printf("\n");fflush(stdout);best=obj;
    }
    return;
 }
 Edge a=data[h];
 G g2=g;
 bool ok=true;
 if(a.b>6 && (g.adj[a.b]&31)==(g.adj[a.b-1]&31)){
   U prev=0,cur=0;
   for(int j=0;j<h;j++)if((keep&bit(j))&&data[j].a<=a.a){
      if(data[j].b==a.b-1)prev|=bit(data[j].a);
      if(data[j].b==a.b)cur|=bit(data[j].a);
   }
   if((prev&(bit(a.a)-1))==cur && !(prev&bit(a.a)))ok=false;
 }
 for(int j=0;j<h;j++)if(keep&bit(j)){
   Edge b=data[j];
   if(!g2.conflict(a,b)){
      if(a.b<6||b.b<6||pc(g2.adj[a.b])>=5||pc(g2.adj[b.b])>=5){ok=false;break;}
      g2.join(a.b,b.b);
   }
 }
 if(ok)process(g2,n,data,c,h+1,arms,k,keep);
 if(obj-vals[h]>2*UNIT)process(g,n,data,c,h+1,arms,k,keep^bit(h));
}
void scan(G g){
 ++leaves;
 for(auto& perm:autos){
   for(int s=31;s>0;s--)if(cnt[s]!=cnt[perm[s]]){
     if(cnt[s]<cnt[perm[s]])return;
     break;
   }
 }
 ++roots;
 int n=6;
 for(int m=31;m>=1;m--)for(int l=0;l<cnt[m];l++){
   EACH(i,m)g.join(i,n);
   n++;
 }
 Edge data[32];int arms[5],k=0,c=0;
 for(int i=0;i<5;i++){
   if(g.loss(5,i)<=L)arms[k++]=i;
   EACH(j,g.adj[i])if((int)j>i&&j!=5&&g.loss(i,j)<=L)data[c++]=E(i,j);
 }
 if(2*c*wt[0]+wt[0]<=2*UNIT||!k)return;
 sort(data,data+c,[&](Edge e,Edge f){return tuple(pc(g.adj[e.b]),e.b,e.a)<tuple(pc(g.adj[f.b]),f.b,f.a);});
 process(g,n,data,c,0,arms,k,bit(c)-1);
}
void fillrows(G g,int j){
 if(j==0){
   for(int i=0;i<5;i++)cnt[bit(i)]=cap[i];
   scan(g);return;
 }
 if(pc(j)<2){fillrows(g,j-1);return;}
 int lim=5;
 EACH(i,j)lim=min(lim,cap[i]);
 for(int l=0;l<=lim;l++){
    cnt[j]=l;fillrows(g,j-1);
    EACH(i,j)cap[i]--;
 }
 EACH(i,j)cap[i]+=lim+1;
 cnt[j]=0;
}
void run(int t){
 G g;
 int h=0;
 for(int i=0;i<5;i++){
   g.join(i,5);
   for(int j=0;j<i;j++,h++)if(t>>h&1)g.join(i,j);
 }
 autos.clear();int p[]={0,1,2,3,4};
 do{
  int t1=0,a=0;
  for(int i=0;i<5;i++)for(int j=0;j<i;j++,a++)if(g.adj[p[i]]&bit(p[j]))t1|=bit(a);
  if(t1<t)return;
  if(t1==t){
    array<int,32> pp{};
    for(int m=1;m<32;m++)EACH(i,m)pp[m]|=bit(p[i]);
    autos.push_back(pp);
  }
 }while(next_permutation(p,p+5));
 for(int i=0;i<5;i++)cap[i]=5-pc(g.adj[i]);
 J=t;
 fillrows(g,31);
 printf("J=%d leaves %lld roots %lld nodes %lld hi %lld best %.5f\n",t,leaves,roots,nodes,hi,best/(2.*UNIT));fflush(stdout);
}
int main(int argc,char** argv){
 if(argc>1)K=atoi(argv[1]);L=40-K;
 if(argc>2)from=atoi(argv[2]);if(argc>3)to=atoi(argv[3]);
 for(int l=0;l<=L;l++)wt[l]=(3*UNIT-1)/(3*(3*K/2-40+l)-1)+1;
 for(int t=from;t<=to;t++)run(t);
}
