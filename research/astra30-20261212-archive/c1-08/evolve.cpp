#include "colgame.h"
using M=array<U,4>;
mt19937 rng(267371);
struct Spec {
 Game g;
 M p;
 int score=0;
 string key()const{
    string s=g.code();s.resize(s.size()+sizeof(M));memcpy(&s[s.size()-sizeof(M)],p.data(),sizeof(M));return s;
 }
};
struct Evol {
 Eval<4,12>a;
 Eval<5,12>b;
 int n=0;
 int best=100,bestpairs=0,common=1;
 long long tests=0,pr=0,st=0,tries=0;
 unordered_set<string> cache;
 vector<Spec>popul;
 void show(const Spec&t,bool details=false){
    cout<<t.score<<" "<<t.g.code();
    for(U x:t.p)cout<<" "<<x;
    if(details)cout<<" tests "<<tests<<" hits "<<st<<" cpu "<<clock()*1./CLOCKS_PER_SEC;
    cout<<endl;
 }
 int score(const Spec&s,int limit){
    auto g=s.g;auto p=s.p;
    a.set(g);b.set(g);
    int u=g.n-1;U x=1u<<u;
    auto rest=g.all^x;
    M q=p;q[0]=g.e[u];for(U &z:q)z&=rest;
    sort(q.begin(),q.end());
    if(!a.solve(rest,q,true))return 999;
    pr++;
    if(b.solve(rest,{0,q[0],q[1],q[2],q[3]},true))return 999;
    st++;
    // Every old legal move must win for Alice.
    int bad=0,vertices=0;
    for(int i=0;i<g.n;i++){
      bool seen=false;
      for(int c=0;c<4;c++){
         if((p[c]>>i&1)||(c>0&&p[c]==p[c-1]))continue;
         if(!a.after(g.all,p,false,i,c)){
            if(!seen)vertices++;
            seen=true;bad++;
            if(bad+vertices>limit)return 999;
         }
      }
    }
    return bad+vertices;
 }
 void submit(Spec s,int cap){
    tries++;
    for(int i=0;i<common;i++)s.p[i]=0;
    sort(s.p.begin(),s.p.end());
    if(!cache.insert(s.key()).second)return;
    tests++;
    if(cache.size()>240000)cache.clear();
    s.score=score(s,cap);
    if(s.score>cap)return;
    if(s.score<best){best=s.score;bestpairs=0;show(s,true);}
    else if(s.score==best&&++bestpairs<=6)show(s,true);
    if(best==0)exit(0);
    popul.push_back(s);
    if(popul.size()>=1300){
       shuffle(popul.begin(),popul.end(),rng);
       nth_element(popul.begin(),popul.begin()+700,popul.end(),[](const Spec&a,const Spec&b){return a.score<b.score;});
       popul.resize(700);
    }
 }
 void seed(Game g,M p,int extra,int count){
    // Last vertex of spec is a restored Bob move using a common old color.
    for(int z=0;z<count;z++){
      Spec s;s.g=g;auto f=p;
      for(int i=0;i<extra;i++){
        int v=s.g.n++;
        s.g.all|=1u<<v;
        U density=rng()%3;
        for(int j=0;j<v;j++)if(rng()%10<density)s.g.edge(j,v);
        U pat=rng()%15;
        for(int j=0;j<4;j++)if(pat>>j&1)f[j]|=1u<<v;
      }
      int u=s.g.n++;s.g.all|=1u<<u;
      int c=z%4;BITS(t,f[c])s.g.edge(u,idx(t));
      swap(f[c],f[0]);f[0]=0;
      int mask=(z/4)%8;
      for(int j=1;j<4;j++)if(mask>>(j-1)&1)f[j]|=1u<<u;
      s.p=f;submit(s,goodcap());
    }
 }
 int goodcap(){return best+max(6,best/4);}
 void init(int size){
   n=size;
   string line;ifstream fp("A1");
   while(getline(fp,line)){
     int d;string code;istringstream l(line);Game g;M p;
     l>>d>>code>>p[0]>>p[1]>>p[2]>>p[3];g.g6(code);
     seed(g,p,n-8,(n==8?32:8));
   }
   if(n>=12){
    ifstream fa("arm.out");
    while(getline(fa,line)){
      istringstream l(line);string id,code;Game g;int k,mask,wait;U X,Y,S,T;
      if(!(l>>id>>code>>k>>X>>Y>>S>>T>>mask>>wait))continue;
      g.g6(code);
      if(g.n+1>n)continue;
      M p={0,X|Y,S|T,S|T};
      for(int c=0;c<3;c++)if(!(mask>>c&1))p[c+1]|=1u<<(g.n-1-wait);
      seed(g,p,n-g.n-1,32);
    }
   }
   log();
 }
 void log(){cerr<<"n "<<n<<" best "<<best<<" pool "<<popul.size()<<" trials "<<tries<<" tests "<<tests<<" A "<<pr<<" new "<<st<<" cpu "<<clock()*1./CLOCKS_PER_SEC<<endl;}
 void go(int times){
   for(int rep=0;rep<times&&!popul.empty();rep++){
     int idx=rng()%popul.size(), rounds=rng()%8;
     for(int j=0;j<rounds;j++){
        int y=rng()%popul.size();if(popul[y].score<popul[idx].score)idx=y;
     }
     Spec s=popul[idx];
     int d=1+rng()%4;
     if(rng()%10==0)d+=rng()%8;
     for(int i=0;i<d;i++){
         int v=rng()%n,w=rng()%n;
         auto c=common+rng()%(4-common);
         if(rng()%2==0&&v!=w)s.g.toggle(v,w);
         else if(rng()%12>1)s.p[c]^=1u<<v;
         else{
             for(int j=0;j<n;j++)if(j!=v&&((s.p[c]>>j&1)!=(s.g.e[v]>>j&1)))s.g.toggle(v,j);
         }
     }
     submit(s,goodcap());
     if(rep%50000==49999)log();
   }
   log();
 }
};
int main(int argc,char**argv){Evol e;e.common=atoi(argv[2]);rng.seed(81761+atoi(argv[1]));e.init(atoi(argv[1]));e.go(atoi(argv[3]));}
