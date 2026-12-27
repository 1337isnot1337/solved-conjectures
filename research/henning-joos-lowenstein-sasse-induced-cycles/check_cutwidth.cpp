// Connected or unrestricted vertex orders of bounded cutwidth.
// Independent grouped-port transfer for the cubic induced cycle conjecture.
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdlib>
#include <deque>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using V=vector<int>;
const int no=-1000000;
int K, cap, connected;
int power3(int m){ int x=1;while(m--) x*=3; return x;}
int rankword(const V& w){ int k=0;for(int x:w) k=3*k+x;return k;}
string str(const V& p){string s; for(int i:p)s+=char(i+'0'); return s.empty()?string("closed"):s;}
int exterior(int d,int y){return d==1 ? (y==2):y;}
struct Shape;
struct Transfer {Shape* out; int mask; vector<V> terms;};
struct Row {V val, ordered; long long sum; int n; bool live=true; int id,prev,mask;};
struct Shape {
    V p,index;
    vector<V> words,perms;
    vector<Transfer> ops;
    bool ready=false;
    vector<Row*> family;
    void setup(V q) {
        p=q; int m=p.size();
        index=V(power3(m),-1);
        for(int j=0;j<(int)index.size();++j){
            int v=j,parity=0; V y(m);
            for(int i=m-1;i>=0;--i){
                y[i]=v%3;v/=3;
                if(p[i]==3 && y[i]==1){parity=-1;break;}
                parity+=exterior(p[i],y[i]);
            }
            if(parity%2!=0)continue;
            index[j]=words.size();words.push_back(y);
        }
        V perm(m); iota(perm.begin(),perm.end(),0);
        do {
            bool ok=true;for(int i=0;i<m;++i) if(p[perm[i]]!=p[i]){ok=false;break;}
            if(!ok)continue;
            V r;
            for(auto &y:words){
                int v=0; for(int i:perm) v=3*v+y[i];
                assert(index.at(v)>=0);r.push_back(index[v]);
            }
            perms.push_back(r);
        }while(next_permutation(perm.begin(),perm.end()));
    }
    int size()const{return accumulate(p.begin(),p.end(),0);}
};
map<V,Shape> types;
Shape* shape(const V& p){
    auto it=types.try_emplace(p);
    if(it.second)it.first->second.setup(p);
    return &it.first->second;
}
void rules(Shape& x) {
    if(x.ready)return;
    x.ready=true;
    const V &p=x.p; int m=p.size();
    for(int mask=0;mask<(1<<m);++mask){
        int h=popcount((unsigned)mask);
        if((connected && m && !h)||h>3||x.size()+3-2*h>K)continue;
        // Record new group ordering, including the new vertex m.
        vector<pair<int,int>> order;
        for(int i=0;i<m;i++){
            int d=p[i]-((mask>>i)&1);
            if(d)order.push_back({d,i});
        }
        if(h!=3)order.push_back({3-h,m});
        sort(order.begin(),order.end());
        V q, pos(m+1,-1);
        for(auto [d,i]:order){pos[i]=q.size();q.push_back(d);}
        Shape* out=shape(q);Transfer r{out,mask,{}};
        for(const V& y:out->words){
            V terms;
            int last=pos[m]<0?0:y[pos[m]], ext=exterior(3-h,last);
            for(int sub=mask;;sub=(sub-1)&mask) {
                int deg=popcount((unsigned)sub)+ext;
                bool valid=deg==0||deg==2;
                if(3-h==1&&last==0&&deg)valid=false;
                if(3-h>=2&&last==0&&deg)valid=false;
                int idx=0;
                for(int i=0;valid&&i<m;i++){
                    int z=pos[i]<0?0:y[pos[i]];
                    if(mask>>i&1){
                        int on=(sub>>i)&1, f=exterior(p[i]-1,z);
                        if(p[i]==1) z=on?2:deg==0?1:0;
                        else if(p[i]==2) {
                            // If residual single port is forbidden, the old vertex must be out.
                            if((on&&z==0)||(!on&&deg&&f))valid=false;
                            z=on+f;
                        } else {
                            // Unexposed internal edges cannot exist at an old triple.
                            if((on+f!=0&&on+f!=2)||(!on&&deg&&f))valid=false;
                            z=on+f;
                        }
                    }
                    idx=3*idx+z;
                }
                if(valid){
                    int a=x.index.at(idx);assert(a>=0);
                    terms.push_back(2*a+(deg==2));
                }
                if(sub==0)break;
            }
            r.terms.push_back(terms);
        }
        x.ops.push_back(move(r));
    }
}
bool below(const V& a,const V& b){for(int i=0;i<(int)a.size();++i)if(a[i]>b[i])return false;return true;}
bool dominates(const Shape& x,const Row& a,const Row& b){
    if(a.sum>b.sum||a.val.front()>b.val.front()||!below(a.ordered,b.ordered))return false;
    for(auto& perm:x.perms){
        int i=0;
        while(i<(int)perm.size()&&a.val[i]<=b.val[perm[i]])++i;
        if(i==(int)perm.size())return true;
    }
    return false;
}
deque<Row> all;
deque<pair<Shape*,Row*>> Q;
long long tries=0,processed=0;
void push(Shape* s,V val,int n,int prev,int mask) {
    ++tries;
    if(cap>0) {
        int mx=cap-((cap-n)&1);
        for(int& a:val) a=a>mx?mx:a< -mx?no:a;
    }
    V ord=val;sort(ord.begin(),ord.end());
    long long sum=accumulate(ord.begin(),ord.end(),0LL);
    Row r{move(val),move(ord),sum,n,true,(int)all.size(),prev,mask};
    auto& fam=s->family;
    for(auto a:fam)if(dominates(*s,*a,r))return;
    int k=0;
    for(auto a:fam){
        if(dominates(*s,r,*a))a->live=false;
        else fam[k++]=a;
    }
    fam.resize(k); all.push_back(move(r)); Row* ptr=&all.back(); fam.push_back(ptr);
    if(s->p.empty()){
        cout<<"closed n="<<n<<" min="<<ptr->val[0]<<" trace";
        for(Row* t=ptr;t->prev>=0;t=&all[t->prev])cout<<' '<<t->mask;
        cout<<endl;
        if(ptr->val[0]<0)exit(2);
    }else Q.push_back({s,ptr});
}
int main(int argc,char** argv){
    assert(argc>=4);
    K=atoi(argv[1]);connected=atoi(argv[2]);cap=atoi(argv[3]);
    Shape* empty=shape({});
    rules(*empty);
    assert(empty->ops.size()==1);
    all.push_back({{0},{0},0,0,true,0,-1,-1});
    Q.push_back({empty,&all.back()});
    int last=-1;
    while(!Q.empty()){
        auto [x,r]=Q.front();Q.pop_front();
        if(!r->live)continue;
        if(r->n>last){
            last=r->n;
            cerr<<"depth="<<last<<" tries="<<tries<<" kept="<<all.size()<<" queue="<<Q.size()<<endl;
        }
        ++processed; rules(*x);
        for(const auto& o:x->ops){
            V z;
            for(const auto& a:o.terms){
                int best=no;
                for(int t:a){int v=r->val[t/2];if(v!=no)best=max(best,v+(t%2?1:-1));}
                z.push_back(best);
            }
            push(o.out,move(z),r->n+1,r->id,o.mask);
        }
    }
    long long count=0;
    for(const auto& [p,t]:types){
        count+=t.family.size();
        cout<<"class "<<str(p)<<' '<<t.family.size()<<endl;
        if(t.size()<=2){
            for(auto r:t.family){cout<<"  n="<<r->n;for(int u:r->val)cout<<' '<<u;cout<<endl;}
        }
    }
    cout<<"Done "<<K<<' '<<connected<<' '<<cap<<" candidates="<<tries<<" processed="<<processed<<" kept="<<count<<endl;
}
