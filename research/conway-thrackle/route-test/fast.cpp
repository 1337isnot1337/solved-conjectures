// Exact reachability in the adjacent-edge relaxation, for one labeled map.
// A state remembers the preceding route and the parity of the length.
// Program reads face walks from stdin. Each bank has an integer name,
// with the opposite bank obtained by toggling its low bit in the input.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <deque>
#include <iostream>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>
using namespace std;
constexpr int MAXD=540, MAXE=18;
using Word=basic_string<char16_t>;
struct Map {
    int n=0,h=0,nf=0;
    int lab[MAXD],rev[MAXD],succ[MAXD],orig[MAXD];
    int first[MAXD],face[MAXD],at[MAXD],prev[MAXD];
    int a[MAXD][MAXE],b[MAXD][MAXE],cnt[MAXD];
    void init() {
        assert(0<n && n<MAXD && h<MAXE);
        fill(face,face+n,-1);
        nf=0;
        for(int d=0;d<n;++d) {
            assert(rev[rev[d]]==d && lab[rev[d]]==lab[d]);
            if(face[d]!=-1) continue;
            first[nf]=d;
            cnt[nf]=0;
            int q=d,p=1;
            do {
                assert(face[q]==-1);
                face[q]=nf;
                at[q]=p;
                p+=2;
                prev[succ[q]]=q;
                q=succ[q];
            }while(q!=d);
            ++nf;
        }
    }
    bool fits(int f,int p,int q) const {
        if(p<0) return true;
        if(q<p) swap(p,q);
        for(int i=0;i<cnt[f];++i)
            if((p<a[f][i] && a[f][i]<q)!=(p<b[f][i] && b[f][i]<q)) return false;
        return true;
    }
    struct Route {
        char16_t side[MAXE];
        int len=0;
        Word word() const {return Word(side,side+len);}
    };
    template<class F>
    bool visit(int f,int p,int mask,int terminal,int last,Route& r,F& put) {
        // terminal=-1 means no final corner requested. Otherwise the last
        // step may finish at terminal instead of crossing its incident edge.
        if(terminal>=0 && mask==last && f==face[terminal] &&
           fits(f,p,at[terminal]-1) && put(r,true)) return true;
        if(!mask) return put(r,false);
        int d=first[f];
        do {
            int bit=1<<lab[d];
            if((mask&bit)&&fits(f,p,at[d])){
                if(p>=0) {
                    int i=cnt[f]++;
                    a[f][i]=p;b[f][i]=at[d];
                }
                r.side[r.len++]=orig[d];
                int e=rev[d];
                bool ok=visit(face[e],at[e],mask^bit,terminal,last,r,put);
                --r.len;
                if(p>=0) --cnt[f];
                if(ok) return true;
            }
            d=succ[d];
        }while(d!=first[f]);
        return false;
    }
    template<class F>
    bool enumerate(int mask,int s,int terminal,F put) {
        Route r;
        int last=terminal>=0 ? 1<<lab[terminal] : 0;
        if(s>=0) return visit(face[s],at[s]-1,mask,terminal,last,r,put);
        for(int f=0;f<nf;++f)
            if(visit(f,-1,mask,terminal,last,r,put)) return true;
        return false;
    }
    // Split every crossed segment and insert the bank pairs of the route.
    // j=h is the new edge. Return the outward bank at its free end.
    int insert(const Word& route,int start,Map& out) const {
        int after[MAXD];
        out.h=h+1;
        out.n=n;
        assert(n+4*(int)route.size()+2<MAXD);
        for(int i=0;i<n;++i){
            after[i]=i;
            out.orig[i]=i;
            out.lab[i]=lab[i];
            out.rev[i]=rev[i];
            out.succ[i]=succ[i];
            out.prev[i]=prev[i];
        }
        for(int d:route){
            for(int i:{d,rev[d]}){
                int s=out.n++;
                after[i]=s;
                out.orig[s]=i;
                out.succ[i]=s;
                out.succ[s]=succ[i];
                out.prev[s]=i;
                out.prev[succ[i]]=s;
                out.lab[s]=lab[i];
                out.rev[s]=rev[i];
                out.rev[rev[i]]=s;
            }
        }
        int source=start, tip=-1;
        for(int t=0;t<=(int)route.size();++t){
            int target=t<(int)route.size()?after[route[t]]:-1;
            int x=out.n++,y=out.n++;
            out.lab[x]=out.lab[y]=h;
            out.orig[x]=out.orig[y]=-1;
            out.rev[x]=y;out.rev[y]=x;
            if(source>=0){
                out.succ[out.prev[source]]=x;
                out.succ[y]=source;
            }else out.succ[y]=x;
            if(target>=0){
                out.succ[out.prev[target]]=y;
                out.succ[x]=target;
                source=after[rev[route[t]]];
            }else{
                out.succ[x]=y;
                tip=y;
            }
        }
        out.init();
        return tip;
    }
};

struct Search {
    Map base,panel;
    int id,p,q,full;
    long long moves=0,states=0;
    bool read() {
        int nf;
        if(!(cin>>id>>base.h>>p>>q>>nf)) return false;
        assert(base.h<MAXE-1 && base.h>1);
        full=(1<<base.h)-1;
        int n=0;
        for(int i=0;i<nf;++i){
            int len;
            cin>>len;
            int first=-1,before=-1;
            for(int j=0;j<len;++j){
                int d,lab;
                cin>>d>>lab;
                assert(0<=d && d<MAXD && lab>=0 && lab<base.h);
                base.lab[d]=lab;base.orig[d]=d;base.rev[d]=(d^1);
                if(j>0) base.succ[before]=d;
                else first=d;
                before=d;
            }
            base.succ[before]=first;
            n+=len;
        }
        base.n=n;
        base.init();
        assert(base.nf==nf && base.lab[p]!=base.lab[q]);
        return true;
    }
    struct State {
        Word key;
        unsigned char seen=0;
        int parent[3]={-1,-1,-1};
        int depth[3]={0,0,0};
        int close=-1;
        vector<int> next;
    };
    int run(bool trace) {
        unordered_map<Word,int> names;
        deque<State> all;
        deque<pair<int,int>> todo;
        auto intern=[&](const Word& key){
            auto m=names.emplace(key,(int)all.size());
            if(m.second){all.emplace_back();all.back().key=key;}
            return m.first->second;
        };
        base.enumerate(full^(1<<base.lab[p]),p,-1,[&](const Map::Route& r,bool){
            int i=intern(r.word());
            all[i].seen=1;
            all[i].depth[0]=1;
            todo.emplace_back(i,0);
            return false;
        });
        while(!todo.empty()){
            auto [i,c]=todo.front();
            todo.pop_front();
            State& s=all[i];
            if(s.close<0){
                int tip=base.insert(s.key,c==0?p:-1,panel);
                ++states;
                s.close=0;
                panel.enumerate(full,tip,q,[&](const Map::Route& r,bool last){
                    if(last){s.close=1;return c==2;}
                    ++moves;
                    s.next.push_back(intern(r.word()));
                    return false;
                });
                sort(s.next.begin(),s.next.end());
                s.next.erase(unique(s.next.begin(),s.next.end()),s.next.end());
            }
            if(c==2&&s.close){
                if(trace){
                    int u=i,t=c;
                    cerr<<"trace "<<id;
                    while(u>=0){
                        cerr<<" |";
                        for(int d:all[u].key) cerr<<' '<<d;
                        int old=u;
                        u=all[u].parent[t];
                        t=all[old].depth[t]<=2 ? 0 : 3-t;
                    }
                    cerr<<'\n';
                }
                return s.depth[c]+3;
            }
            int next=c==1?2:1;
            for(int z:s.next){
                if(!(all[z].seen&(1<<next))){
                    all[z].seen|=1<<next;
                    all[z].parent[next]=i;
                    all[z].depth[next]=s.depth[c]+1;
                    todo.emplace_back(z,next);
                }
            }
        }
        return 0;
    }
};

int main(int argc,char** argv) {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    bool trace=argc>1&&string(argv[1])=="trace";
    int n=0,hits=0;
    long long states=0,moves=0;
    while(true){
        Search s;
        if(!s.read()) break;
        int ans=s.run(trace);
        states+=s.states;
        moves+=s.moves;
        if(ans) ++hits;
        cout<<s.id<<' '<<ans<<' '<<s.states<<' '<<s.moves<<'\n';
        if(++n%100==0) cout.flush();
        if(trace&&ans) break;
    }
    cerr<<"processed "<<n<<" survivors "<<hits<<" states "<<states<<" moves "<<moves<<'\n';
    return 0;
}
