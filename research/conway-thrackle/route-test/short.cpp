// Look for a list of four edges satisfying every pairwise test.
// Uses the same finite maps as the simpler one-edge adjacency search.
#define main original_adjacency_main
#include "fast.cpp"
#undef main
using Mask=vector<unsigned char>;
struct EndSearch: Search {
    struct Node {
        Word word;
        int inv=-1;
        bool done=false;
        vector<int> next;
    };
    struct Root {
        Word word;
        vector<int> next;
        Mask allowed;
        Mask joint;
    };
    vector<Node> nodes;
    unordered_map<Word,int> name;
    vector<Root> left,right;
    int count=0;
    long long pairs=0,possible=0;
    static Word backward(Word word) {
        reverse(word.begin(),word.end());
        for(auto& i:word) i^=1;
        return word;
    }
    Word projected(const Map::Route& r) {
        Word key;
        for(int k=0;k<r.len;++k)
            if(r.side[k]!=char16_t(-1)) key.push_back(r.side[k]);
        assert(int(key.size())==r.len-1);
        return key;
    }
    int find(const Word &w) const {
        auto it=name.find(w);
        assert(it!=name.end());
        return it->second;
    }
    static void compact(vector<int>& a) {
        sort(a.begin(),a.end());
        a.erase(unique(a.begin(),a.end()),a.end());
    }
    vector<int>& options(int i) {
        Node& z=nodes[i];
        if(!z.done){
            ++states;
            int tip=base.insert(z.word,-1,panel);
            panel.enumerate(full,tip,-1,[&](const Map::Route& r,bool){
                z.next.push_back(find(r.word()));
                ++moves;
                return false;
            });
            compact(z.next);
            z.done=true;
        }
        return z.next;
    }
    void collect(vector<Root>& list, int u) {
        base.enumerate(full^(1<<base.lab[u]),u,-1,[&](const Map::Route& r,bool){
            list.emplace_back();
            list.back().word=r.word();
            return false;
        });
    }
    void prepare(Root& z,int u,bool flip) {
        if(!z.allowed.empty())return;
        z.allowed.assign(count,0);
        int tip=base.insert(z.word,u,panel);
        panel.enumerate(full,tip,-1,[&](const Map::Route& r,bool){
            int i=find(r.word());
            z.next.push_back(flip?nodes[i].inv:i);
            return false;
        });
        compact(z.next);
        if(z.next.empty())return;
        panel.enumerate(full|(1<<base.h),-1,-1,[&](const Map::Route& r,bool){
            int i=find(projected(r));
            z.allowed[i]=1;
            return false;
        });
        for(int i=0;i<count;++i) assert(z.allowed[i]==z.allowed[nodes[i].inv]);
    }
    void joint(Root& z, const unordered_map<Word,int>& targets) {
        z.joint.assign(right.size(),0);
        base.insert(z.word,p,panel);
        int wanted=(full|(1<<base.h))^(1<<base.lab[q]);
        panel.enumerate(wanted,q,-1,[&](const Map::Route& r,bool){
            auto it=targets.find(projected(r));
            assert(it!=targets.end());
            z.joint[it->second]=1;
            return false;
        });
    }
    void init() {
        base.enumerate(full,-1,-1,[&](const Map::Route& r,bool){
            Word key=r.word();
            auto entry=name.emplace(key,count);
            assert(entry.second);
            nodes.emplace_back();
            nodes.back().word=key;
            ++count;
            return false;
        });
        for(int i=0;i<count;++i) nodes[i].inv=find(backward(nodes[i].word));
        collect(left,p);
        collect(right,q);
        unordered_map<Word,int> targets;
        for(int i=0;i<(int)right.size();++i) targets[right[i].word]=i;
        for(auto& a:left) joint(a,targets);
    }
    struct Reach {
        Mask finish;
        vector<int> start;
        Reach(const Root& a,const Root& b,int n):finish(n,0){
            for(int s:a.next) if(b.allowed[s])start.push_back(s);
            for(int s:b.next) if(a.allowed[s])finish[s]=1;
        }
        bool viable() const {
            return !start.empty() && std::find(finish.begin(),finish.end(),1)!=finish.end();
        }
    };
    int walk(const Root& a, const Root& b,int minimum,bool trace) {
        Reach test(a,b,count);
        if(!test.viable())return 0;
        ++possible;
        vector<int> parent((minimum+2)*count,-2);
        deque<int> work;
        for(int s:test.start) {
            parent[count+s]=-1;
            work.push_back(count+s);
        }
        while(!work.empty()) {
            int key=work.front();work.pop_front();
            int h=key/count, s=key%count;
            int k=h>=minimum+1 ? minimum : h+1;
            for(int t:options(s)){
                if(!a.allowed[t]) continue;
                if(k==minimum && test.finish[t]) {
                    vector<int> seq;
                    for(int z=key;z!=-1;z=parent[z])seq.push_back(z%count);
                    reverse(seq.begin(),seq.end());
                    seq.push_back(t);
                    if(trace){
                        auto show=[](const Word& r){
                            cerr<<" |";
                            for(int e:r)cerr<<' '<<e;
                        };
                        cerr<<"surviving list "<<id;
                        show(a.word);
                        for(int i:seq)show(nodes[i].word);
                        show(backward(b.word));
                        cerr<<'\n';
                    }
                    return int(seq.size())+4;
                }
                if(k>=minimum)continue;
                if(!b.allowed[t])continue;
                int dest=k*count+t;
                if(parent[dest]==-2){
                    parent[dest]=key;
                    work.push_back(dest);
                }
            }
        }
        return 0;
    }
    int solve(int minimum,bool trace) {
        init();
        if(!count)return 0;
        for(Root& a:left)for(int k=0;k<(int)right.size();++k) if(a.joint[k]){
            ++pairs;
            Root& b=right[k];
            prepare(a,p,false);
            prepare(b,q,true);
            int hit=walk(a,b,minimum,trace);
            if(hit)return hit;
        }
        return 0;
    }
};

int main(int argc,char** argv){
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    int minimum=2;
    assert(minimum%2==0&&minimum>=2);
    bool trace=argc>1 && string(argv[1])=="trace";
    int total=0,hits=0;
    long long states=0,moves=0,trials=0,possible=0;
    while(true){
        EndSearch s;
        if(!s.read()) break;
        int a=s.solve(minimum,trace);
        ++total;
        states+=s.states;
        moves+=s.moves;
        trials+=s.pairs;
        possible+=s.possible;
        hits+=a!=0;
        cout<<s.id<<' '<<a<<' '<<s.count<<' '<<s.left.size()<<' '<<s.right.size()
            <<' '<<s.pairs<<' '<<s.possible<<' '<<s.states<<' '<<s.moves<<'\n'<<flush;

    }
    cerr<<"tested "<<total<<" survivors "<<hits<<" pairs "<<trials<<" viable "<<possible
        <<" states "<<states<<" moves "<<moves<<'\n';
}
