// Can a Latin square of order 11 avoid all 3-by-4 symbol covers?
// OpenAI Codex and Cinna Davis. C++17, no external data.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
constexpr int n=11, all=(1<<n)-1;
using Row=array<int,n>;
struct Candidate {
    Row r,inv;
    uint64_t lo=0,hi=0; // one bit per occupied (column,symbol)
    explicit Candidate(const Row &a): r(a){
        for(int i=0;i<n;++i){
            int v=n*i+r[i];
            (v<64?lo:hi)|=uint64_t(1)<<(v%64);
            inv[r[i]]=i;
        }
    }
};
using Group=vector<int>;
vector<vector<int>> types;
vector<Candidate> rows;
int selected;
uint64_t triples, nodes[n+1];
void partitions(int sum,int low,vector<int> v){
    if(sum==0){types.push_back(v);return;}
    for(int i=low;i<=sum;i++){
        v.push_back(i);
        partitions(sum-i,i,v);
        v.pop_back();
    }
}
int type(const Candidate &a,const Candidate &b){
    // a inverse composed with b, for two disjoint rows
    vector<int> lengths;
    int seen=0;
    for(int i=0;i<n;i++)if(!(seen>>i&1)){
        int j=i,len=0;
        do {seen|=1<<j; ++len; j=a.inv[b.r[j]];}while(j!=i);
        lengths.push_back(len);
    }
    sort(lengths.begin(),lengths.end());
    auto it=lower_bound(types.begin(),types.end(),lengths);
    assert(it!=types.end() && *it==lengths);
    return int(it-types.begin());
}
int basecol[n],col[n];
Row q;
// List possible third rows with the first two rows fixed.
template<int t> void extend(int used){
    if constexpr(t==n){
        ++triples;
        Candidate a(q);
        if(type(rows[0],a)>=selected && type(rows[1],a)>=selected)
            rows.push_back(a);
    }else{
        int choices=all&~(used|basecol[t]);
        // Check covers whose last column is t. There are three
        // earlier columns and two already known symbols in column t.
        for(int i=0;i<t-2;i++){
            int a=all&~(basecol[t]|col[i]);
            if(__builtin_popcount(a)>7)continue;
            for(int j=i+1;j<t-1;j++){
                int b=a&~col[j];
                if(__builtin_popcount(b)>4)continue;
                for(int k=j+1;k<t;k++){
                    int miss=b&~col[k];
                    if(!miss)return;
                    if(!(miss&(miss-1)))choices&=~miss;
                }
            }
        }
        while(choices){
            int bit=choices&-choices;
            choices-=bit;
            q[t]=__builtin_ctz(bit);
            col[t]=basecol[t]|bit;
            extend<t+1>(used|bit);
        }
    }
}
// For a cover, only one symbol occurs twice. Omitting a column containing
// one of its occurrences leaves three disjoint triples. Conversely, the
// two symbols they miss must occur together in some fourth column.
bool cover(const Row &a,const Row &b,const Row &c){
    int s[n],adj[n]={};
    for(int i=0;i<n;i++){
        s[i]=(1<<a[i])|(1<<b[i])|(1<<c[i]);
        adj[a[i]]|=s[i];adj[b[i]]|=s[i];adj[c[i]]|=s[i];
    }
    for(int i=0;i<n-2;i++)for(int j=i+1;j<n-1;j++)if(!(s[i]&s[j])){
        int pairmask=s[i]|s[j];
        for(int k=j+1;k<n;k++)if(!(pairmask&s[k])){
            int miss=all^(pairmask|s[k]);
            if((adj[__builtin_ctz(miss)]&miss)==miss)return true;
        }
    }
    return false;
}
int chosen[n];
bool compatible(int t,int a,int b){
    const Candidate &x=rows[a],&y=rows[b];
    if((x.lo&y.lo)||(x.hi&y.hi))return false;
    for(int i=0;i<t;i++)
        if(cover(rows[chosen[i]].r,x.r,y.r))return false;
    return type(x,y)>=selected;
}
void complete(int t,vector<Group> &groups){
    ++nodes[t];
    if(t==n){
        cout<<"FAILED: uncovered square"<<endl;
        for(int a:chosen){for(int v:rows[a].r)cout<<v<<' ';cout<<endl;}
        exit(1);
    }
    // For each still missing entry in a fixed column we need one row.
    sort(groups.begin(),groups.end(),[](auto &a,auto &b){return a.size()<b.size();});
    for(int x:groups[0]){
        chosen[t]=x;
        vector<Group> next;
        for(size_t i=1;i<groups.size();i++){
            Group g;
            for(int y:groups[i])if(compatible(t,x,y))g.push_back(y);
            if(g.empty())break;
            next.push_back(move(g));
        }
        if(next.size()+1==groups.size())complete(t+1,next);
    }
}
int main(int argc,char **argv){
    partitions(n,2,{});
    for(selected=0;selected<(int)types.size();++selected){
        if(argc>1 && selected!=atoi(argv[1]))continue;
        Row id,p;
        iota(id.begin(),id.end(),0);
        int i=0;
        for(int s:types[selected]){
            for(int j=0;j<s;j++)p[i+j]=i+(j+1)%s;
            i+=s;
        }
        rows.clear(); rows.emplace_back(id);rows.emplace_back(p);
        for(i=0;i<n;i++)basecol[i]=(1<<i)|(1<<p[i]);
        triples=0;
        extend<0>(0);
        int hits[n][n]={};
        for(size_t k=2;k<rows.size();k++)
            for(i=0;i<n;i++)++hits[i][rows[k].r[i]];
        int key=-1,least=1000000000;
        for(i=0;i<n;i++)for(int j=0;j<n;j++)
            if(j!=i && j!=p[i] && hits[i][j]<least){key=i;least=hits[i][j];}
        vector<Group> groups;
        for(int j=0;j<n;j++)if(j!=key && j!=p[key]){
            Group g;
            for(size_t k=2;k<rows.size();k++)if(rows[k].r[key]==j)g.push_back(int(k));
            groups.push_back(move(g));
        }
        chosen[0]=0;chosen[1]=1;
        fill(begin(nodes),end(nodes),0);
        cout<<selected<<" type=";
        for(int s:types[selected])cout<<s<<'.';
        cout<<" before="<<triples<<" after="<<rows.size()-2<<" key="<<key<<" min="<<least<<flush;
        complete(2,groups);
        cout<<" prefixes=";
        for(i=2;i<=n;i++)cout<<nodes[i]<<(i==n?'\n':',');
        cout<<flush;
    }
    if(argc==1)cout<<"All types checked. No uncovered square."<<endl;
}
