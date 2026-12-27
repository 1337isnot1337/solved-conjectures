// Second check for order eleven. Use inverse rows, symbol by symbol.
// OpenAI Codex and Cinna Davis. C++17. No files or external libraries.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <unordered_set>
#include <vector>
using namespace std;
constexpr int N=11, full=(1<<N)-1;
using Perm=array<int,N>; // symbol -> column
using Key=uint64_t;
struct Table{
    Perm second;
    vector<Perm> third;
    unordered_set<Key> index;
};
map<vector<int>,Table> tables;
Key pack(const Perm &r){
    Key k=0;
    for(int i:r)k=(k<<4)|i;
    return k;
}
// List the inverse third rows that avoid covers with first two rows id,P.
// For four columns X and symbols M they miss, a cover is equivalent to
// the third row sending all of M into X. Check as the last symbol is set.
struct Rule {int cols,i,j,k;};
vector<Rule> rules[N];
int bits[N];
void build(Table &tab,int v,int freecols){
    if(v==N){
        Perm r;
        for(int i=0;i<N;++i)r[i]=__builtin_ctz(bits[i]);
        tab.third.push_back(r);
        tab.index.insert(pack(r));
        return;
    }
    int valid=freecols&~((1<<v)|(1<<tab.second[v]));
    for(auto rule:rules[v]){
        if(((bits[rule.i]|bits[rule.j]|bits[rule.k])&~rule.cols)==0)
            valid&=~rule.cols;
        if(!valid)return;
    }
    for(;valid;valid&=valid-1){
        bits[v]=valid&-valid;
        build(tab,v+1,freecols^bits[v]);
    }
}
void catalogue(){
    // A bit in a gap marks the end of a cycle. Retain only
    // nondecreasing lists of lengths at least two.
    for(int cuts=0;cuts<(1<<(N-1));cuts++){
        Perm p;vector<int> lengths;int start=0;
        for(int i=0;i<N;++i){
            if(i+1==N || (cuts>>i&1)){
                lengths.push_back(i+1-start);
                p[i]=start;start=i+1;
            }else p[i]=i+1;
        }
        if(lengths[0]<2 || !is_sorted(lengths.begin(),lengths.end()))continue;
        Table &tab=tables[lengths];tab.second=p;
        for(auto &r:rules)r.clear();
        for(int X=0;X<=full;X++)if(__builtin_popcount(X)==4){
            vector<int> miss;
            for(int i=0;i<N;++i)if(!(X>>i&1) && !(X>>p[i]&1))miss.push_back(i);
            if(miss.size()==3 || miss.size()==4)
                rules[miss.back()].push_back({X,miss[0],miss[1],miss[miss.size()-2]});
        }
        build(tab,0,full);
        assert(tab.index.size()==tab.third.size());
    }
    assert(tables.size()==14);
}
// Relabel symbols and columns so a fixed pair of disjoint inverse rows
// becomes the identity followed by one canonical permutation.
struct Frame{
    Perm s,c;
    const Table *tab;
    Frame(const Perm &a,const Perm &b){
        Perm inv;
        for(int i=0;i<N;++i)inv[a[i]]=i;
        vector<vector<int>> cycles;
        int seen=0;
        for(int i=0;i<N;++i)if(!(seen>>i&1)){
            int j=i;vector<int> cycle;
            do {cycle.push_back(j);seen|=1<<j;j=inv[b[j]];}while(j!=i);
            cycles.push_back(cycle);
        }
        sort(cycles.begin(),cycles.end(),[](const auto &x,const auto &y){return x.size()<y.size();});
        vector<int> lengths;
        int id=0;
        for(const auto &cycle:cycles){
            lengths.push_back(int(cycle.size()));
            for(int v:cycle){s[id]=v;c[a[v]]=id;++id;}
        }
        tab=&tables.at(lengths);
        for(int i=0;i<N;i++){
            assert(c[a[s[i]]]==i);
            assert(c[b[s[i]]]==tab->second[i]);
        }
    }
    bool accepts(const Perm &r)const{
        Key k=0;
        for(int v:s)k=(k<<4)|c[r[v]];
        return tab->index.count(k)>0;
    }
};
using List=vector<const Perm *>;
uint64_t nodes[N+1];
bool disjoint(const Perm &a,const Perm &b){
    for(int i=0;i<N;i++)if(a[i]==b[i])return false;
    return true;
}
void search(List &fixed,vector<List> &groups){
    nodes[fixed.size()]++;
    if(groups.empty()){
        cout<<"Found an uncovered square, given by inverse rows."<<endl;
        for(auto r:fixed){for(int v:*r)cout<<v<<" ";cout<<endl;}
        exit(1);
    }
    sort(groups.begin(),groups.end(),[](const List &a,const List &b){return a.size()<b.size();});
    for(auto r:groups[0]){
        vector<Frame> tests;
        for(auto a:fixed)tests.emplace_back(*a,*r);
        vector<List> next;
        for(size_t i=1;i<groups.size();i++){
            List g;
            for(auto b:groups[i]){
                if(!disjoint(*b,*r))continue;
                bool ok=true;
                for(const auto &f:tests)if(!f.accepts(*b)){ok=false;break;}
                if(ok)g.push_back(b);
            }
            if(g.empty())break;
            next.push_back(move(g));
        }
        if(next.size()+1==groups.size()){
            fixed.push_back(r);
            search(fixed,next);
            fixed.pop_back();
        }
    }
}
int main(){
    catalogue();
    Perm id;iota(id.begin(),id.end(),0);
    for(const auto &entry:tables){
        const Table &tab=entry.second;
        cout<<"type=";for(int x:entry.first)cout<<x<<".";
        cout<<" inverse rows="<<tab.third.size()<<flush;
        // Every column must contain symbol zero once. No ordering
        // restrictions are imposed on cycle types of later pairs.
        vector<List> groups;
        for(int col=0;col<N;col++)if(col!=0 && col!=tab.second[0]){
            List g;for(const auto &r:tab.third)if(r[0]==col)g.push_back(&r);
            groups.push_back(move(g));
        }
        List fixed{&id,&tab.second};
        fill(begin(nodes),end(nodes),0);
        search(fixed,groups);
        cout<<" prefixes=";for(int i=2;i<=N;++i)cout<<nodes[i]<<(i==N?'\n':',');
        cout<<flush;
    }
    cout<<"All inverse rows checked. No uncovered square."<<endl;
}
