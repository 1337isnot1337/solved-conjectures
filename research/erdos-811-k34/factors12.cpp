// Rainbow 3x4 rectangles in symmetric Latin squares of order 12 with a
// constant diagonal. OpenAI Codex and Cinna Davis, C++17.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <utility>
#include <vector>
using namespace std;
constexpr int N=12, all=(1<<N)-1;
using Row=array<int,N>;
Row L[N],inv[N],bits[N],masks[N],order[N];
int used[N],bound,maxdepth=N;
vector<pair<Row,Row>> sym;
vector<vector<int>> types;
uint64_t tried[N+1],passed[N+1];
void partitions(int m,int least,vector<int> v){
    if(!m){types.push_back(v);return;}
    for(int i=least;i<=m;i++){
        v.push_back(i);partitions(m-i,i,v);v.pop_back();
    }
}
int weight(int len){assert(len>=2 && len<=10);return 1<<(3*(10-len));}
bool allowed(int a,int b){
    // L[a]^-1 L[b] interchanges a,b and deranges the other ten points.
    int todo=all^((1<<a)|(1<<b)),w=0;
    while(todo){
        int first=__builtin_ctz(todo),i=first,len=0;
        do {todo^=1<<i;i=inv[a][L[b][i]];++len;}while(i!=first);
        w+=weight(len);
        if(w>bound)return false;
    }
    return true;
}
// A center column supplies 0 and two of the triangle colors. Two of
// the outside columns must avoid the triangle, one must hit it once.
bool rainbow3(int a,int b,int c){
    int triangle=bits[a][b]|bits[b][c]|bits[c][a];
    int safe[9],single[3],n=0,t=0;
    int cols=all^((1<<a)|(1<<b)|(1<<c));
    for(;cols;cols&=cols-1){
        int x=__builtin_ctz(cols),m=bits[a][x]|bits[b][x]|bits[c][x];
        int z=m&triangle;
        if(!z)safe[n++]=m;
        else if(!(z&(z-1)))single[t++]=m;
    }
    // Each triangle color occurs in exactly one outside column.
    for(int i=0;i<t;i++)for(int j=0;j<n-1;j++)if(!(single[i]&safe[j])){
        int m=single[i]|safe[j];
        for(int k=j+1;k<n;k++)if(!(m&safe[k]))return true;
    }
    return false;
}
// With four rows, two outside columns complete the center column.
bool rainbow4(int a,int b,int c,int d){
    int m[N];
    for(int j=0;j<N;j++)m[j]=bits[a][j]|bits[b][j]|bits[c][j]|bits[d][j];
    int cols=all^((1<<a)|(1<<b)|(1<<c)|(1<<d));
    for(int s:{a,b,c,d})for(int i=cols;i;i&=i-1){
        int p=m[__builtin_ctz(i)];
        if(p&m[s])continue;
        int rest=all^(p|m[s]);
        for(int j=i&(i-1);j;j&=j-1)if(m[__builtin_ctz(j)]==rest)return true;
    }
    return false;
}
void prepare(int r){
    for(int i=0;i<N;i++){
        inv[r][L[r][i]]=i;bits[r][i]=1<<L[r][i];
    }
}
bool admissible(int t){
    if(t==2){
        // Keep a lexicographically minimal row 2 under conjugacies
        // fixing 0,1,2 and preserving row 1. Generator tests suffice
        // for retaining at least one representative of every orbit.
        for(const auto &pr:sym){
            const Row &p=pr.first,&q=pr.second;
            for(int j=0;j<N;j++){
                int k=q[L[2][p[j]]];
                if(L[2][j]>k)return false;
                if(L[2][j]<k)break;
            }
        }
    }
    for(int i=0;i<t;i++)if(!allowed(i,t))return false;
    prepare(t);
    for(int i=0;i<t;i++)for(int j=0;j<i;j++)
        if(rainbow3(j,i,t))return false;
    for(int i=0;i<t;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++)
        if(rainbow4(k,j,i,t))return false;
    return true;
}
void search(int t);
void fillrow(int t,int at,int left){
    if(at==N){
        ++tried[t+1];
        if(!admissible(t))return;
        ++passed[t+1];
        for(int j=t+1;j<N;j++){
            L[j][t]=L[t][j];used[j]|=1<<L[t][j];
        }
        search(t+1);
        for(int j=t+1;j<N;j++)used[j]^=1<<L[t][j];
        return;
    }
    int j=order[t][at];
    for(int r=left&masks[t][j];r;r&=r-1){
        int bit=r&-r;
        L[t][j]=__builtin_ctz(bit);
        fillrow(t,at+1,left^bit);
    }
}
void search(int t){
    if(t==N){
        cout<<"square"<<endl;
        for(auto &row:L){for(int x:row)cout<<"0123456789ab"[x];cout<<'\n';}
        cout<<flush;return;
    }
    if(t==maxdepth)return;
    int left=all^used[t];
    Row &opt=masks[t],&ord=order[t];
    for(int j=t+1;j<N;++j){
        ord[j]=j;
        opt[j]=left&~used[j];
        if(!opt[j])return;
    }
    if(t>=5){
        for(int r=left;r;r&=r-1){
            int bit=r&-r,count=0,last=-1;
            for(int j=t+1;j<N;j++)if(opt[j]&bit){++count;last=j;}
            if(!count)return;
            if(count==1)opt[last]=bit;
        }
        sort(ord.begin()+t+1,ord.end(),[&](int i,int j){
            return __builtin_popcount(opt[i])<__builtin_popcount(opt[j]);
        });
    }
    fillrow(t,t+1,left);
}
void symmetry(const Row &p){
    Row q;
    assert(p[0]==0 && p[1]==1 && p[2]==2);
    for(int i=0;i<N;i++){
        q[p[i]]=i;
        assert(p[L[1][i]]==L[1][p[i]]);
    }
    sym.emplace_back(p,q);
}
void initialize(const vector<int> &v){
    Row id; iota(id.begin(),id.end(),0);
    L[0]=id;L[1]=id;swap(L[1][0],L[1][1]);
    bound=0;sym.clear();
    vector<pair<int,int>> cycles;
    int i=2;
    for(int len:v){
        bound+=weight(len);
        for(int j=0;j<len;j++)L[1][i+j]=i+(j+1)%len;
        if(i>2){
            Row p=id;
            for(int j=0;j<len;j++)p[i+j]=L[1][i+j];
            symmetry(p);
            for(auto [k,s]:cycles)if(s==len){
                Row q=id;
                for(int j=0;j<len;j++)swap(q[k+j],q[i+j]);
                symmetry(q);
            }
            cycles.emplace_back(i,len);
        }
        i+=len;
    }
    prepare(0);prepare(1);
    for(int j=2;j<N;j++){
        L[j][0]=j;L[j][1]=L[1][j];L[j][j]=0;
        used[j]=1|(1<<j)|(1<<L[1][j]);
    }
}
int main(int argc,char **argv){
    partitions(10,2,{});
    if(argc>=3)maxdepth=atoi(argv[2]);
    for(int i=0;i<int(types.size());++i){
        if(argc>1 && atoi(argv[1])>=0 && i!=atoi(argv[1]))continue;
        fill(begin(tried),end(tried),0);fill(begin(passed),end(passed),0);
        initialize(types[i]);
        cout<<"type "<<i<<" ";for(int x:types[i])cout<<x<<'.';cout<<endl;
        search(2);
        cout<<"prefixes "<<i;
        for(int j=3;j<=maxdepth;j++)cout<<" "<<tried[j]<<"/"<<passed[j];
        cout<<endl;
    }
}
