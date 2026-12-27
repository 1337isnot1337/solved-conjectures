// Consequences of k full, constant, twin blocks in a balanced 8-color limit.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using Line=std::array<int,8>;
std::uint64_t count[9]={};
int k;
std::array<Line,8> L;
int used[8]={};
bool ok[8][8][8][8];
int bit(int x){return 1<<x;}
int size(int x){return __builtin_popcount(x);}
// On injective partial rows, a perfect matching exists iff every component
// (a path, a cycle, a loop, or an isolated point) has even order.
bool pm(const Line& a,const Line& b, int n){
    int comp[8]={1,2,4,8,16,32,64,128};
    for(int t=0;t<n;t++){
        int v=comp[a[t]] | comp[b[t]];
        for(int i=v;i;i&=i-1)comp[__builtin_ctz(i)]=v;
    }
    for(int i=0;i<8;i++)if(size(comp[i])&1)return false;
    return true;
}
bool extend(int a, int b){
    for(auto &row:ok[a][b])for(bool &x:row)x=false;
    Line x=L[a],y=L[b];
    for(int z=0,u=k,v=k;z<8;z++){
        if(!(used[a]&bit(z)))x[u++]=z;
        if(!(used[b]&bit(z)))y[v++]=z;
    }
    bool any=false;
    do{
        bool valid=true;
        for(int i=k;i<8;i++) valid&=x[i]!=y[i];
        if(valid && !pm(x,y,8)){
            any=true;
            for(int i=k;i<8;i++)ok[a][b][x[i]][y[i]]=true;
        }
    }while(std::next_permutation(y.begin()+k,y.end()));
    return any;
}
std::vector<Line> rows;
std::vector<int> masks;
void generate(Line& x,int i,int mask) {
    if(i==k){
        for(int r=0;r<k;r++)if(pm(L[r],x,k))return;
        rows.push_back(x); masks.push_back(mask);return;
    }
    for(int rem=255^(mask|used[i]);rem;rem&=rem-1){
        int c=__builtin_ctz(rem); x[i]=c;
        bool yes=true;
        for(int j=0;j<i;j++)if(!ok[j][i][x[j]][c]){yes=false;break;}
        if(yes)generate(x,i+1,mask|bit(c));
    }
}
// Is it possible to put color c between outside types a and b?
bool compatible(int a,int b,int c){
    Line u=rows[a],v=rows[b]; u[k]=v[k]=c;
    for(int r=0;r<k;r++) {
        Line p=L[r];p[k]=v[r];
        if(pm(p,u,k+1))return false;
        p[k]=u[r];
        if(pm(p,v,k+1))return false;
    }
    return true;
}
void inspect(){
    count[0]++;
    for(int a=0;a<k;a++)for(int b=a+1;b<k;b++)if(!extend(a,b))return;
    count[1]++;
    rows.clear();masks.clear(); Line x{}; generate(x,0,0);
    int n=rows.size();
    if(n<8-k)return;
    count[2]++;
    std::vector<int> alive(n,1);
    auto covered=[&](){
        for(int i=0;i<k;i++){
            int u=used[i];
            for(int a=0;a<n;a++)if(alive[a])u|=bit(rows[a][i]);
            if(u!=255)return false;
        }
        return true;
    };
    if(!covered())return;
    count[3]++;
    std::vector<std::vector<int>> pairs(n,std::vector<int>(n,0));
    for(int a=0;a<n;a++)for(int b=0;b<=a;b++){
        int cm=255^(masks[a]|masks[b]);
        if(!cm||pm(rows[a],rows[b],k))continue;
        for(int r=cm;r;r&=r-1){
            int c=__builtin_ctz(r);
            if(compatible(a,b,c))pairs[a][b]|=bit(c);
        }
        pairs[b][a]=pairs[a][b];
    }
    bool changed=true;
    while(changed){
        changed=false;
        for(int a=0;a<n;a++)if(alive[a]){
            int u=masks[a];
            for(int b=0;b<n;b++)if(alive[b])u|=pairs[a][b];
            if(u!=255){alive[a]=0;changed=true;continue;}
            // Each color at a, sent into outside vertices, has unit mass.
            // For each full row j its partners have to permit a transversal.
            for(int j=0;j<k;j++){
                int cols[8]={};
                for(int b=0;b<n;b++)if(alive[b])cols[rows[b][j]]|=pairs[a][b];
                bool valid=true;
                for(int sub=255^used[j];sub;sub=(sub-1)&(255^used[j])){
                    int cm=0;
                    for(int r=sub;r;r&=r-1)cm|=cols[__builtin_ctz(r)];
                    if(size(cm)<size(sub)){valid=false;break;}
                }
                if(!valid){alive[a]=0;changed=true;break;}
            }
        }
    }
    if(!covered())return;
    count[4]++;
    if(count[4]<=3){
        std::cout<<"Core ";
        for(int i=0;i<k;i++){for(int j=0;j<k;j++)std::cout<<L[i][j];std::cout<<" ";}
        std::cout<<"types ";
        for(int a=0;a<n;a++)if(alive[a]){for(int j=0;j<k;j++)std::cout<<rows[a][j];std::cout<<" ";}
        std::cout<<std::endl;
    }
}
void backtrack(int i,int j,int next){
    if(i==k){inspect();return;}
    if(j==k){backtrack(i+1,i+1,next);return;}
    int mask=((1<<std::min(next+1,8))-1)&~(used[i]|used[j]);
    for(int r=mask;r;r&=r-1){
        int c=__builtin_ctz(r);
        used[i]|=bit(c);used[j]|=bit(c);
        L[i][j]=L[j][i]=c;
        backtrack(i,j+1,std::max(c+1,next));
        used[i]&=~bit(c);used[j]&=~bit(c);
    }
}
int main(int argc,char**argv){
    k=argc>1?std::atoi(argv[1]):5;
    if(k<4||k>7)return 1;
    for(int i=0;i<k;i++){
        L[i][0]=L[0][i]=i;used[i]|=bit(i); used[0]|=bit(i);
    }
    backtrack(1,1,k);
    std::cout<<"k="<<k<<" counts";for(auto x:count)std::cout<<' '<<x;std::cout<<std::endl;
}
