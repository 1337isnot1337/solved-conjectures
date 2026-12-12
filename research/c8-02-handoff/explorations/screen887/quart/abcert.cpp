#include <bits/stdc++.h>
using namespace std;
int N,V,g[25],best[5],ex[5][2],depth;
long long nodes;
#define FOREACH(mask,bit) for(int mask##left=(mask),bit=0;mask##left!=0&&(bit=mask##left&-mask##left);mask##left-=bit)
inline int R(int x) {return g[__builtin_ctz(x)];}
int degree(int a) {return __builtin_popcount(a);}
bool chk(int A,int B,int k){
    int H=V^(A|B);
    int adj[25]={},row[25],n=0;
    for(int i=0;i<N;++i){
        if ((1<<i)&H) {
            adj[i]|=g[i]&H;
            if (((degree(g[i]&A)|degree(g[i]&B))&1)==0) return false;
        } else {
            int x=g[i]&H;
            if (!x) return false;
            if (degree(x)==2){
                int a=x&-x,b=x^a;
                adj[__builtin_ctz(a)] |= b;
                adj[__builtin_ctz(b)] |= a;
            }else if (degree(x)==4 && find(row,row+n,x)==row+n)
                row[n++]=x;
        }
    }
    for(int i=0;i<N;++i)if ((1<<i)&H)adj[i] |= g[i]&H;
    while (H){
        int possible=0;
        FOREACH(H,s){
            int d=degree(adj[__builtin_ctz(s)]&H);
            for(int j=0;j<n;++j)
                d+=bool(row[j]&s) && ((row[j]&H)==row[j]);
            if (d<k) {possible=s;break;}
        }
        if (!possible)return false;
        H^=possible;
    }
    return true;
}
bool Bdfs(int A,int B,int opt,int oddB,int must,int k){
    ++nodes;
    int H=V^(A|B);
    if ((must & H & ~oddB)==0 && chk(A,B,k)){
        ex[k][0]=A;ex[k][1]=B;return true;
    }
    int targ=must&H&~oddB;
    if (!targ) targ=opt;
    if (!targ) return false;
    int v=targ&-targ;
    int choices=(!(must&H&~oddB))?opt:opt&(v|R(v));
    while(choices){
        int x=choices&-choices; choices-=x;opt-=x;
        if(Bdfs(A,B|x,opt&~R(x),oddB^R(x),must,k))return true;
    }
    return false;
}
bool pick(int A,int avail,int oddA,int k){
    int H=V^A;
    if (A && Bdfs(A,0,H,0,H&~oddA,k))return true;
    while (avail){
        int u=avail&-avail;
        avail-=u;
        int b=0,q=R(u);
        FOREACH(q,x){if((R(x)&H)==u){b=1;break;}}
        if (!b && pick(A|u,avail&~q,oddA^q,k))return true;
    }
    return false;
}
bool certify(int A, int B){
    int H=V&~(A|B);
    int col[26]={};
    vector<int> order;
    int P=H;
    for(int i=0;i<N;i++){
        if(A>>i&1) col[i]=1;
        if(B>>i&1) col[i]=2;
        if(H>>i&1 && !((degree(g[i]&A)|degree(g[i]&B))&1))return false;
    }
    while(P){
        int z=0;
        FOREACH(P,x){
            set<int> active;
            int adj=R(x)&P;
            FOREACH(adj,y) active.insert(x|y);
            int ns=R(x);
            FOREACH(ns,t){
                int q=R(t);
                if ((q&H&~P)==0 && ((degree(q&A)|degree(q&B))&1)==0)
                    active.insert(q&H);
            }
            if(active.size()<=2){z=x;break;}
        }
        if(!z)return false;
        P^=z;order.push_back(__builtin_ctz(z));
    }
    auto valid=[&](){
        for(int i=0;i<N;i++){
            int used=0, odd=0;
            int ns=g[i];
            FOREACH(ns,t){
                int z=col[__builtin_ctz(t)];
                if(z && z==col[i])return false;
                used |= 1<<z;
                odd ^= 1<<z;
            }
            if(!(used&1) && !odd)return false;
        }
        return true;
    };
    reverse(order.begin(),order.end());
    for(int x:order){
        int j;
        for(j=3;j<=5;j++){col[x]=j;if(valid())break;}
        if(j==6)return false;
    }
    return valid();
}

int main(){
    string l;
    long long all=0,bad=0,bade=0,tot=0;
    while(cin>>l){
        ++all;
        N=l[0]-63;
        assert(N<25);
        V=(1<<N)-1;
        fill(g,g+N,0);
        for(int j=1,t=0;j<N;++j)for(int i=0;i<j;++i,++t){
            if((l[1+t/6]-63)&(32>>(t%6))) g[i]|=1<<j,g[j]|=1<<i;
        }
        nodes=0;
        if(!pick(0,V,0,3)){
            ++bad;bool ok=pick(0,V,0,4);bade+=!ok;
            cout<<l<<" "<<ok<<endl;
        }
        else if (!certify(ex[3][0],ex[3][1])){cerr<<"bad certificate "<<l<<endl;return 1;}
        tot+=nodes;
    }
    cerr<<N<<" n="<<all<<" bad5="<<bad<<" bad6="<<bade<<" nodes="<<tot<<endl;
}
