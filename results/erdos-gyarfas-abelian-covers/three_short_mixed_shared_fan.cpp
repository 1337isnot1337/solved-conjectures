#include <bits/stdc++.h>
using namespace std;
using E=pair<int,int>; using V=vector<int>;
int active,art,colors; V order0[4];
int fullN[4],onesN[4],swN[4];
int center,n,Q,rad[6],at[4],sz[6],signs[4],fixs[4][4],len0[6],required,rootMask;
V ll[4],forced,extras;
vector<E> basee,F,es,turns[4], nbt[4];
vector<V> arcs;
struct O{int mask;V x;};
vector<O> opts[4][64]; V mk[4]; O* cur[4]; int need;
vector<int> vr, nbs[4];
bool chk(){
    if(center==art){
        int rem=Q; int fc[3]={}, need[3]={}, used[3][3]={};
        int faceSeen[6]={};
        for(int j=0;j<n;++j){
            int sw=0;for(int u:vr)sw+=(cur[u]->mask>>j)&1;
            rem-=(sz[j]+2+2*sw-6)/4;
        }
        assert(rem>=0);
        for(int u:vr)if(u<3){
            fc[u]=__builtin_popcount((unsigned)cur[u]->mask);
            for(auto [j,z]:nbt[u])faceSeen[j]|=1<<u;
        }
        for(int u=0;u<3;++u)if(fullN[u]==4)need[u]=max(0,swN[u]/2-fc[u]);
        for(int j=0;j<n;++j)for(int u=0;u<3;++u)if(faceSeen[j]>>u&1)
            for(int v=u+1;v<3;++v)if(faceSeen[j]>>v&1)++used[u][v];
        auto possible=[&](auto&& self,int rem,int lower)->bool{
            if(!(need[0]||need[1]||need[2]))return true;
            if(!rem||*max_element(need,need+3)>rem)return false;
            for(int w=lower;w<8;++w){
                bool yes=true;
                for(int u=0;u<3;++u)if(w>>u&1){
                    if(!need[u])yes=false;
                    for(int v=u+1;v<3;++v)if(w>>v&1)
                        if(used[u][v]>=1+(fixs[u][v]>=0))yes=false;
                }
                if(!yes)continue;
                for(int u=0;u<3;++u)if(w>>u&1){--need[u];for(int v=u+1;v<3;++v)if(w>>v&1)++used[u][v];}
                if(self(self,rem-1,w))return true;
                for(int u=0;u<3;++u)if(w>>u&1){++need[u];for(int v=u+1;v<3;++v)if(w>>v&1)--used[u][v];}
            }
            return false;
        };
        if(!possible(possible,rem,1))return false;
    }

    // If this K-fan spends the entire one-unit excess and the prescribed
    // double's two cubic endpoints both have a nonswitch on the same face,
    // its other face needs >=2 switches and hence another excess unit.
    if(center==art && Q==1){
        int all=0;
        for(int j=0;j<n;++j){
            int k=0;
            for(int u:vr)k+=(cur[u]->mask>>j)&1;
            all+=(sz[j]+2+2*k-6)/4;
        }
        if(all==1){
            for(auto [x,y]:F)if(x!=art&&y!=art){
                auto slot=[&](int u,int w){
                    if(w<4&&fixs[u][w]>=0)return fixs[u][w];
                    auto it=find(nbs[u].begin(),nbs[u].end(),w);
                    assert(it!=nbs[u].end());
                    return cur[u]->x[it-nbs[u].begin()];
                };
                // Such an edge is a physical double exactly if its two
                // original physical representatives exist in the base graph.
                int qty=0;
                for(auto [u,v]:basee)if(u/16==x&&v/16==y)++qty;
                if(qty!=2||fullN[x]!=3||fullN[y]!=3||turns[x].empty()||turns[y].empty())continue;
                for(int i=0;i<(int)turns[x].size();++i){
                    auto [u,v]=turns[x][i];
                    if(u!=y&&v!=y)continue;
                    int j=nbt[x][i].first;
                    for(int z=0;z<(int)turns[y].size();++z){
                        auto [s,t]=turns[y][z];
                        if(nbt[y][z].first!=j || (s!=x&&t!=x))continue;
                        if(slot(x,u)!=slot(x,v)||slot(y,s)!=slot(y,t))continue;
                        bool foundOther=false;
                        for(int ix=0;ix<(int)turns[x].size();++ix){
                            auto [p,q]=turns[x][ix];
                            int h=nbt[x][ix].first;
                            if(h==j || (p!=y&&q!=y))continue;
                            for(int iy=0;iy<(int)turns[y].size();++iy){
                                auto [w,r]=turns[y][iy];
                                if(nbt[y][iy].first==h&&(w==x||r==x)){
                                    // The other face may already be in the fan:
                                    // if so it was counted by the ordinary checks.
                                    foundOther=true;
                                }
                            }
                        }
                        if(!foundOther)return false;
                    }
                }
            }
        }
    }
    int M=280;
    vector<V> a(M);
    auto add=[&](int u,int v){
        if(u==v||find(a[u].begin(),a[u].end(),v)!=a[u].end())return false;
        a[u].push_back(v);a[v].push_back(u);return true;
    };
    for(auto [x,y]:basee)if(!add(x,y))return false;
    auto phy=[&](int u,int v){
        if(u>=4)return 64+u;
        if(v<4 && fixs[u][v]>=0)return 16*u+fixs[u][v];
        int i=find(nbs[u].begin(),nbs[u].end(),v)-nbs[u].begin();
        return 16*u+cur[u]->x[i];
    };
    for(auto [u,v]:es)if(u!=art&&v!=art&&!(u<4&&v<4&&fixs[u][v]>=0)&&!add(phy(u,v),phy(v,u)))return false;
    // Physical degree is at most three. Eagerly test ordinary small cycles.
    const int targets=(1<<4)|(1<<8)|(1<<16);
    auto dfs=[&](auto&& dfs,int u,int st,int d,bitset<280>& used)->bool{
        for(int v:a[u]){
            if(v==st && (targets>>d&1))return true;
            if(v>st && d<16 && !used[v]){used[v]=1;if(dfs(dfs,v,st,d+1,used))return true;used[v]=0;}
        }
        return false;
    };
    for(int u=0;u<M;++u) if(a[u].size()>=2){bitset<280> b;b[u]=1;if(dfs(dfs,u,u,1,b))return false;}
    return true;
}
bool combine(int i,const V& m){
    if(i==(int)vr.size())return chk();
    int u=vr[i];
    for(auto & o:opts[u][m[i]]){cur[u]=&o;if(combine(i+1,m))return true;}
    return false;
}
bool masks(int i,V& m,int want){
    if(i+1==(int)vr.size()){
        if(opts[vr[i]][want].empty())return false;
        m[i]=want;
        int sum=0;
        for(int j=0;j<n;++j){
            int k=0;for(int q:m)k+=(q>>j)&1;
            int v=sz[j]+2+2*k;
            if(v<6 || v%4!=2)return false;
            sum+=v-6;
        }
        if(sum>4*Q)return false;
        return combine(0,m);
    }
    for(int x:mk[vr[i]]){m[i]=x;if(masks(i+1,m,want^x))return true;}
    return false;
}
bool shape(){
    arcs.clear();es.clear();
    for(int r=0;r<4;++r){turns[r].clear();nbt[r].clear();nbs[r].clear();}
    for(int j=0;j<n;++j) {
        V l={rad[j]};
        for(int i=1;i<sz[j];++i){
            int v=9+j*32+i;
            for(int u=0;u<4;++u)if(at[u]==v)v=u;
            l.push_back(v);
        }
        l.push_back(rad[(j+1)%n]);arcs.push_back(l);
    }
    for(auto [u,v]:F)if(u!=center&&v!=center)for(auto& p:arcs){
        int a=find(p.begin(),p.end(),u)-p.begin(),b=find(p.begin(),p.end(),v)-p.begin();
        if(a<(int)p.size()&&b<(int)p.size()&&abs(a-b)!=1)return false;
    }
    for(int j=0;j<n;++j){
        es.emplace_back(center,rad[j]);
        auto& p=arcs[j];turns[center].emplace_back(p.front(),p.back());nbt[center].emplace_back(j,0);
        for(int i=0;i<(int)p.size();++i){
            if(i>0)es.emplace_back(p[i-1],p[i]);
            if(p[i]<4){
                turns[p[i]].emplace_back(i==0?center:p[i-1],i+1==(int)p.size()?center:p[i+1]);
                nbt[p[i]].emplace_back(j,0);
            }
        }
    }
    for(auto [u,v]:es)if(u<4&&v<4&&fixs[u][v]<0)return false;
    vr.clear();
    for(int r=0;r<4;++r) if(!turns[r].empty()){
        for(auto [a,b]:turns[r])for(int v:{a,b})if((v>=4||fixs[r][v]<0)&&find(nbs[r].begin(),nbs[r].end(),v)==nbs[r].end())nbs[r].push_back(v);
        if(nbs[r].size()>ll[r].size())return false;
        vr.push_back(r);mk[r].clear();for(int m=0;m<(1<<n);++m)opts[r][m].clear();
        map<int,int> deg;
        for(auto [u,v]:turns[r]){++deg[u];++deg[v];}
        V tips;
        for(auto [v,d]:deg)if(d==1)tips.push_back(v);
        assert(tips.size()==(r==center?0:2));
        V local;
        if(r==center){for(int j=0;j<n;++j)local.push_back(rad[j]);}
        else {
            int prev=-1,now=tips[0];
            local.push_back(now);
            while(now!=tips[1]){
                int v=-1;
                for(auto [u,w]:turns[r]){
                    if(u==now && w!=prev)v=w;
                    if(w==now && u!=prev)v=u;
                }
                assert(v>=0);
                local.push_back(v);prev=now;now=v;
            }
        }
        V p=ll[r];sort(p.begin(),p.end());
        do{
            int m=0;
            auto slot=[&](int v){return v<4&&fixs[r][v]>=0?fixs[r][v]:p[find(nbs[r].begin(),nbs[r].end(),v)-nbs[r].begin()];};
            for(int i=0;i<(int)turns[r].size();++i){
                auto [u,v]=turns[r][i];if(((signs[r]>>slot(u))^(signs[r]>>slot(v)))&1)m^=1<<nbt[r][i].first;
            }
            bool compatible=false;
            int nn=order0[r].size();
            for(int i=0;i<nn;++i)for(int d:{1,-1}){
                bool ok=true;
                for(int j=0;j<(int)local.size();++j)if(slot(local[j])!=order0[r][(i+d*j+nn)%nn]){ok=false;break;}
                compatible|=ok;
            }
            if(!compatible)continue;
            int seen=__builtin_popcount((unsigned)m);
            if(tips.empty()) { if(seen!=swN[r])continue; }
            else {
                 int rem=fullN[r]-(int)deg.size(),have=onesN[r];
                 for(auto [u,d]:deg) have-=(signs[r]>>slot(u))&1;
                 assert(rem>=0&&have>=0&&have<=rem);
                 V bits(rem);for(int j=rem-have;j<rem;++j)bits[j]=1;
                 int a=(signs[r]>>slot(tips[0]))&1,b=(signs[r]>>slot(tips[1]))&1;
                 bool ok=false;
                 do{
                     int tot=seen,prev=a;
                     for(int x:bits){tot+=x!=prev;prev=x;}
                     tot+=prev!=b;
                     if(tot==swN[r]){ok=true;break;}
                 }while(next_permutation(bits.begin(),bits.end()));
                 if(!ok)continue;
            }
            if(opts[r][m].empty())mk[r].push_back(m);
            V pp(p.begin(),p.begin()+nbs[r].size());
            auto& L=opts[r][m];if(nbs[r].size()==p.size() || none_of(L.begin(),L.end(),[&](O& a){return a.x==pp;}))L.push_back({m,pp});
        }while(next_permutation(p.begin(),p.end()));
    }
    sort(vr.begin(),vr.end(),[&](int x,int y){return mk[x].size()<mk[y].size();});
    int want=0;for(int j=0;j<n;++j)want|=((sz[j]/2)&1)<<j;
    V m(vr.size());
    return masks(0,m,want);
}
bool places(int r){
    if(r==4)return shape();
    at[r]=-1;
    if(places(r+1))return true;
    if(r==center || rootMask>>r&1 || !(active>>r&1))return false;
    for(int j=0;j<n;++j)for(int i=1;i<sz[j];++i)if((i&1)==(((colors>>r)&1)==((colors>>center)&1))){
        int v=9+32*j+i;
        bool good=true;for(int z=0;z<r;++z)if(at[z]==v)good=false;
        if(!good)continue;
        at[r]=v;
        if(places(r+1))return true;
    }
    at[r]=-1; return false;
}
bool lengths(int j,int sum,int ex,bool rev){
    if(j==n){
        if(rev){
            for(int k=0;k<n;++k)if(sz[k]!=sz[n-1-k]){
                if(sz[k]>sz[n-1-k])return false;break;
            }
        }
        if(rootMask==0)for(int h=1;h<n;++h)for(int k=0;k<n;++k)if(sz[k]!=sz[(h+k)%n]){
            if(sz[k]>sz[(h+k)%n])return false;break;
        }
        return places(0);
    }
    for(int l=2;l<=4+4*Q;++l)if(!(l&1) && sum+l+2*(n-j-1)<=4*n+4*Q && ex+(l-2)/4<=Q){
        sz[j]=l;if(lengths(j+1,sum+l,ex+(l-2)/4,rev))return true;
    }
    return false;
}
bool fan(){
    V radset=forced;
    const int z=extras.size();
    for(int m=0;m<(1<<z);++m){
        radset=forced;
        for(int a=0;a<z;++a)if(m>>a&1)radset.push_back(extras[a]);
        rootMask=0;for(int a:radset)rootMask|=1<<a;
        if(radset.size()>size_t(n))continue;
        V pos(n);iota(pos.begin(),pos.end(),0);
        do {
            if(!radset.empty()&&pos[0]!=0)break;
            bool rev=true,quot=true;
            for(int j=1;j<(int)radset.size();++j)if(pos[j]*2!=n){rev=false;quot=pos[j]*2<n;break;}
            if(!quot||!is_sorted(pos.begin()+radset.size(),pos.end()))continue;
            for(int j=0;j<n;++j)rad[j]=4+j;
            for(int j=0;j<(int)radset.size();++j)rad[pos[j]]=radset[j];
            if(lengths(0,0,0,rev))return true;
        }while(next_permutation(pos.begin(),pos.end()));
    }
    return false;
}
int main(){
    cin>>center>>n>>Q>>active>>art>>colors;
    for(int r=0;r<4;++r){
        cin>>signs[r]>>fullN[r]>>onesN[r]>>swN[r]>>len0[r]; for(int j=0;j<fullN[r];++j){int x;cin>>x;order0[r].push_back(x);}while(len0[r]--){int x;cin>>x;ll[r].push_back(x);}
        fill(fixs[r],fixs[r]+4,-1);
    }
    cin>>required;while(required--){
        int a,b,x,y;cin>>a>>b>>x>>y;F.emplace_back(a,b);fixs[a][b]=x;fixs[b][a]=y;
        if(a==center)forced.push_back(b);
        if(b==center)forced.push_back(a);
    }
    // All special adjacencies are prescribed in the input.
    int k;cin>>k;while(k--){int a,b;cin>>a>>b;basee.emplace_back(a,b);}
    cout<<fan()<<'\n';
}
