#include <bits/stdc++.h>
using namespace std;
using Mask=unsigned;
struct Column{ int n,at[5]; } columns[17];
int seq[5],adj[25],N,fail=0,low=20,per[30]={},step=0,minS[5];
bool independent(int target,Mask cand){
    if(!target)return true;
    if(__builtin_popcount(cand)<target)return false;
    int v=__builtin_ctz(cand);
    Mask other=cand^(1u<<v);
    if(independent(target-1,other & ~adj[v]))return true;
    return (other & adj[v]) && independent(target,other);
}
void edge(int i,int j,int r,int s){
  if(seq[i]==16||seq[j]==16)return;
  int u=columns[seq[i]].at[r],v=columns[seq[j]].at[s];
  u+=i*5;v+=j*5;
  adj[u]|=1<<v;adj[v]|=1<<u;
}
void test(int pos){
  if(pos<5){
    for(int k=0;k<=16;k++){seq[pos]=k;test(pos+1);}return;
  }
  N=0;
  Mask cand=0;fill(adj,adj+25,0);
  for(int j=0;j<5;j++){
    int k=columns[seq[j]].n;
    N+=k;
    cand|=((1u<<k)-1)<<(5*j);
    for(int r=0;r<5 && j>0;r++)edge(j-1,j,r,r);
    edge(j,4-j,0,4);
  }
  for(int v=0;v<25;v++)if(adj[v]>>v&1)cand&=~(1u<<v);
  if(!independent(N/2,cand)){
    if(fail<5){for(auto a:seq)cerr<<a<<" ";cerr<<" n="<<N<<"\n";}
    if(N<low){low=N;copy(seq,seq+5,minS);}
    ++fail;per[N]++;
  }
  ++step;
}
int main(){
 for(int i=0;i<16;i++){
  auto &t=columns[i]; t.n=1;
  for(int j=0;j<5;j++){
   t.at[j]=t.n-1;
   t.n+=i>>j&1;
  }
 }
 test(0);
 cout<<"Tested "<<step<<", failed "<<fail<<"\n";
 if(fail){for(int i=0;i<26;i++)cout<<per[i]<<" ";cout<<"\n";for(int i:minS)cout<<i<<" ";cout<<"\n";}
}
