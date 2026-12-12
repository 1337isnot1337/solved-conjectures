#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
constexpr int n=46;
constexpr int L=46*46*46;
struct Bag {
  vector<int64_t> val;
  vector<int> ids;
  Bag():val(L) {}
  void clear(){for(int i:ids)val[i]=0; ids.clear();}
  void plus(int i,int64_t x){assert(i>=0&&i<L); if(val[i]==0) ids.push_back(i); val[i]+=x;}
  void add(const Bag& src,int delta){
    for(int i:src.ids) plus(i+delta,src.val[i]);
  }
};
Bag a[2],b[2],current,output;
int main(){
  int t,N;assert(scanf("%d",&N)==1);
  while(scanf("%d",&t)==1){
    current.clear(); current.plus(0,1);
    for(int r=0;r<t;++r){
      int m;assert(scanf("%d",&m)==1);
      output.clear();
      for(int start=0;start<2;++start){
        a[0].clear();a[1].clear();a[start].add(current,0);
        int len=2*m-(r==0);
        for(int j=1;j<=len;++j){
          b[0].clear();b[1].clear();
          for(int k=0;k<2;++k)
          for(int y=0;y<2;++y){
            if(j==2*m && y!=start)continue;
            int left=(j&1)?k:y, right=(j&1)?y:k;
            b[y].add(a[k],left+n*right+n*n*left*right);
          }
          swap(a[0],b[0]);swap(a[1],b[1]);
        }
        output.add(a[0],0);output.add(a[1],0);
      }
      swap(current,output);
    }
    int64_t total=0;
    for(int i:current.ids) total+=current.val[i];
    assert(total==(int64_t(1)<<(N+1)));
    for(int a=3;a<=N-3;a++)if(a%3!=2)for(int b=3;b<=N-3;b++)if(b%3!=2)
      for(int k=max(0,a+b-N);k<=min(a,b);k++){
        auto x=current.val[a+n*b+n*n*k];
        fwrite(&x,8,1,stdout);
      }
  }
}
