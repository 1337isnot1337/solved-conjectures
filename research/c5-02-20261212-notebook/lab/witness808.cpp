// Check the extremal example after contracting the odd horizontal paths of a vertex set.
#include <array>
#include <iostream>
#include <vector>
#include <utility>
using namespace std;
struct Row {
  int parts;
  vector<pair<int,int>> select;
} rows[16];
int rev(int x){
  int y=0;
  for(int i=0;i<5;i++)if(x>>i&1)y|=(1<<(4-i));
  return y;
}
using DP=array<int,32>;
int seen=0,minimum=100,failed=0;
int seq[5];
void test(int r,int total,const vector<DP> &old){
  for(int code=0;code<16;code++){
    seq[r]=code;
    const auto &q=rows[code];
    int size=total+q.parts;
    vector<DP> next(old.size());
    int alpha=0;
    for(int j=0;j<int(old.size());j++){
      if(r==4){
        int ban=rev(rows[seq[0]].select[j].first);
        for(auto [x,n]:q.select) if(!(x&ban))alpha=max(alpha,old[j][31-x]+n);
      }else{
        auto &d=next[j];
        d.fill(-100);
        for(auto [x,n]:q.select)d[x]=old[j][31-x]+n;
        for(int b=1;b<32;b*=2)for(int z=0;z<32;z++)if(z&b)d[z]=max(d[z],d[z^b]);
      }
    }
    if(r<4)test(r+1,size,next);
    else{
      seen++;
      minimum=min(minimum,2*alpha-size);
      if(alpha<size/2){
        if(!failed){
          for(auto z:seq)cerr<<z<<" ";
          cerr<<"alpha="<<alpha<<" size="<<size<<"\n";
        }
        failed++;
      }
    }
  }
}
int main(){
  for(int s=0;s<16;s++){
    rows[s].parts=1+__builtin_popcount(s);
    for(int x=0;x<32;x++)
      if(!((x^(x>>1))&~s&15))
        rows[s].select.emplace_back(x,__builtin_popcount(x&((s<<1)|1)));
  }
  for(int s=0;s<16;s++){
    seq[0]=s;
    vector<DP> a;
    for(auto [mask,n]:rows[s].select){
      DP d;
      for(int m=0;m<32;m++)d[m]=(mask&~m)?-100:n;
      a.push_back(d);
    }
    test(1,rows[s].parts,a);
  }
  cout<<"5x5 partitions "<<seen<<" minimum 2*alpha-size "<<minimum<<" failures "<<failed<<"\n";
}

