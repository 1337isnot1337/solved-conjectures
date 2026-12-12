#define WILD_NUMBER_SOCKET_PAIR_LIBRARY
#include "hub_pair_bounds.cpp"
int main(int argc,char** argv) {
 int n=stoi(argv[1]), m=stoi(argv[2]), d=stoi(argv[3]), x=stoi(argv[4]);
 Range M={m,m},D={d,d},X={x,x},F={x-10*d,x-10*d};
 auto tables=readTables(n);
 auto cs=census(n);
 Model model(n,M,D,X,F,96,tables,cs);
 Range b=model.shortAvoidance(m,D,X,true);
 cout<<0<<" "<<m<<" "<<b.lo<<" "<<b.hi<<endl;
 for(int q=3;q<=n-9;q+=3){
  vector<Int> vals;
  Int cap=regionalCap(model,q,0,&vals);
  for(int v=0;v<(int)vals.size();v++)if(vals[v]>=0)
   cout<<q<<" "<<v<<" "<<min(vals[v],cap)<<" "<<tables[q][v].hi<<"\n";
 }
}

