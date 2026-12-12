#define WILD_NUMBER_SOCKET_PAIR_LIBRARY
#include "hub_pair_bounds.cpp"
int main(int argc,char**argv){
 int n=atoi(argv[1]),r=atoi(argv[2]),v=atoi(argv[3]),dx=atoi(argv[4]),xx=atoi(argv[5]);
 Range m={v,v},d={dx,dx},x={xx,xx},y={xx-10*dx,xx-10*dx};
 auto tab=readTables(n,r);
 for(int q=r-3;q>0;q-=3)tab[q].assign(q*(q-1)/2+1,{unit,unit});
 auto cs=census(n);
 Model model(n,m,d,x,y,48,tab,cs,r);
 Range b=model.shortAvoidance(v,d,x,true);
 cout<<0<<" "<<v<<" "<<b.lo<<" "<<b.hi<<endl;
 for(int q=r;q<=n;q+=3){
  vector<Int> vals;
  auto cap=regionalCap(model,q,r,&vals);
  for(int h=0;h<(int)vals.size();h++)if(vals[h]>=0)
    cout<<q<<" "<<h<<" "<<min(vals[h],cap)<<" "<<tab[q][h].hi<<"\n";
 }
}
