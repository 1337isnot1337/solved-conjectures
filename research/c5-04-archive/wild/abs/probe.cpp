#define WILD_NUMBER_SOCKET_PAIR_LIBRARY
#include "hub_pair_bounds.cpp"
int main(int argc,char** argv) {
 if(argc!=8)return 1;
 int n=stoi(argv[1]), t=n/3;
 Range m={stoi(argv[2]),stoi(argv[3])}, d={stoi(argv[4]),stoi(argv[5])}, x={stoi(argv[6]),stoi(argv[7])};
 int k=n/2; Int w=choose2(n);
 auto H=[=](int r)->Int{return r*(n-6+3*(k-2))-w*(k-3);};
 Range f={max({Int(0),x.lo-10*d.hi,ceilDiv(H(m.lo),10),ceilDiv(H(m.lo)-9*d.hi,2)}),
             min(x.hi-10*d.lo,H(m.hi))};
 Census cs=census(n);
 auto tables=readTables(n,1);
 Model full(n,m,d,x,f,96,tables,cs,1);
 Model side(n,m,d,x,f,96,readTables(n,0),cs,0);
 for(int r=m.lo;r<=m.hi;r++){
    auto mass=full.shortAvoidance(r,d,x,true);
    cout<<0<<" "<<r<<" "<<mass.lo<<" "<<mass.hi<<"\n";
 }
 for(int j=2;j<=t-2;j++){
  for(int h:{0,1}){
    int q=3*j+h;
    Model &a=h?full:side;
    vector<Int> vals;
    Int cap=regionalCap(a,q,h,&vals);
    for(int v=0;v<(int)vals.size();v++)if(vals[v]>=0)
        cout<<q<<" "<<v<<" "<<min(vals[v],cap)<<"\n";
  }
 }
}

