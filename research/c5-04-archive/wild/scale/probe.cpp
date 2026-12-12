#define WILD_NUMBER_FOREST_LIBRARY
#include "check.cpp"
int main(int argc,char** argv) {
 if(argc!=6)return 1;
 int n=stoi(argv[1]), h=stoi(argv[2]), m=stoi(argv[3]), d=stoi(argv[4]), x=stoi(argv[5]);
 Range M={m,m},D={d,d},X={x,x},F={x-10*d,x-10*d};
 Verification data(n,128,0,1);
 Model model(n,M,D,X,F,128,data.rootAvoid,data.cs,h);
 Range b=model.shortAvoidance(m,D,X,true);
 cout<<"short "<<b.lo<<" "<<b.hi<<endl;
 if(h)data.readRules(h==9?"reverse-bounds.txt":"p6-reverse.txt",data.reverse);
 if(h==6){data.rr.clear();data.readRules("p6-forward.txt",data.rr);}
 for(auto &r:data.rr)if(r.lo<=m&&m<=r.hi)
   cout<<"forward "<<r.longUpper(model,m,D,X)<<endl;
 for(auto &r:data.reverse)if(r.lo<=m&&m<=r.hi)
   cout<<"reverse "<<r.longUpper(model,m,D,X)<<endl;
}

