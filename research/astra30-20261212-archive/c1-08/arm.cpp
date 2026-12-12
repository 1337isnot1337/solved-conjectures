#include "colgame.h"
// old P: X-Y 01, S-X T-Y 23
// Q: X-Y 012, all else common 2. q adjacent X,Y.
struct Explore{
 Eval<4,13> old;
 Eval<5,13> big;
 int cases=0,flips=0,restored=0,separated=0,both=0;
 void trial(Game g,U X,U Y,U S,U T,U cross){
   array<U,4> p={S|T,S|T,X|Y,X|Y}; array<U,5> w={0,S|T,S|T,X|Y,X|Y}; 
   old.set(g);big.set(g);cases++;
   if(!old.solve(g.all,p,false))return;
   if(big.solve(g.all,w,false))return;
   flips++;
   // test if restoring type 2 on X,Y helps, and type 0 on S,T
   for(int test=0;test<2;test++){
     auto f=p;f[2*test]=0;sort(f.begin(),f.end());
     if(old.solve(g.all,f,false)){restored++;cout<<"REST "<<g.code()<<" "<<X<<" "<<Y<<" "<<S<<" "<<T<<" "<<test<<endl;}
   }
   for(int k=0;k<2;k++){
     U first=k?X|Y:S|T; U second=k?S|T:X|Y;
     Game h=g;int m=h.n;U V=1u<<m;h.n++;h.all|=V;
     BITS(v,first)h.edge(idx(v),m);
     for(U mask: {4u,1u,5u,3u,7u}){
      auto f=array<U,4>{0,first,second,second};
      for(int c=0;c<3;++c)if(!(mask>>c&1))f[c+1]|=V;
      sort(f.begin(),f.end());
      for(int wait=0;wait<2;wait++){
       Game l=h; if(wait){ l.all|=1u<<l.n;l.n++; }
       old.set(l);big.set(l);
       array<U,5> r{};copy(f.begin(),f.end(),r.begin()+1);
       bool prior=old.solve(l.all,f,false);
       if(prior)both++;
       if(!big.solve(l.all,r,true)){
        separated++;
        if(separated<10)cout<<"ASEP "<<l.code()<<" "<<k<<" "<<X<<" "<<Y<<" "<<S<<" "<<T<<" "<<mask<<" "<<wait<<endl;
       }
       if(prior&&!big.solve(l.all,r,false)){
         cout<<"FOUND "<<l.code();for(auto v:f)cout<<" "<<v;cout<<endl;exit(0);
       }
      }
     }
   }
   if(flips%10==0)cerr<<cases<<" flips "<<flips<<" restored "<<restored<<" Asep "<<separated<<" prior "<<both<<" cpu "<<clock()*1./CLOCKS_PER_SEC<<endl;
 }
 void run(int bound){
  for(int n=7;n<=bound;n++)
   for(int a=2;a<=4;a++)for(int b=1;b<=3;b++)for(int c=1;c<=b;c++)for(int d=0;d<=2;d++)
    for(int ss=1;ss<=2;ss++)for(int tt=1;tt<=2;tt++)for(int uu=1;uu<=2;uu++){
     if(a+b+c+d+ss+tt+uu!=n)continue;
     Game g;g.init(n);U todo=g.all;
     auto make=[&](int cnt){U r=0;for(int i=0;i<cnt;i++){r|=lo(todo);todo^=lo(todo);}return r;};
     U X=make(a),Y1=make(b),Y2=make(c),Y3=make(d),Y=Y1|Y2|Y3,S=make(ss),T1=make(tt),T2=make(uu),T=T1|T2;
     auto join=[&](U l,U r){BITS(i,l)BITS(j,r)g.edge(idx(i),idx(j));};
     join(X,Y|S);join(Y1,T1);join(Y2,T2);
     trial(g,X,Y,S,T,0);
   }
   cerr<<"total "<<cases<<" "<<flips<<" "<<restored<<" "<<separated<<" "<<both<<" "<<clock()*1./CLOCKS_PER_SEC<<endl;
 }
};
int main(int argc,char**argv){Explore e;e.run(atoi(argv[1]));}
