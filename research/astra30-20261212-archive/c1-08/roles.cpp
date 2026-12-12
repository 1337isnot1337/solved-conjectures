#define main f_main
#include "glue.cpp"
#undef main
string describe(P s,U only=~0u){
 auto &g=s.g;auto &q=s.p;
 a.set(g);
 string out="";
 for(int i=0;i<s.g.n;++i)if(only>>i&1)for(int c=0;c<4;c++)if(!(q[c]>>i&1)){
  auto w=q;w[c]|=g.e[i];U v=g.all^(1u<<i);
  for(auto &r:w)r&=v;
  out+=to_string(i)+to_string(c)+":";
  int count=0;
  BITS(j,v)for(int d=0;d<4;d++)if(!(w[d]&lo(j))&&a.after(v,w,true,idx(j),d)){
    out+=string(1,char('0'+idx(j)))+to_string(d)+" ";count++;
  }
  if(!count)out+="FAIL";
  out+="\n";
 }
 return out;
}
int main(){
 string s;
 while(getline(cin,s)){
   P p;istringstream in(s);string c;in>>c>>p.p[0]>>p.p[1]>>p.p[2]>>p.p[3];p.g.g6(c);
   for(int i=0;i<p.g.n;++i){cout<<i<<" ";for(int j=0;j<4;j++)if(!(p.p[j]>>i&1))cout<<j;cout<<" -";BITS(x,p.g.e[i])cout<<" "<<idx(x);cout<<endl;}
   cout<<describe(p);
 }
}
