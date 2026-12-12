#define main mainold
#include "glue.cpp"
#undef main
int main(){
 string l;int n=0;
 while(getline(cin,l)){
  n++;istringstream in(l);string m,t,c;int av,uv;P q;in>>m>>t>>av>>uv>>c>>q.p[0]>>q.p[1]>>q.p[2]>>q.p[3];q.g.g6(c);
  auto &g=q.g;auto &p=q.p;
  a.set(g);b.set(g);
  auto fv=p;fv[0]|=g.e[7];for(auto&f:fv)f&=127;
  array<U,5> w={fv[0],fv[1],fv[2],fv[3],0};
  vector<string> outputs;int oc=0;
  for(int d=0;d<2;d++){
    string r="";
    for(int i=0;i<7;i++)for(int j=0;j<4+d;j++)if(!(w[j]>>i&1)){
     if(d?b.after(127,w,true,i,j):a.after(127,fv,true,i,j)){r+=to_string(i)+to_string(j)+",";if(d)oc++;}
    }
    outputs.push_back(r);
  }
  cout<<oc<<" "<<n<<" "<<outputs[0]<<" "<<outputs[1]<<" "<<l<<endl;
 }
}
