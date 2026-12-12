#define NO7GEN
#include "o7.cpp"
int main(){
 init();
 auto f=fopen("orbit7","rb");
 Rec t;
 long long np[16]={},cnt[16]={},scores[30]={};
 while(fread(&t,sizeof(t),1,f)){
   auto&q=g[t.id[0]];
   int sym=0;
   for(int v=0;v<6;v++)sym+=t.id[v]==t.id[0]&&t.a[v]==t.a[0];
   int eq=0;
   for(auto&p:q.sym){
    bool pass=true;
    for(int j=0;j<6;j++){
     int c=t.a[0]>>(4*j)&15;
     int z=c==15?15:q.c[e[p[l[c]]][p[r[c]]]];
     if(z!=(t.a[0]>>(4*p[j])&15)){pass=false;break;}
    }
    eq+=pass;
   }
   assert(eq&&sym&&720%(sym*eq)==0);
   int num=720/(sym*eq);
   np[t.n]+=num;cnt[t.n]++;
   scores[t.win<0?0:t.win&15]+=num;
 }
 long long tot=0;
 for(int i=7;i<=15;i++){
   cout<<i<<" "<<np[i]<<" classes "<<cnt[i]<<endl;
   tot+=np[i];
 }
 cout<<"total "<<tot<<endl;
 for(int i=0;i<30;i++)if(scores[i])cout<<"score "<<i<<" "<<scores[i]<<endl;
}
