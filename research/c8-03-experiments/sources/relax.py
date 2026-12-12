from pathlib import Path
s=Path("Kfilter.cpp").read_text()
a=s.index('void eliminate')
b=s.index('void rec')
s=s[:a]+"""constexpr u I=83968;
long long data[11]={};
u NI=0;
void eliminate(state s){
 cnt++; ++data[0];
 for(int c=0;c<k;c++){
   u b=s.cls[c];
   for(int a=0;a<k;a++)if(a!=c)b&=s.ban[a];
   assert(b);
   if(!(b&~NI))++data[1];
   if(b&~I)continue;
   ++data[2];
   for(int d=0;d<k;d++)if(d!=c){
     u b2=(s.cls[c]|s.cls[d])&~(I|NI);
     for(int t=0;t<k;t++)if(t!=c && t!=d)b2&=s.ban[t];
     if(!b2){
        ++data[3];
        if(!(I&s.cls[d]))++data[4];
     }
   }
 }
}
"""+s[b:]
s=s.replace('indep(0,0,all,0);','remain=1;for(int v=0;v<n;v++)if(I>>v&1)NI|=g[v];').replace('cerr<<id<<','for(auto x:data)cerr<<x<<" ";cerr<<"\\n";cerr<<id<<')
Path("relax.cpp").write_text(s)
