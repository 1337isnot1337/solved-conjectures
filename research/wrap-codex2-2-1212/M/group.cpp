#include "common.cpp"
double hg[N+1][N][N];
void setup(){
 for(int s=1;s<=N;s++){
    int u=s/3;
    hg[s][0][0]=1.;
    for(int d=0;d<s&&d+1<N;d++)for(int x=0;x<=d;x++){
      double p=hg[s][d][x];
      if(p<=0)continue;
      double r=double(u-x)/(s-d);
      hg[s][d+1][x]+=p*(1-r);hg[s][d+1][x+1]+=p*r;
    }
 }
}
vector<double> operator*(vector<double> x,vector<double> y){
 vector<double> v(x.size()+y.size()-1);
 for(int u=0;u<x.size();u++)for(int t=0;t<y.size();t++)v[u+t]+=x[u]*y[t];
 return v;
}
double cost(Tournament &t,int p[],vector<int>&G){
 double sum=0;
 for(int j=0;j<n;j++){
   int u=0;
   vector<double> x={1};
   for(int v:G){
      int d=0;
      for(int a=u;a<v;a++)d+=t.g[p[j]][p[a]];
      int s=v-u-(u<=j&&j<v);
      vector<double> y(hg[s][d],hg[s][d]+1+min(d,s/3));
      x=x*y;
      u=v;
   }
   for(int i=1+t.d[p[j]]/2;i<x.size();i++)sum+=x[i];
 }
 return sum;
}
double optimum(Tournament&t,int mode){
 int p[N];iota(p,p+n,0);
 stable_sort(p,p+n,[&](int x,int y){return t.d[x]<t.d[y];});
 if(mode){
   for(int k=0;k<n;k++){
    int v=k;
    for(int x=k+1;x<n;x++){
     int cv=0,cx=0;
     for(int j=k;j<n;j++){cv+=t.g[p[v]][p[j]];cx+=t.g[p[x]][p[j]];}
     if(cx<cv || (cx==cv&&t.d[p[x]]<t.d[p[v]]))v=x;
    }
    swap(p[k],p[v]);
   }
 }
 double low=1e9;
 for(int w:{3,6,9,15,n}){
  vector<int> G;
  for(int a=w;a<n;a+=w)G.push_back(a);
  G.push_back(n);
  double v=cost(t,p,G);
  for(int pass=0;pass<4;pass++){
   bool ok=0;
   for(int z=3;z<n;z+=3){
    vector<int> H=G;auto it=lower_bound(H.begin(),H.end(),z);
    if(*it==z)H.erase(it);else H.insert(it,z);
    double b=cost(t,p,H);
    if(b+1e-9<v){G=H;ok=1;v=b;}
   }
   if(!ok)break;
  }
  low=min(low,v);
 }
 return low;
}
int main(){
 setup();Tournament t,b;
 for(n=9;n<81;n+=6){
  double worst=-1;int a=0,c=0;
  for(int r=0;r<=7;r++)for(int k=1;k<=18;k+=2){
   t.random(k,r);double v=optimum(t,0);if(v>worst)v=min(v,optimum(t,1));
   if(v>worst){b=t;worst=v;a=r;c=k;}
  }
  printf("n %d: %.8f kind=%d k=%d\n",n,worst,a,c);b.print();fflush(stdout);
 }
}
