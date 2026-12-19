#include "common.cpp"
struct C{
 int h[N],w[N];
 double p[N],val;
 int group[N];
 double cost(int v,Tournament&t){
   double u[32]={1};
   int z=0;
   for(int k=0;k<n;){
     int s=h[k],a=0;
     for(int i=k;i<k+s;i++)a+=t.g[v][i];
     s-=(v>=k&&v<k+s);
     int r=s/3;
     for(int j=z+r;j>=0;j--){
        double q=0;
        for(int i=max(0,j-z);i<=r&&i<=j;i++)q+=u[j-i]*hg[s][a][i];
        u[j]=q;
     }
     z+=r;k+=h[k];
   }
   double p=0;
   for(int j=t.d[v]/2+1;j<=z;j++)p+=u[j];
   return p;
 }
 void init(Tournament&t,vector<int> a){
  val=0;int j=0;
  for(int k:a){if(j+k>n)break;h[j]=k;j+=k;}
  while(j<n){h[j]=3;j+=3;}
  for(int v=0;v<n;v++)val+=(p[v]=cost(v,t));
 }
};
double update(Tournament&t,vector<C>&a,int i,int j){
 t.g[i][j]^=1;t.g[j][i]^=1;t.d[i]+=2*t.g[i][j]-1;t.d[j]+=2*t.g[j][i]-1;
 double p=1e9;for(auto&c:a){
   c.val-=c.p[i]+c.p[j];c.val+=(c.p[i]=c.cost(i,t))+(c.p[j]=c.cost(j,t));
   p=min(p,c.val);
 }
 return p;
}
bool ok(Tournament&t,int i,int flip){
 if(!t.g[i][flip])return true;
 int cnt=0;
 for(int j=i-1;j>=0;j--){
    cnt+=2*(t.g[i][j]^(j==flip))-1;
    if(cnt<0)return false;
 }
 return true;
}
int main(int argc,char**argv){
 n=atoi(argv[1]); setup();int k=atoi(argv[2]);
 double maxcost=-1;
 for(int run=0;run<6;run++){
   Tournament t,b;
   for(int i=0;i<n;i++)for(int j=0;j<i;j++)t.g[i][j]=1;
   t.deg();vector<C> a;
   for(int h:{3,6,9,12,15,18,21,24,30,36,45,51,60}){
     if(h>n||(k==1&&h!=3))continue;
     C c;c.init(t,{h});a.push_back(c);
     if(k==3)for(int g:{6,12,18,30})if(h+g<=n){c.init(t,{h,g});a.push_back(c);}
   }
   double p=a[0].val,greatest=-1;
   for(int steps=0;steps<18000;steps++){
     int i=rnd()%n,j=rnd()%n;if(i==j)continue;if(i<j)swap(i,j);
     if(!ok(t,i,j))continue;
     int z=0,pass=1;
     for(int l=j+1;l<n;l++)if((z+=1-2*(t.g[j][l]^(l==i)))<0){pass=0;break;}
     if(!pass)continue;
     double q=update(t,a,i,j);
     double temp=.02*pow(1.-steps/18000.,3);
     if(q<p-1e-11 && unif()>=exp((q-p)/temp)){update(t,a,i,j);continue;}
     p=q;
     if(p>greatest){b=t;greatest=p;}
   }
   if(greatest>maxcost){maxcost=greatest;printf("n=%d k=%d run %d max %.8f\n",n,k,run,greatest);b.print();fflush(stdout);}
 }
}
