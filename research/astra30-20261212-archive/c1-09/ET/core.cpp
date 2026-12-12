#define main saved_main
#include "relax.cpp"
#undef main
#include <cstring>
alignas(64) double a[F],z[F],tmp[F],tmp2[F],res[M],gain[F],sigma[N];long long no[N];
alignas(64) double ss[M],dual[M];
double grad(double *t,double *out,bool save=false){
 double obj=0;fill(out,out+F,0.);
 for(int q=0;q<M;q++){
  double s=0;
  for(auto &b:S[q]){
   auto co=codes[b[1]];double *p=t+(b[0]*30);
   s+=p[co[0]]+p[co[1]]+p[co[2]]+p[co[3]]+p[co[4]];
  }
  double v=target[q]-s;
  if(save)ss[q]=s;
  if(v<=0){if(save)dual[q]=0;continue;}
  v*=inv[q];obj+=v*v;
  v*=inv[q];if(save)dual[q]=v;
  for(auto &b:S[q]){
   auto co=codes[b[1]];double *p=out+(b[0]*30);
   for(int j=0;j<5;j++)p[co[j]]+=v;
  }
 }
 // centered gradient
 for(int j=0;j<F;j+=6){
  double s=0;for(int k=0;k<6;k++)s+=out[j+k];
  for(int k=0;k<6;k++)out[j+k]-=s/6.;
 }
 fill(tmp2,tmp2+F,0.);
 for(int j=0;j<F;j++)tmp2[orbit[j]]+=out[j];
 for(int j=0;j<F;j++)out[j]=tmp2[orbit[j]]*mass[orbit[j]]*gain[j];
 return obj;
}
double nrm(const double *p,int n){double v=0;for(int j=0;j<n;j++)v+=p[j]*p[j];return v;}
void save_(const string &path,double *p,int n){
 FILE *f=fopen(path.c_str(),"wb");if(!f)abort();fwrite(p,8,n,f);fclose(f);
}
int main(int argc,char**argv){
 np("core.npy",W,N);np("danger.npy",no,N);np("autmap.npy",orbit,F);np("S6.dat",S,M,0);
 int maxit=atoi(argv[1]);string path=argv[2];int mode=atoi(argv[3]);
 for(int j=0;j<7776;j++){int t=j;for(int i=4;i>=0;i--){codes[j][i]=i*6+t%6;t/=6;}}
 for(auto i:orbit)mass[i]++;
 for(double &r:mass)if(r>0)r=1./r;
 for(auto &row:S)for(auto &b:row)sigma[b[0]]++;
 for(int i=0;i<F;i++)gain[i]=600./sigma[i/30];
 for(int q=0;q<M;q++){
  int k=0,k2=0;double p=0;
  for(auto &b:S[q]){k+=!no[b[0]];k2+=!W[b[0]];p+=gain[b[0]*30];}
  target[q]=k?1.:(k2?.008:0.);
  inv[q]=sqrt(6./p);
 }
 for(int i=0;i<F;i++) if(W[i/30])gain[i]=0;
 if(argc>4)np(argv[4],a,F,0);
 double step=.0006,prev=1e100;int m=0,rs=0;
 copy(a,a+F,y);
 for(int t=0;t<=maxit;t++){
  int check=t==0||t==10||t==25||t%50==0||t==maxit;
  m++;double w=double(m-1)/(m+2);
  for(int j=0;j<F;j++)z[j]=a[j]+w*(a[j]-y[j]);
  double f=grad(z,tmp,check);
  if(check){
   int n=0,u=0,v=0;double low=1e6,lo=1e6,sum=0;
   for(int i=0;i<M;i++){if(ss[i]<-1.e-8)n++;if(ss[i]<0.1&&target[i]>0)u++;if(ss[i]<target[i])v++;low=min(low,ss[i]);if(target[i])lo=min(lo,ss[i]);sum+=dual[i]*target[i];}
   printf("%d err %.7g grad %.6g min %.5g goal %.5g neg %d goal-miss %d act %d mass %.7g norm %.4g step %.4g restarts %d\n",t,sqrt(f),sqrt(nrm(tmp,F)),low,lo,n,u,v,sum,sqrt(nrm(z,F)),step,rs);fflush(stdout);
   save_(path+".dat",z,F);save_(path+".scores",ss,M);save_(path+".dual",dual,M);
  }
  if(f>prev*1.18){step*=.5;copy(a,a+F,y);m=0;rs++;continue;}
  if(f>prev*1.002){m=0;rs++;}
  prev=f;
  for(int j=0;j<F;j++){y[j]=a[j];a[j]=z[j]+step*tmp[j];}
 }
}
