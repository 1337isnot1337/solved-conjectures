#include<cstdint>
extern "C" void calc(int n,const uint16_t* s,const double* y,double *o){
 unsigned char T[7776][5];
 for(int i=0;i<7776;i++){int j=i;for(int k=4;k>=0;k--){T[i][k]=k*6+j%6;j/=6;}}
 for(int q=0;q<n;q++){
  double sum=0.;
  for(int j=0;j<6;j++){
   const double* a=y+30*s[0];
   const unsigned char *b=T[s[1]];
   sum+=a[b[0]]+a[b[1]]+a[b[2]]+a[b[3]]+a[b[4]];
   s+=2;
  }
  o[q]=sum;
 }
}
extern "C" void adj(int n,const uint16_t* s,const double* g,double *o){
 unsigned char T[7776][5];
 for(int i=0;i<7776;i++){int j=i;for(int k=4;k>=0;k--){T[i][k]=k*6+j%6;j/=6;}}
 for(int q=0;q<n;q++){
  double v=g[q];
  if(v==0.){s+=12;continue;}
  for(int j=0;j<6;j++){
   double* a=o+30*s[0];const unsigned char *b=T[s[1]];
   for(int x=0;x<5;x++)a[b[x]]+=v;
   s+=2;
  }
 }
}
