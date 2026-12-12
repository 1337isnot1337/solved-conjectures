#include <stdlib.h>
#include <stdint.h>
#include <stdio.h>
using word=uint64_t;
int main(int argc,char**argv){
 int n=argc<2?100:atoi(argv[1]), M=3*n+6, W=(n+65)/64;
 word *used=(word*)calloc((size_t)M*W,sizeof(word));
 int *fr=(int*)calloc(M,sizeof(int));int *hi=(int*)calloc(M,sizeof(int)),*p=(int*)calloc(M,sizeof(int)),*degree=(int*)calloc(M,sizeof(int));
 for(int i=1;i<M;i++){hi[i]=i;}
 FILE*tab=argc>=3?fopen(argv[2],"w"):nullptr;
 for(int i=1;i<=n;i++){
  auto row=used+(size_t)i*W; int missed=0,maxj=0,premis=0;
  for(int j=i+1;j<=3*i+2;j+=2){
   int c=hi[i]<hi[j]?hi[i]:hi[j];
   auto col=used+(size_t)j*W;
   int b=fr[i]>fr[j]?fr[i]:fr[j];
   while(b*64<=c && (row[b]|col[b])==~word(0))++b;
   word free=~(row[b]|col[b]); int k=b*64+(free?__builtin_ctzll(free):64);
   if(k>c){missed++;continue;}
   if(2*(j-i)>=4*k+6){fprintf(stderr,"bound fails %d %d %d %d\n",i,j,k,c);return 2;}
   if(tab && ((k>=1400&&k<=1500)||i==3900||j==3900))fprintf(tab,"%d %d %d\n",i,j,k);
   row[b]|=word(1)<<(k%64);col[b]|=word(1)<<(k%64);degree[i]++;degree[j]++;maxj=j;
   while(fr[i]<W-1 && row[fr[i]]==~word(0))fr[i]++;
   while(fr[j]<W-1 && col[fr[j]]==~word(0))fr[j]++;
   if(k==i){
     if(p[i]||p[j]){fprintf(stderr,"partner contradiction\n");return 3;}
     premis=missed;
     p[i]=j;p[j]=i;hi[j]=i;
   }
   if(degree[i]==hi[i]+1)break;
  }
  if(!p[i]||degree[i]!=hi[i]+1){fprintf(stderr,"not saturated %d %d %d %d %d\n",i,p[i],degree[i],hi[i],maxj);return 4;}
  if(p[i]>i)printf("%d %d %d %d %.8f %d %d %d\n",i,p[i],2*i+3,2*p[i]+3,double(2*p[i]+3)/(2*i+3),premis,missed,maxj);
 }
 if(tab)fclose(tab);
}
