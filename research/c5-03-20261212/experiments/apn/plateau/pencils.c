#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <assert.h>
static int off[6][6];
static uint8_t pf[32768],good[32768];
static int edge(int i,int j){return 1<<off[i][j];}
static int nonsing(int a){
 int p=0;
 for(int k=1;k<6;k++){
  if(!(a&edge(0,k)))continue;
  int d[4],j=0;
  for(int i=1;i<6;i++)if(i!=k)d[j++]=i;
  for(int i=1;i<4;i++){
    int x=d[1+i%3],y=d[1+(i+1)%3];
    if((a&edge(d[0],d[i])) && (a&edge(x,y)))p^=1;
  }
 }
 return p;
}
static int unif(int v,int a,int b){
 return pf[v]&&pf[v^a]&&pf[v^b]&&pf[v^a^b];
}
int main(void){
 int k=0;
 for(int i=0;i<6;i++) for(int j=i+1;j<6;j++)off[i][j]=off[j][i]=k++;
 int total=0;
 for(int v=0;v<(1<<15);v++)total+=(pf[v]=nonsing(v));
 printf("nonsingular %d\n",total);
 assert(total==13888);
 for(int d=0;d<=2;d+=2){
   int a=d?edge(2,4)^edge(3,5):edge(2,3)^edge(4,5);
   int b=d?edge(0,4)^edge(1,5):edge(0,1)^edge(4,5);
   int list[1<<13],s=0, pair=0, sub=0;
   for(int v=0;v<(1<<15);v++){
    good[v]=unif(v,a,b);
    if(good[v]&&v<(v^a)&&v<(v^b)&&v<(v^a^b))list[s++]=v;
   }
   for(int i=0;i<s;i++){
     int x=list[i];
     for(int j=i+1;j<s;j++){
       int y=list[j];if(!good[x^y])continue;
       pair++;
       for(int r=j+1;r<s;r++){
         int z=list[r];if(x== (y^z))continue;
         if(!good[x^z]||!good[y^z]||!good[x^y^z])continue;
         if(!sub)printf("first %d %d %d %d %d\n",a,b,x,y,z);
         sub++;
       }
     }
   }
   printf("intersection %d cosets %d 2-spaces %d 3-spaces %d\n",d,s,pair/3,sub/28);
   assert(pair%3==0 && sub%28==0);
 }
}
