#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <assert.h>
#include <algorithm>
using namespace std;
using word=uint64_t;
int main(int argc,char**argv){
 int K=atoi(argv[1]),U=atoi(argv[2]),N=U+2*K+7,H=(N+4)/2,W=(2*N+K+127)/64;
 word *previous=new word[(size_t)H*H*W](), *above=new word[(size_t)H*W](), *leftside=new word[W];
 int *G=new int[(size_t)H*H]();
 for(int k=0;k<=K;k++){
  fill_n(above,(size_t)H*W,0);
  for(int x=0;x<H;x++){int i=2*x+1;fill_n(leftside,W,0);
   for(int y=0;y<H;y++){int j=2*y+2;
    size_t cell=(size_t)x*H+y;auto a=above+(size_t)y*W,b=previous+cell*W,c=leftside;
    int h=min(i,j),r;
    if(i>j+2*k+3) r=G[cell-H];
    else if(j>i+2*k+3)r=G[cell-1];
    else if(k>h)r=G[cell];
    else{
      int w=0;word f=0;
      do{
       assert(w<W);
       word blocked=a[w]|b[w]|c[w]|(w==(h>>6)?(word(1)<<(h&63)):0)|(w==0?(i==1?2:4):0);
       f=~blocked;w++;
      }while(!f);
      r=(w-1)*64+__builtin_ctzll(f);
    }
    G[cell]=r;
    int w=r>>6;word bit=word(1)<<(r&63);a[w]|=bit;b[w]|=bit;c[w]|=bit;
   }
  }
  for(int i=1;i<=U;i++){
    int j=i+2*min(k,i)+3;
    printf("%d%c",i%2?G[(i-1)/2*H+(j-2)/2]:G[(j-1)/2*H+(i-2)/2],i==U?'\n':' ');
  }
 }
}
