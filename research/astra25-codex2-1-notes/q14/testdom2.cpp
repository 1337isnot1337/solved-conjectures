#include <stdlib.h>
#include <stdio.h>
#include <stdint.h>
#include <algorithm>
int main(){
 for(int t=0;t<300000;t++){
 uint64_t A[40]={},B[40]={};int dc[40]={},cap[40],dcnt[40]={};
 for(int j=0;j<28;j++){cap[j]=rand()%28;}
 for(int i=0;i<28;i++){
 for(int j=0;j<28;j++){
 int k=__builtin_ctzll(~(A[i]|B[j]));
 if(k<=cap[j]){A[i]|=1ull<<k;B[j]|=1ull<<k;}
 if(i&&__builtin_popcountll(A[i])>dc[j]+1){printf("counter %d %d\n",i,j);for(int l=0;l<=j;l++)printf("%d ",cap[l]);printf("\n");return 0;}
 dc[j]=__builtin_popcountll(A[i]);}
 }
 }
 puts("ok");
}
