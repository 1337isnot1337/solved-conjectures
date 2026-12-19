#include "adapt.h"

int main(){
 for(int R:{256,1024,4096}){
  for(double r:{3.925,3.94,3.95,3.96,3.97,3.98,3.99,4.01,4.02,4.03,4.05,4.08,4.1,4.15}){
   for(int q:{0,1,3}){
    if(q==3&&R>=1024)continue;
    if(q&&R>=4096)continue;
    Grid Z(r,R,q,.9);double result=Z.best(44);
    printf("%d %.4f %d %d %.8f\n",R,r,q,Z.N,result);fflush(stdout);
   }
  }
 }
}
