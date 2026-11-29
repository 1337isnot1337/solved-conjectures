// Greedy B_2[2] set: a_1=1, next = least m > last such that every sum a+b (a<=b) has <=2 reps.
// r[s] in {0,1,2} stored as bytes; S bitset of saturated sums (r==2).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
int main(int argc,char**argv){
  long NMAX=atol(argv[1]);           // number of terms
  long SMAX=atol(argv[2]);           // max sum bound (bytes)
  unsigned char *r=calloc(SMAX+2,1);
  long nw=SMAX/64+4; uint64_t *S=calloc(nw,8);
  long *A=malloc(sizeof(long)*(NMAX+1)); long n=0;
  A[n++]=1; r[2]=1;
  long W=1<<16; long nwW=W/64; uint64_t *B=malloc(8*(nwW+2));
  long L=2; // next candidate
  while(n<NMAX){
    // window [L, L+W)
    if(2*(L+W)+2>SMAX){fprintf(stderr,"SMAX too small at n=%ld\n",n);break;}
    memset(B,0,8*(nwW+1));
    for(long i=0;i<n;i++){
      long st=L+A[i]; long q=st>>6; int sh=st&63;
      if(sh==0){ for(long w=0;w<nwW;w++) B[w]|=S[q+w]; }
      else { for(long w=0;w<nwW;w++) B[w]|=(S[q+w]>>sh)|(S[q+w+1]<<(64-sh)); }
    }
    long found=-1;
    for(long w=0;w<nwW && found<0;w++){
      uint64_t free=~B[w];
      while(free){ int b=__builtin_ctzll(free); long m=L+w*64+b;
        if(r[2*m]<2){ found=m; break; }
        free&=free-1; }
    }
    if(found<0){ L+=W; continue; }
    long m=found;
    // add m
    for(long i=0;i<n;i++){ long s=m+A[i]; r[s]++; if(r[s]==2) S[s>>6]|=1ULL<<(s&63); if(r[s]>2){fprintf(stderr,"bug\n");return 1;} }
    { long s=2*m; r[s]++; if(r[s]==2) S[s>>6]|=1ULL<<(s&63); }
    A[n++]=m; L=m+1;
    if((n&(n-1))==0 || n%1000==0) { printf("%ld %ld %.4f\n",n,m,(double)n/sqrt((double)m)); fflush(stdout);}
  }
  return 0;
}
