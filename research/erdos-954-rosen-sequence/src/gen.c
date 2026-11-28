// Rosen greedy sequence (Erdos #954): exact segmented generator.
// a_0=0,a_1=1; D(x)=R(x)-x; insert y iff D(y-1)+h(y)-1 < 0 (h = positive-pair sums at y).
// Usage: gen X outprefix [W]
// Writes outprefix.terms (uint64 positive terms) and outprefix.gaps (per gap: start,len,maxD,argmaxoffset as uint64x4)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef uint64_t u64; typedef int64_t i64;
int main(int argc,char**argv){
  if(argc<3){fprintf(stderr,"usage\n");return 1;}
  u64 X=strtoull(argv[1],0,10); const char*pre=argv[2];
  u64 W=(argc>3)?strtoull(argv[3],0,10):(1ULL<<22);
  size_t cap=1<<20; u64*a=malloc(cap*8); uint32_t*ptr=malloc(cap*4);
  a[0]=0;a[1]=1; size_t K=1; ptr[1]=1; // ptr[j]: smallest i>=1 with a_i+a_j >= L (block start)
  uint16_t*h=calloc(W,2);
  char fn[512]; sprintf(fn,"%s.gaps",pre); FILE*fg=fopen(fn,"wb");
  // state after x=1: R(1)= pair(0,1)=1 -> D(1)=0. Start scanning at y=2.
  i64 D=0; u64 L=2; size_t jlo=1;
  u64 gapstart=1; i64 gmax=0; u64 gargmax=1;
  i64 runmax=0; u64 runarg=0; u64 nextdec=10; int maxr=0;
  while(L<=X){
    u64 Wb=W; if(Wb>L) Wb=L; if(L+Wb-1>X) Wb=X-L+1;
    u64 R_=L+Wb; // block [L,R_)
    memset(h,0,Wb*2);
    while(jlo<=K && 2*a[jlo]<L) jlo++;
    for(size_t j=jlo;j<=K;j++){
      size_t i=ptr[j]; u64 aj=a[j];
      while(i<=j){ u64 s=a[i]+aj; if(s>=R_) break; h[s-L]++; i++; }
      ptr[j]=i;
    }
    for(u64 y=L;y<R_;y++){
      int hv=h[y-L]; if(hv>maxr) maxr=hv;
      D+=hv-1;
      if(D<0){ // insert y
        D=0;
        // record gap ending: previous term gapstart, len y-gapstart
        u64 rec[4]={gapstart,y-gapstart,(u64)gmax,gargmax-gapstart}; fwrite(rec,8,4,fg);
        gapstart=y; gmax=0; gargmax=y;
        if(K+2>=cap){cap*=2;a=realloc(a,cap*8);ptr=realloc(ptr,cap*4);}
        K++; a[K]=y;
        size_t i=1; while(i<=K){ u64 s=y+a[i]; if(s>=R_) break; h[s-L]++; i++; }
        ptr[K]=i;
      } else if(D>gmax){gmax=D;gargmax=y;}
      if(D>runmax){runmax=D;runarg=y;}
      if(y==nextdec){ printf("x=%llu A=%zu last=%llu D=%lld maxD=%lld at %llu maxr=%d\n",(unsigned long long)y,K,(unsigned long long)a[K],(long long)D,(long long)runmax,(unsigned long long)runarg,maxr); fflush(stdout); nextdec*=10; }
    }
    L=R_;
  }
  fclose(fg);
  sprintf(fn,"%s.terms",pre); FILE*ft=fopen(fn,"wb"); fwrite(a+1,8,K,ft); fclose(ft);
  printf("done X=%llu K=%zu last=%llu D(X)=%lld maxD=%lld at %llu maxr=%d open_gap_start=%llu open_gap_max=%lld\n",(unsigned long long)X,K,(unsigned long long)a[K],(long long)D,(long long)runmax,(unsigned long long)runarg,maxr,(unsigned long long)gapstart,(long long)gmax);
  return 0;
}
