// Longest runs of distinct Euler-phi values phi(n+1..n+K), n<=N, plus collision statistics by shift.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <string.h>
typedef uint32_t u32;
static u32 *lp, *phi, *last;
static u32 *primes; static size_t np=0;
static u32 Pmax(u32 m){ u32 p=1; while(m>1){ u32 q=lp[m]; if(q>p)p=q; m/=q;} return p; }
static u32 rad(u32 m){ u32 r=1, prev=0; while(m>1){ u32 q=lp[m]; if(q!=prev){r*=q;prev=q;} m/=q;} return r; }
int main(int argc,char**argv){
  u32 N = (u32)atoll(argv[1]); int H = argc>2?atoi(argv[2]):64;
  lp = calloc((size_t)N+H+2,4); phi = calloc((size_t)N+H+2,4); last = calloc((size_t)N+H+2,4);
  primes = malloc(sizeof(u32)*(size_t)(N/8+1000));
  if(!lp||!phi||!last||!primes){fprintf(stderr,"oom\n");return 1;}
  u32 M=N+H+1; phi[1]=1;
  for(u32 i=2;i<=M;i++){
    if(!lp[i]){lp[i]=i;phi[i]=i-1;primes[np++]=i;}
    for(size_t j=0;j<np;j++){ u32 p=primes[j]; uint64_t ip=(uint64_t)i*p; if(p>lp[i]||ip>M)break; lp[ip]=p; phi[ip]= (p==lp[i])? phi[i]*p : phi[i]*(p-1); }
  }
  // collision stats by shift h (pairs m, m+h <= N with equal phi), structured if rad(m/P(m))==rad((m+h)/P(m+h)) and P(m)^2 !| m etc
  static uint64_t cnt[1025], str[1025], fam24=0;
  for(u32 m=1;m+H<=N;m++){ u32 v=phi[m];
    for(int h=1;h<=H;h++) if(phi[m+h]==v){ cnt[h]++;
        u32 p=Pmax(m), q=Pmax(m+h); u32 a=m/p, b=(m+h)/q;
        if(a%p && b%q && rad(a)==rad(b)) str[h]++;
        if(h==2 && a==2 && b==4) fam24++;
    } }
  // runs: start = max over prev occurrence +1
  u32 start=1; u32 best=0; u32 bestpos=0; double nextck=1e4;
  printf("# N  maxrun  end_of_run  (logN)^2  (logN)^3  maxrun/(logN)^3\n");
  for(u32 j=1;j<=N;j++){ u32 v=phi[j]; if(last[v] && last[v]+1>start) start=last[v]+1; last[v]=j;
     u32 run=j-start+1; if(run>best){best=run;bestpos=j;}
     if(j>=nextck || j==N){ double L=log((double)j); printf("%u %u %u %.0f %.0f %.3f\n",j,best,bestpos,L*L,L*L*L,best/(L*L*L)); nextck*=2; }
  }
  uint64_t tot=0,tots=0; for(int h=1;h<=H;h++){tot+=cnt[h];tots+=str[h];}
  printf("# collisions with shift<=%d: %llu, structured(rad a==rad b): %llu, (2,4)-family: %llu\n",H,(unsigned long long)tot,(unsigned long long)tots,(unsigned long long)fam24);
  printf("# per-shift counts h:cnt/structured\n");
  for(int h=1;h<=H;h++) if(cnt[h]) printf("%d:%llu/%llu ",h,(unsigned long long)cnt[h],(unsigned long long)str[h]);
  printf("\n");
  return 0;
}
