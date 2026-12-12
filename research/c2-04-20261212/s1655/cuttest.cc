#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <numeric>
using namespace std;

int n, mate[20], mask[20];
long count_all[10];
int minimum[10][9], witness[10][9][20];

int best(int cut) {
    int f=n/2, odd=cut%2, strips=1+(cut>0);
    int m=f-odd, required=m-(4*m+3*strips)/21;
    int ans=0;
    for (int s=0; s<(1<<(f-1)); ++s) {
        int dp[20]={};
        for (int i=0; i<n; ++i) {
            int z=dp[i];
            if (i && i!=cut && ((s>>mask[i]^s>>mask[i-1])&1))
                z=max(z,dp[i-1]+1);
            int a=mate[i];
            if (a<i && i-a<=3 && (a>=cut || i<cut))
                z=max(z,dp[a]+2);
            dp[i+1]=z;
        }
        ans=max(ans,dp[n]);
        if (ans>=minimum[f][cut]) break;
    }
    if(ans<minimum[f][cut]){
        minimum[f][cut]=ans;
        copy(mate,mate+n,witness[f][cut]);
    }
    if (ans<required) {
        printf("counterexample f=%d cut=%d best=%d need=%d ",f,cut,ans,required);
        for (int i=0;i<n;++i) printf("%d ", mate[i]);
        puts(""); fflush(stdout); assert(false);
    }
    return ans;
}
void gen(int k) {
    if (2*k==n) {
        ++count_all[k];
        for (int c=0;c<=k;++c)best(c);
        return;
    }
    int i=0;
    while (mate[i]>=0) ++i;
    for (int j=i+1;j<n;++j) if(mate[j]<0){
        mask[i]=mask[j]=k;mate[i]=j;mate[j]=i;gen(k+1);
        mate[i]=mate[j]=-1;
    }
}
int main(){
    for(n=2;n<=14;n+=2){
        int f=n/2;
        fill(mate,mate+n,-1);
        fill(minimum[f],minimum[f]+9,n);
        gen(0);
        printf("f=%d pairings=%ld minima",f,count_all[f]);
        for (int c=0;c<=f;++c) printf(" %d",minimum[f][c]);
        puts(""); fflush(stdout);
    }
}
