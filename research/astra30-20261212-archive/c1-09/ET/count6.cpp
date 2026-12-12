#include<bits/stdc++.h>
using namespace std;
using W=array<unsigned char,10>;
using R=array<int,5>;
W Z[6222];int M[6][6];
vector<R> rows;
void go(int n,int j,R &r) {
 if(j==5){rows.push_back(r);return;}
 int f=63;
 for(int i=0;i<j;i++)f&=M[r[i]][Z[n][j*(j-1)/2+i]];
 while(f){r[j]=__builtin_ctz(f);go(n,j+1,r);f&=f-1;}
}
void init(){
 FILE *in=fopen("O5.dat","rb");
 if(!in||fread(Z,10,6222,in)!=6222)abort();
 for(auto s:{12,13,14,23,25,45,124,125,135,234}){
  int c[3]={s/100,s/10%10,s%10};
  do{M[c[0]][c[1]]|=1<<c[2];}while(next_permutation(c,c+3));
 }
 for(int i=0;i<6;i++)for(int j=0;j<6;j++){M[i][i]=63;M[i][j]|=(1<<i)|(1<<j);}
}
#ifndef NO_COUNT
int main(){
 init();R r;
 vector<int> a;
 for(int i=0;i<6222;i++){rows.clear();go(i,0,r);a.push_back(rows.size());}
 FILE *out=fopen("sizes.dat","wb");fwrite(a.data(),4,a.size(),out);fclose(out);
 sort(a.begin(),a.end());cout<<accumulate(a.begin(),a.end(),0)<<" "<<a[0]<<" "<<a[3111]<<" "<<a.back()<<endl;
}
#endif
