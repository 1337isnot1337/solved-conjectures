from pathlib import Path
s=Path('../BT/bow.cpp').read_text()
a=s.index('int tpl[');b=s.index('void gen(',a)
s=s[:a]+'''void triangles(){}
int ok(const C*w,int n){
 int count=0;
 for(int i=0;i<n;i++)for(int j=0;j<i;j++){
  int e[4],k=0;
  for(int v=0;v<n;v++)if(v!=i&&v!=j){
   int a=w[edge(i,v)],b=w[edge(j,v)];
   if(a==b)continue;
   int g=(1<<a)|(1<<b);
   for(int h=0;h<k;h++)if(!(e[h]&g))
     for(int t=0;t<h;t++)if((e[t]|e[h]|g)==63)return -1;
   e[k++]=g;
  }
 }
 for(int k=2;k<n;k++)for(int j=1;j<k;j++)for(int i=0;i<j;i++)
  count+=w[edge(i,j)]==w[edge(j,k)]&&w[edge(i,j)]==w[edge(i,k)];
 return count;
}
'''+s[b:]
s=s.replace('cnt[11]','cnt[21]').replace('cp<=10','cp<=20').replace('c<=10','c<=20')
Path('enum.cpp').write_text(s)
