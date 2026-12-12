s=open('packets.cpp').read().split('int main(){')[0]
s=s.replace(' double r,h,e,dx,dy,c;',' vector<double> pos;\n double r,h,e,dx,dy,c;')
i=s.index(':r(r),h(');j=s.index('  dx=',i)
s=s[:i]+''':r(r),e(e),R(R),q(q){
  for(int i=-R-2;i<=R+2;i++){
    pos.push_back(i+.5);
    for(int j=-q-1;j<=q;j++){
     double z=(1+r)*.5;
     pos.push_back(z+j*r+i);pos.push_back(z+j+i*r);
    }
  }
  sort(pos.begin(),pos.end());
  auto f0=lower_bound(pos.begin(),pos.end(),-R);
  auto f1=upper_bound(pos.begin(),pos.end(),R);
  vector<double> pp;
  for(auto i=f0;i!=f1;i++)if(pp.empty()||*i-pp.back()>1e-8)pp.push_back(*i);
  pos.swap(pp);
  N=pos.size();W=2;
  for(int i=0,j=0;i<N;i++){
   while(pos[i]-pos[j]>r+1.0000001)++j;
   W=max(W,i-j+1);
  }
  W+=2; q=0;this->q=0;
  p.resize(N);x.resize(N);y.resize(N);l.resize(N);diag.resize(N);mat.resize(N*(W+1));
''' +s[j:]
s=s.replace('double d=(i-j)*h;','double d=pos[i]-pos[j];')
s=s.replace('int k=int(floor((t-(r+1)*.5+R)*q));','int k=lower_bound(pos.begin(),pos.end(),t-(r+1)*.5-1e-9)-pos.begin();')
s=s.replace('int i=k+j;double d=abs((i+.5)*h-R-t);','int i=k+j;double d=i<0||i>=N?0:abs(pos[i]-t);')
s=s.replace('1.+abs((i+.5)*h-R)','1.+abs(pos[i])')
open('adapt.h','w').write(s)
open('adapt.cpp','w').write('#include "adapt.h"\n'+'''
int main(){
 for(int R:{256,1024,4096}){
  for(double r:{3.925,3.94,3.95,3.96,3.97,3.98,3.99,4.01,4.02,4.03,4.05,4.08,4.1,4.15}){
   for(int q:{0,1,3}){
    if(q==3&&R>=1024)continue;
    if(q&&R>=4096)continue;
    Grid Z(r,R,q,.9);double result=Z.best(44);
    printf("%d %.4f %d %d %.8f\\n",R,r,q,Z.N,result);fflush(stdout);
   }
  }
 }
}
''')
