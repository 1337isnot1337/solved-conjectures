exec(open('roundpack.py').read().split('def check():')[0])
H=np.array(list(map(float,a[code+3+q][1:-1].split())))
T0,T1=[np.array(list(map(float,col.strip(' []').split()))) for col in a[code+4+q].split('] [')]
l=T0[:,None]+T1[:,None]*np.arange(1,q+1)
for i in range(q):
 for j in range(i,q):
  a=i+1;b=j+1;d=max(1,a+b-q)
  if a==b==d:continue
  g=gain(a,b,d)
  z=2**.5*sqrt(l[i,j]*l[j,i]); margin=g*2**.5+z-4/7
  p=.698223304703363
  need=(p*(1-g)-3/7)/z
  w=2*p-1
  print(a,b,'g',round(g,3),'z',round(z,3),'margin',round(margin,4),'thr',round((3/7)/(1-g),3),'mild',round(need/w,3),'C',round((1-gain(a,b,min(a,b)-(a==b)))/sqrt(H[i]*H[j]),3))
