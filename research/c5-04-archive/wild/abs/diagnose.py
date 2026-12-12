from dtest import *
n=43;m=630
t=n//3
tab=data(n,m,0)
env=lambda i:max([b/1e8 for _,b in tab[3*i]]) if i>0 else 1
mat,keys,types=tensor(n,4)
mat=mat*np.array([env(l)*env(r-l)*env(j-l)*env(t-j-r+l)for e,j,r,l in keys])
sq=np.array([ty[0]==2 for ty in types])
w=comb(n,2)
def mx(arr):
 h=max(arr[sq]);k=max(arr[~sq]);f=(w-m+((w-m)//2 if h>k else max(0,w-2*m)))/w
 return round(float(h*f+k*(1-f)),6)
for e in [1,0]:
 for i in range(2,4):
  for d in range(2,4 if e else 11):
   print(e,d,i,[mx(mat[:,keys.index((e,d,i,k))])for k in range(1-e,min(i,d)+1)])
