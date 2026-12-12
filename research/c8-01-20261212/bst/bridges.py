from math import prod,comb,exp,log
def tail(a,n,l=3,b=1,pr=True):
 e=[(a**j+(1-a)**j)*(b**j+(1-b)**j) for j in range(221)]
 t=prod(1/(1-x) for x in e[l:])
 s=prod(1/(1-(-1)**(j-1)*e[j]) for j in range(l,len(e)))
 g=[1.]+[0.]*n;h=g[:]
 for j in range(l,n+1):
  for i in range(j,n+1):
   g[i]+=g[i-j]*e[j]
   h[i]+=h[i-j]*e[j]*(-1)**(j-1)
 return (t-s-sum(g)+sum(h))/(2*(2*a-1))
def loss(a,n,T=(180.6,10.6,1.6),s=0.6):
 b=1-a
 # h and e after transposition
 return sum(v*comb(n,j)*(a**(n-j)*b**j*a/(2*a-1)+b**(n-j)+a*b**(n-j-1)) for j,v in enumerate(T))
if __name__=='__main__':
 for a in [.51,.53,.55,.57,.58,.59,.6,.61,.62,.63,.64,.65,.66,.67,.68,.69,.7,.71,.72,.73,.74,.75,.76,.77,.78,.79,.8,.82,.85,.9]:
  print(a,*(round(tail(a,n),5) for n in [22,24,26,28,32,34,40]),'loss',round(loss(a,22),5), round(loss(a,24,[278,15,2]),5))
