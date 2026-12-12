from flags import *
codes=('00','01','02','10','12','21')
def trans(t,c):
 p=[-1]*3
 for k in range(2):p[(t+k+1)%3]=(int(c[k])+t)%3
 return tuple(p)
def mv(t,c):
 p=trans(t,c)
 return [(int(p[(t+1)%3]==(t+1)%3)-int(p[(t+2)%3]==(t+2)%3) if i==t else (1 if (t-i)%3==1 else -1)*int(p[i]==t)) for i in range(3)]
def minus(t,c,u):
 m=mv(t,c)
 return m[(u+2)%3]-m[(u+1)%3]
def table(t,c,u,d):
 T=(0,1,2,t,u)
 a,b=trans(t,c),trans(u,d)
 out={}
 for k in ([-1] if t==u else range(3)):
  E=mk(T,buildrow(T,[a,b])|{(3,4):k})|{(3,4,5)}
  if not good(8,E):continue
  wit=max((h for h in range(8) if good(8,E|{(i+3,6,7)for i in range(3) if h>>i&1})),key=int.bit_count)
  out[k]=(wit.bit_count()-(u!=t)-minus(t,c,u)-minus(u,d,t),wit)
 return out
if __name__=='__main__':
 for t in (0,1):
  print('t=',t)
  for c in codes:
   z=[table(0,c,t,d) for d in codes]
   print(c,mv(0,c),*((max((x[0] for x in f.values()),default='X')) for f in z), '  ', *(''.join(str(x[0]) for x in f.values()) for f in z))
