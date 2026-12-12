from math import sqrt
def grow(P,b,i=1):
 S=sorted([(x/b,y/b) for x,y in P]+([( (x+1)/b,(y+1)/b ) for x,y in P] if i else []))
 R=[]
 for x,y in S:
  if not R or R[-1][1]<x-1e-12:R.append((x,y))
  elif y>R[-1][1]:R[-1]=(R[-1][0],y)
 return R
def test(b,r):
 P=[(0.,1./(b-1))]
 for i in range(r):
  P=grow(P,b,i>0)
  print(i,len(P),round(sum(y-x for x,y in P),6),tuple(round(t,5) for t in max([(y-x,x,y) for x,y in P])),flush=True)
if __name__=="__main__":
 import sys
 for b in map(float,sys.argv[1:]):print(b);test(b,15)
