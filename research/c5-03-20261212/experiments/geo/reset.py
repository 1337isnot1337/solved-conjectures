from cover import grow
import sys
def reset(a,w=None,limit=28):
 if w is None:w=(2-a)/(a*(a-1))
 P=[(0.,w-1e-8)]
 for i in range(limit):
  if max(y-x for x,y in P)>1+1e-8:return i
  if len(P)>10000:return -i
  P=grow(P,a)
 return 0
if __name__=="__main__":
 for s in sys.argv[1:]:
  a=float(s);print(s,round((2-a)/(a*(a-1)),4),reset(a))
