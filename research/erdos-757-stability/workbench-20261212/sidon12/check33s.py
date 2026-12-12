from check_twenty_four import *
def critical(H):
 t,T=covers(H)
 for e in H:
    R=tuple(f for f in H if f!=e)
    if covers(R)[0]>=t:return False
 return True
def slack(H):
 return 8*len(degree(H))+7*len(H)+4-33*covers(H)[0]
def co(H):
 H=set(H)
 while H:
  C={H.pop()}
  while True:
   D=sum(degree(C))
   A={f for f in H if f&D}
   if not A:break
   C.update(A); H-=A
  yield tuple(sorted(C))
if __name__=='__main__':
 for fam in (first_case,second_case):
  C=Counter()
  for J in fam():
    d=degree(J)
    C[len(d),len(J),slack(J),critical(J),sum(a==1 for a in d.values()),len(covers(J)[1])]+=1
    covers.cache_clear()
  print(fam.__name__,C)

