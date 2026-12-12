from p3 import *
def trim(n,E,ignore):
 V=sorted(set(range(n))-set(ignore))
 return len(V),[(V.index(i),V.index(j)) for i,j in E if i in V and j in V]
def hard(n,E):
 R=chain(n,E)
 if any(j not in R[2][i]|R[3][i]|R[4][i] for i,j in combinations(range(n),2)):return
 f=list(forms(n,E));p=covers(E,n)
 t=None
 for a in f:
  try:r=gen(n,E,a,p)
  except AssertionError:continue
  if not r:return
  if r=='required':continue
  if t==None:t=set(r)
  else:t&=set(r)
 return 1,len(f),t
if __name__=='__main__':
 n=14;E=Xcase()[:-3]
 print(E)
 for k in [6,5,4,3,2,1]:
  count=0
  for A in combinations(range(n),k):
   m,F=trim(n,E,A)
   if len(F)<m+1 or min(map(len,chain(m,F)[1]))<2:continue
   a=hard(m,F)
   if a:print('found',A,a,F,flush=True);count+=1
  print(k,count,flush=True)
  if count:break

