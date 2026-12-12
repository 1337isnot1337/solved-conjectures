from b9 import *
def Yvalid(Y):
 return all((Y[i-1],Y[j-1],Y[i+j-1])in OK for i in range(1,len(Y)) for j in range(1,len(Y)-i+1))
def words(Y,U=()):
 if len(U)>len(Y):yield U;return
 for c in range(6):
  if all((c,d,a)in OK for a,d in zip(Y,reversed(U))):yield from words(Y,U+(c,))
def stats(n):
 d=0;t=0
 for Y in product(range(6),repeat=n):
  if red(Y)!=Y or not Yvalid(Y):continue
  w=sum(1 for U in words(Y)if U<=U[::-1])
  t+=1;d+=w
 print(n,t,d,flush=True)
if __name__=='__main__':
 for n in [3,4]:stats(n)
