from functools import lru_cache
from itertools import combinations
from random import Random

def bits(v):
 while v:
  b=v&-v; yield b;v^=b

def check(n,E,kind='full',history=False):
 full=(1<<n)-1
 @lru_cache(None)
 def win(taken,pool):
  if any((taken&e)==e for e in E):return False
  if not pool:return True
  if kind=='full' and any(not win(taken,pool^x) for x in bits(pool)):return False
  if pool.bit_count()%2 and kind!='plain':
   if not any(win(taken|x,pool^x) for x in bits(pool)):return False
   if kind=='full':return True
  if pool&(pool-1)==0:return not any(((taken|pool)&e)==e for e in E)
  return all(any(win(taken|x,(pool^x)^y) for y in bits(pool^x)) for x in bits(pool))
 result=win(0,full)
 if history and not result:return sorted((p.bit_count(),p) for p in range(1,full+1) if not win(0,p))[:10]
 return result
if __name__=='__main__':
 from mat import masks
 L=masks('abc ade afg bdf beg cdg cef')
 E=[127^l for l in L]
 for A in [E,E+L[:1],masks('abx aby abz axyz bxyz'.replace('x','c').replace('y','d').replace('z','e'))]:
  print(A,[check(max(A).bit_length(),A,k,True) for k in ('plain','odd','full')],flush=True)
 r=Random(271)
 for n in range(6,11):
  S=[i for i in range(1,2**n) if i.bit_count()>=2]
  for z in range(40):
   r.shuffle(S)
   t=r.choice([3,4,n//2,n//2+1,0])
   if t: S.sort(key=lambda a:abs(a.bit_count()-t))
   E=[]
   for x in S:
    if not any(x&y==y or (x&y).bit_count()==1 for y in E):
     E=[e for e in E if x&e!=x]+[x]
   if not check(n,E):
    print(n,z,E,[check(n,E,k,True) for k in ('plain','odd','full')],flush=True)
    break
  else:print(n,'passed',flush=True)
