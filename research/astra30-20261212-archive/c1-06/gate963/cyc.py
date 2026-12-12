from itertools import combinations
def ds(B,q):
 t=1
 for x in B:
  a=t<<x; a=(a&((1<<q)-1))|(a>>q)
  if a&t:return False
  t|=a
 return True
def search(q,r,odd=True,pil=True):
 n=2**(r-1); U=tuple(x for x in range(1,(q+1)//2) if not odd or x%2);target=n
 if len(U)<n:return None
 def add(C,ds_sets,pool):
  if len(C)==target:return C
  while len(C)+len(pool)>=target:
   x=pool[0];pool=pool[1:]
   ok=True; w=[]
   for B in ds_sets:
    if ds(B+(x,),q):
     if len(B)+1==r:ok=False;break
     w.append(B+(x,))
   if ok:
    u=add(C+(x,),ds_sets+w,pool)
    if u:return u
  return None
 return add((),[()],U)
if __name__=='__main__':
 for r in [3,4,5,6]:
  for q in range(2**r+1,2**r+14,2):
   print(r,q,search(q,r,False),flush=True)
