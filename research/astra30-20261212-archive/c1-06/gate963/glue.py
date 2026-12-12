from functools import lru_cache
from itertools import combinations
def score(S):
 m=len(S);w=sum(S[m-m//2:])-sum(S[:m//2]);return S[m//2]-w,S[(m-1)//2]+w,w
@lru_cache(maxsize=250000)
def ext(S):
 if len(S)<=3:return True
 if S[-1]>score(S[:-1])[1] and ext(S[:-1]):return True
 if S[0]<score(S[1:])[0] and ext(S[1:]):return True
 return False
def has(S,r):
 return next((T for T in combinations(S,r) if ext(T)),None)
def both(A,B):
 return ext(A) and ext(B) and not has(A+B[1:],len(A)+1)
def brute():
 for r in range(3,10):
    cnt=0;ok=True
    for M in range(2*r-2,70):
       for T in combinations(range(1,M),2*r-3):
        X=(0,)+T+(M,)
        if both(X[:r],X[r-1:]):
            print('FAIL',r,X,flush=True);ok=False; break
        cnt+=1
        if cnt>5000:break
       if not ok or cnt>5000:break
    if ok: print(r,'none',M,flush=True)
if __name__=='__main__':brute()
