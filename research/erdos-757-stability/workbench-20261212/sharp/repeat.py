from g42 import *
def repeat(A,B):
    D=degree(A);n=max(D).bit_length()
    z=1<<(n+max(degree(B)).bit_length());x=z*2
    for y,a in permutations(boundary(A),2):
        if D[a]>1 or not incompatible(A,y,a):continue
        for c,d in permutations(boundary(B),2):
            if not incompatible(B,c,d):continue
            H=A+tuple(e<<n for e in B)+(z|x|y,z|a|(c<<n),x|a|(d<<n))
            if allowed(H):yield H
if __name__=='__main__':
 C=Counter()
 for A,B in product((*TENS,SINGLE), repeat=2):
  for H in repeat(A,B):
    t,T=covers(H)
    crit=all(covers(H[:i]+H[i+1:])[0]==t-1 for i in range(len(H)))
    C[len(degree(H)),info(H),crit]+=1
    covers.cache_clear()
 print(C)
