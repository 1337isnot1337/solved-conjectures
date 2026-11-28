# Independent (non-Lean) sanity check of Kitamura's K7-free counterexample family
# (data copied from KitaKen1/erdos-612-lean, lean/K7Counterexample/Data.lean, commit ea64793e).
# Layers: E, then p copies of the 71-layer block A0..A35,A34..A0, then E (E = A0).
# Each layer = complete multipartite graph with the listed part sizes ([1] = single vertex).
# Consecutive layers fully joined, except: if partcounts sum to 7, the LAST parts of the
# two layers are non-adjacent.  Check: K7-free, min degree >= 800, order, diameter, excess.
from fractions import Fraction as F
half = [[160,160,160],[1],[152,152,16],[168,168,168,128],[8,8],[80,80],[176,176,176,176],
 [56,56],[24,16],[168,168,168,168],[128,128],[1],[160,160,160,64],[160,160,96],[1],
 [160,160,64],[160,160,160,96],[1],[112,112],[176,176,176,160],[32,32],[48,32],
 [176,176,176,176],[96,96],[1],[160,160,160,128],[160,160,32],[1],[160,160,128],
 [160,160,160,32],[1],[160,128],[160,160,160,160,32],[1],[64,64],[192,192,192,160]]
assert len(half)==36
block=[half[i] if i<=35 else half[70-i] for i in range(71)]
def layers(p): return [half[0]] + block*p + [half[0]]
def cross(A,B,a,b):  # is part a of layer A adjacent to part b of layer B
    return not (len(A)+len(B)==7 and a==len(A)-1 and b==len(B)-1)
def check(p):
    L=layers(p); n=sum(map(sum,L)); mind=10**9; maxclique=0
    for i,A in enumerate(L):
        for a in range(len(A)):
            deg=sum(A)-A[a]
            for j in (i-1,i+1):
                if 0<=j<len(L):
                    B=L[j]; deg+=sum(B[b] for b in range(len(B)) if cross(A,B,a,b))
            mind=min(mind,deg)
        # largest clique inside layers i,i+1: one vertex per part, minus 1 if forbidden pair forced
        maxclique=max(maxclique,len(A))
        if i+1<len(L):
            B=L[i+1]; s=len(A)+len(B)
            maxclique=max(maxclique, s-1 if s==7 else s)
    D=len(L)-1  # layers are BFS-distance classes from the first layer; diam >= #layers-1
    return n,mind,maxclique,D
for p in (1,2,5,50):
    n,mind,w,D=check(p)
    exc=D-F(8,3)*F(n,mind)
    print(f"p={p}: n={n} (formula {21296*p+960}), mindeg={mind}, max clique={w}, D>={D} (formula {71*p+1}), D-(8/3)n/d={float(exc):.4f} (p/75-11/5={p/75-11/5:.4f})")
print("block order", sum(map(sum,block)), " 8|800:", 800%8==0)
