# Test whether a 5-point configuration on P^1 is Mobius-equivalent to the regular pentagon.
import itertools, cmath, math
INF=complex('inf')
def cr(a,b,c,d):
    # cross ratio (a,b;c,d) = ((c-a)(d-b))/((c-b)(d-a)), handle infinity
    def f(x,y): return None if (x==INF or y==INF) else (y-x)
    terms=[(a,c),(b,d),(b,c),(a,d)]
    num_inf=[t for t in terms]
    # use limit: replace inf by large number
    big=1e12
    A=[x if x!=INF else big for x in (a,b,c,d)]
    a,b,c,d=A
    return ((c-a)*(d-b))/((c-b)*(d-a))
def invariants(pts):
    # multiset of cross ratios over all ordered 4-tuples, rounded
    s=[]
    for q in itertools.permutations(pts,4):
        v=cr(*q); s.append((round(v.real,6),round(v.imag,6)))
    return sorted(s)
def equivalent(P,Q):
    # Mobius equivalence: exists bijection P->Q preserving all cross ratios. Test via fixing 3 points.
    for perm in itertools.permutations(Q):
        ok=True
        for idx in itertools.combinations(range(5),4):
            for ordd in itertools.permutations(idx):
                a=cr(*[P[i] for i in ordd]); b=cr(*[perm[i] for i in ordd])
                if abs(a-b)>1e-6*max(1,abs(a)): ok=False;break
            if not ok: break
        if ok: return True,perm
    return False,None
pent=[cmath.exp(2j*math.pi*k/5) for k in range(5)]
# decagon quotient by s->-1/s : w = s - 1/s
dec=[cmath.exp(1j*math.pi*k/5) for k in range(10)]
img=sorted(set((round((s-1/s).real,9),round((s-1/s).imag,9)) for s in dec))
img=[complex(a,b) for a,b in img]
print('decagon image',img)
print('equiv to pentagon?',equivalent(img,pent)[0])
# octagon quotient by s->zeta8/s: w = s + z/s, plus infinity
z=cmath.exp(1j*math.pi/4)
octo=[cmath.exp(2j*math.pi*k/8) for k in range(8)]
img2=sorted(set((round((s+z/s).real,9),round((s+z/s).imag,9)) for s in octo))
img2=[complex(a,b) for a,b in img2]+[INF]
print('octagon image',img2)
print('equiv to pentagon?',equivalent(img2,pent)[0])
