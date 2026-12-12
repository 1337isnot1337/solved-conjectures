from itertools import permutations,product
from collections import Counter
def equiv(q,g):
    H=[1]
    while H[-1]*g%q!=1:H.append(H[-1]*g%q)
    J=sorted({min(x*k%q for k in H) for x in range(1,q)})
    for Y in permutations(J):
        for mult in product(H,repeat=len(Y)):
            P=[0]*q
            for x,y,c in zip(J,Y,mult):
                for k in H:P[x*k%q]=y*c*k%q
            yield P

def good(P):
    q=len(P)
    cnt=Counter((i-j)%q for i,x in enumerate(P) for j,y in enumerate(P) if i!=j and not (i-j-x+y)%q)
    return len(cnt)==q-1 and max(cnt.values())<=2
for q,g in [(13,2),(13,4),(13,5),(13,3),(13,12)]:
    ps=[v for v in equiv(q,g) if good(v)]
    print(q,g,len(ps),ps[:3],flush=True)
