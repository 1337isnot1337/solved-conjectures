from math import gcd
from fractions import Fraction
from collections import Counter
period=1800
radius=240
n=6
V=(2,3,4,5,6,8)
idx=range(n)
step=[period//V[i] for i in idx]
r=[radius//V[i] for i in idx]

def close(d):
    for k in idx:
        row=d[k]
        for i in idx:
            a=d[i][k]
            for j in idx:
                b=row[j]
                v=a+b+(a&b&1)
                if v<d[i][j]:
                    d[i][j]=v
        if any(d[i][i]<0 for i in idx):
            return False
    return True

def clauses():
    for i in idx:
        for k in range(V[i]):
            c=k*step[i]+r[i]
            group=[]
            for j in idx:
                if i==j:
                    continue
                for l in range(-1,V[j]+1):
                    z=c-l*step[j]
                    group.append((i,j,2*(z+r[j]),2*(r[j]-z)-1))
            yield group

count=0
leaves=0
sol=set()
def solve(d,groups):
    global count,leaves
    count+=1
    if not close(d):
        return
    reduced=[]
    for group in groups:
        options=[]
        for i,j,a,b in group:
            if d[i][j]<=a and d[j][i]<=b:
                break
            if d[i][j]+b+(d[i][j]&b&1)>=0 and d[j][i]+a+(d[j][i]&a&1)>=0:
                options.append((i,j,a,b))
        else:
            if not options:
                return
            reduced.append(options)
    if not reduced:
        leaves+=1
        sol.add(tuple(map(tuple,d)))
        return
    reduced.sort(key=len)
    for i,j,a,b in reduced[0]:
        e=[row.copy() for row in d]
        e[i][j]=min(a,e[i][j])
        e[j][i]=min(b,e[j][i])
        solve(e,reduced[1:])

d=[[2*step[j] if j!=0 and i!=j else 0 for j in idx] for i in idx]
solve(d,list(clauses()))
print('calls',count,'leaves',leaves,len(sol))
def dim(d):
    return sum(not any(d[i][j]+d[j][i]==0 for j in range(i))for i in idx)-1
print(Counter(map(dim,sol)))
for d in sorted(sol)[:3]:
    print(dim(d),[(-d[j][0],d[0][j])for j in idx])
    if dim(d):print(*d,sep='\n')
open('phasedata','w').write(repr(sorted(sol)))
