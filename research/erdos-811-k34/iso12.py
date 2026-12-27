"""Compare each output table to the eleven-point field construction."""
from itertools import combinations
from pathlib import Path

n=12
vertices=tuple(range(n))
labels=set(vertices)
# 11 represents the point at infinity and the diagonal color.
F=[[11]*n for i in vertices]
for c in range(11):
    for x,y in [(11,c)]+[((c+r)%11,(c+2*r)%11) for r in (1,3,4,5,9)]:
        assert F[x][y]==11 and x!=y
        F[x][y]=F[y][x]=c
assert all(set(s)==labels for s in F)

def match(T):
    # Send the identity row to infinity and the second row to 0.
    # In F the infinity row is the identity too.
    for q in range(1,11):
        p=[11,0,q]
        while len(p)<12:
            p.append(F[0][p[-1]])
        if set(p)==labels and all(p[T[i][j]]==F[p[i]][p[j]] for i in vertices for j in vertices):
            return p
    raise ValueError('not identified')

def count(T):
    assert all(set(s)==labels for s in T)
    assert all(T[i][i]==0 for i in vertices)
    assert all(T[i][j]==T[j][i] for i in vertices for j in vertices)
    return sum(len({T[i][j] for i in A for j in B})==12
               for A in combinations(vertices,3) for B in combinations(vertices,4))

def main():
    lines=(Path(__file__).with_name('factors12.log')).read_text().splitlines()
    starts=[i+1 for i,s in enumerate(lines) if s=='square']
    assert len(starts)==2
    assert [int(s.split()[1]) for s in lines if s.startswith('prefixes ')]==list(range(12))
    for i in starts:
        T=[[int(a,16) for a in s] for s in lines[i:i+12]]
        c=count(T)
        print('image',*match(T),'rainbows',c)
        assert c==0

if __name__=='__main__':
    main()
