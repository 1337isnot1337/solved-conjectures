from base import *
def tc(n,edge):
 d=Counter()
 c=Counter()
 for i,j,k in product(range(n),repeat=3):
  t=(edge(i,j),edge(i,k),edge(j,k))
  d[rooted(t,3)]+=1;c[tuple(sorted(t))]+=1
 print([d[t] for t in pats(3)])
 print({''.join(map(str,x)):c[x] for x in sorted(c) if len(set(x))<3})
def wd(x,y): return (-(x//2+y//2))%3+3*(x%2^y%2^(x//2==y//2))
tc(6,wd)
def w12(x,y):
 s,i,b=x//6,(x%6)//2,x%2
 t,j,c=y//6,(y%6)//2,y%2
 return ([0,3,5,1,4,2].index((4 if i==j else 2 if b==c else 0) if s==t else (3 if i==j else 1 if b==c else 5)))
tc(12,w12)
exec(open('../work/research/erdos-pyber-tuza-rainbow-six-cycle/parity_triangle_hole_example.py').read().replace('A=','A=').replace('from itertools import product, combinations','from itertools import product, combinations'))
tc(12,lambda x,y:[3,4,2,5,0,1][hue(x,y)])
