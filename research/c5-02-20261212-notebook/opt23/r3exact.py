from fractions import Fraction as F
from itertools import combinations,product
from math import prod
def q(x):return F(x,10000)
def test(label,a,b=F(0)):
 assert a>b,(label,a,b)
 print(label,a-b)
# All constants. q(a) denotes a/10000 in the integrals below.
D=q(975);B=q(400)
test('support',F(1,2),q(7070)**2)
test('F cap',q(224),q(1600)*(q(8400)-q(7070)))
test('A',q(128)+q(175)*q(7070),q(251))
test('r deficit',q(1),q(392)**2/32)
test('cap H',q(410),B+(3*B-D)**2/(12*D))
test('T> 20',q(250),(D/q(2000)+q(2000)/4)*q(410))
test('T> 168',q(250),(D/q(1680)+q(1680)/4)*B)
test('slope',q(21000),4*(1-q(800)/q(1680)))
test('H',q(250),(D/q(1600)+q(1600)/4)*q(330)*(1+q(21000)*q(70)/D))
test('class',q(250)-q(880)*B,q(1700)*(D+q(280)))
test('w factor',q(1800)*q(1600)**2*D/(3*q(1680)*(D+q(280))),q(70))
test('final',q(128)+q(70)*q(8320)+q(105)*q(7070),(D/q(1600)+q(1600)/4)*B)
# Domination witness in Grötzsch graph
V=set(range(11))
E={tuple(sorted(e)) for i in range(5) for e in [(i,(i+1)%5),(i,(i+1)%5+5),(i,(i+4)%5+5),(10,i+5)]}
ng=lambda i: {a+b-i for a,b in E if i in (a,b)}
assert len(E)==20 and all(not(ng(a)&ng(b)) for a,b in E)
assert not any(all(c[i]!=c[j] for i,j in E) for c in product(range(3),repeat=11))
print('Grötzsch graph triples',[c for c in combinations(range(11),3) if set(c).union(*map(ng,c))==V])
# Exhaust all four-types exterior assignments on the universal template
for i in range(3):
 j,k=(i+1)%3,(i+2)%3
 side=[int(l==i) for l in range(3)]
 X=[1-s for s in side]
 Y=X[:]
 root=1
 assert {l for l in range(3) if X[l]==root}=={j,k}  # choose root on minority side instead
 root=0
 assert [l for l in range(3) if X[l]==root]==[i]
 assert {(r,s)for r,s in product(range(3),repeat=2)if r!=s and X[r]==Y[s]}=={(j,k),(k,j)}
print('all class cuts correct')
