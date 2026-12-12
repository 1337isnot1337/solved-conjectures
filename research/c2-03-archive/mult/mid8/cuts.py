from blocks import test
from sys import argv
import z3 as z

def solve(d):
 H=400+d
 x,y,z0,w=v=[z.Real(c) for c in 'xyzw']
 s=z.Optimize()
 s.set(priority="lex")
 s.add(*(a>=0 for a in v))
 s.add(x<=d,w<=d,x+y<=d+100,z0+w<=d+100,x+y+z0<=d+160,y+z0+w<=d+160,sum(v)<=d+200)
 s.add(z.Or(*(a==0 for a in v)))
 s.add(sum(v)<=3*d+100,sum(v)>=d+100)
 s.maximize(sum(v))
 for step in range(80):
    assert s.check()==z.sat
    m=s.model()
    val=[m.eval(a).as_fraction() for a in v]
    r=test(H,[0,0]+val+[0,0])
    if not r:print('solution',d,*val,sum(val),step,flush=True);return
    F=[H-q for _,p,_ in r for q in p if q!=-1]
    aux=[]
    I=[(i,j) for i in range(4) for j in range(i+1,5)]
    desc=[]
    for q in F:
        a=z.Real('a%s_%s'%(step,len(aux)))
        J=[(i,j) for i,j in I if sum(val[i:j])>=q]
        J=[(i,j) for i,j in J if not any(i<=u and h<=j and h-u<j-i for u,h in J)]
        desc.append('/'.join('xyzw'[i:j] for i,j in J))
        s.add(z.Or(*(a>=sum(v[i:j]) for i,j in J)))
        aux.append(a)
    s.add(z.Or(sum(aux)<=len(F)*H-1200,*(a==0 for a in aux)))
    print(d,step,*val,'cut','+'.join(desc),'<=',len(F)*H-1200,flush=True)
 raise ValueError(d)
for d in map(int,argv[1:]):solve(d)
