from delta8 import *
import z3 as z
for parity in (False,):
 a,b,c,d=z.Ints('a b c d') if parity else z.Reals('a b c d')
 s=z.Solver()
 y=[sum(u*v for u,v in zip(r,(a,b,c,d)))for r in D]
 s.add(a>0,b>a,c>b,d>c)
 if parity:
    for i in (a,b,c,d):s.add(i%2==1)
 s.add(z.Distinct(*[z.If(e<0,-e,e) for e in y]))
 for i in range(3):s.add(y[i+4]>-a,y[i+4]<a,y[i+4]!=0)
 s.add(y[7]>a,y[7]<b)
 HH={}
 for T,H in support():
    L=[]
    for v in sorted(H):
       e=sum(i*j for i,j in zip(v,(a,b,c,d)))==0
       if s.check(e)==z.sat:L.append((v,e))
    key=''.join('abcdUVWX'[i]for i in T);HH[key]=L
    print(parity,key,len(L),*[x for x,e in L][:6])
 for key,L in HH.items():s.assert_and_track(z.Or(*[e for x,e in L]),key)
 print(s.check(),s.unsat_core()if s.check()==z.unsat else s.model(),flush=True)
