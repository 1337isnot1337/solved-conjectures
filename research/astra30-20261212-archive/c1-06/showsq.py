from sqsat import *
edges=path(0,1,2,3,0)+path(0,4,5,6,7,2)+path(1,8,9,10,11,3)
T=list(product(range(4,8),range(8,12)))
def show(s,H,T=T):
 print('n',len(H),s.check(),end=' ')
 if s.check()!=sat:print();return
 m=s.model()
 print('forced',[(i,j) for i,j in T if s.check(Not(H[i][j]))==unsat], 'free',[(i,j) for i,j in T if s.check(H[i][j])==sat and s.check(Not(H[i][j]))==sat],flush=True)
if __name__=='__main__':
 s,H=base(12,edges)
 s.add(H[5][9])
 show(s,H)
 E=edges+path(5,12,9)
 s,H=base(13,E);show(s,H)
 n=0
 while s.check()==sat:
    m=s.model()
    a=[(i,j) for i,j in T if is_true(m.eval(H[i][j]))]
    n+=1
    if n<=10:print(a)
    s.add(Or(*(Not(H[i][j]) for i,j in a)))
 print('models',n)
 for t in T:
    s,H=base(13,E)
    s.add(H[t[0]][t[1]])
    augment(s,H,E,[t])
    if s.check()==sat:print('valid',t)
