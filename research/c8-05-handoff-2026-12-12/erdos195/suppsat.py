from pysat.solvers import Solver
def go(m,K,sign=False,dd=True,sym=False,step=1):
 B=m*K
 x=lambda j:B+j+1
 p=lambda a,b: (lambda q: (2*B+2+q+a%q)*(1-2*int(bool(b&q))))((b-a)&(a-b))
 with Solver(name="cadical195") as s:
  for j in range(-m if sym else 0,m):s.add_clause([x(j)])
  if not sign:
   for j in range(-B,0):s.add_clause([-x(j)])
  for a in range(-B if sign else 0,B):
   for b in range(max(1+2*a,(a+1)//2),B):
    if 3*b-2*a>=B:break
    if 3*a-2*b< -B:continue
    s.add_clause([-x(a),-x(b),p(a,b),x(2*b-a),x(2*a-b)]+([x(3*b-2*a),x(3*a-2*b)] if dd else []))
  for q in ([2**k for k in range(1,K.bit_length())] if step==1 else range(2,K+1)):
   for r in range(q):
    s.add_clause([-x(r+q*j) for j in range(-m if sym else 0,m)])
    if sign and not sym:s.add_clause([-x(r+q*j) for j in range(-m,0)])
  s.conf_budget(50000)
  work=s.solve_limited()
  print('signed',sign,'allow d',dd,'both',sym,m,K,work,s.accum_stats()['conflicts'],end=' ',flush=True)
  if work:
   v=set(s.get_model());print(sum(1 for j in range(-B,B) if x(j) in v),[j for j in range(m,min(2*m+5,B)) if x(j) not in v],flush=True)
  else:print('',flush=True)
if __name__=='__main__':
 for sign,dd,sym in [(False,False,False),(False,True,False),(True,True,False),(True,True,True)]:
  for m in (10,18,28,40,56):
   res=go(m,8,sign,dd,sym)
