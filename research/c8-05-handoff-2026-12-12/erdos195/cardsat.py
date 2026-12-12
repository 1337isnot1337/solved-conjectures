from pysat.solvers import Solver
def go(m,K,smin,sign=False,dd=True,sym=False,step=1,full=True,cutoff=25000):
 B=m*K
 x=lambda j:B+j+1
 p=lambda a,b: (lambda q: (2*B+2+q+a%q)*(1-2*int(bool(b&q))))((b-a)&(a-b))
 with Solver(name="cadical195") as s:
  from pysat.card import CardEnc
  vtop=5*B+50
  main=[x(j) for j in range(-m if sym else 0,m)]
  if full:
   for j in main:s.add_clause([j])
  else:
   form=CardEnc.atleast(main,smin,top_id=vtop);s.append_formula(form);vtop=form.nv
  if not sign:
   for j in range(-B,0):s.add_clause([-x(j)])
  for a in range(-B if sign else 0,B):
   for b in range(max(1+2*a,(a+1)//2),B):
    if 3*b-2*a>=B:break
    if 3*a-2*b< -B:continue
    s.add_clause([-x(a),-x(b),p(a,b),x(2*b-a),x(2*a-b)]+([x(3*b-2*a),x(3*a-2*b)] if dd else []))
  for q in ([2**k for k in range(1,K.bit_length())] if step==1 else range(2,K+1)):
   for r in range(q):
    for ran in ([range(-m,m)] if sym else ([range(0,m),range(-m,0)] if sign else [range(0,m)])):
     form=CardEnc.atmost([x(r+q*j) for j in ran],smin-1,top_id=vtop);s.append_formula(form);vtop=form.nv
  s.conf_budget(cutoff)
  work=s.solve_limited()
  print('threshold',smin,'full',full,'signed',sign,'allow d',dd,'both',sym,m,K,work,s.accum_stats()['conflicts'],end=' ',flush=True)
  if work:
   v=set(s.get_model());print(sum(1 for j in range(-B,B) if x(j) in v),[j for j in range(0,min(2*m,B)) if x(j) not in v],flush=True)
  else:print('',flush=True)
  return work

if __name__=='__main__':
 for m in (8,12,16,20):
  for smin in (m-1,3*m//4,m//2):
   for full in [True,False]:
    r=go(m,8,smin,full=full,cutoff=1500)
    if r:break
